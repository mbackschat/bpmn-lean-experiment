import { Buffer } from "node:buffer";

import {
  DiagnosedFailure,
  FailureDiagnosis,
  decodeExecutionPublicationExport,
  decodeExecutionPublicationPage,
  decodePublicExecutionPublicationPage,
  decodeExecutionPublicationRequest,
  decodePublicProcessInstanceIdentity,
  executionPublicationExportFormat,
  publicationIdentityForPublicProcessInstance,
  serializeCanonicalExecutionPublicationValue,
} from "@bpmn-lean/platform-contracts";
import type {
  CommittedTransitionBatch,
  ExecutionHistoryGap,
  ExecutionPublicationExport,
  PublicExecutionPublicationPage,
  ExecutionPublicationRequest,
  PublicationIdentity,
} from "@bpmn-lean/platform-contracts";
import type {
  PostgresqlRow,
  PostgresqlRuntime,
} from "@bpmn-lean/platform-postgresql-runtime";
import { decodeExactText } from "@bpmn-lean/platform-postgresql-runtime/exact-text";

import {
  ExecutionPublicationCursorError,
  ExecutionPublicationProjectionStatus,
} from "./execution-publication-contracts.js";
import { isOver, readOnWithGaps, withRelease } from "./execution-publication-projection.js";
import { decodeExecutionGaps, decodeRetainedCurrent, executionGapsSql } from "./execution-publication-storage.js";
import { FlowNodeOccurrenceProjectionStatus, occurrenceIdentityText } from "./flow-node-occurrence-projection.js";
import { isOpenOccurrenceSql } from "./flow-node-occurrence-storage.js";
import {
  PostgresqlProjectionReadKind,
  ProjectionNotCurrentError,
  requireProjectionMaximumAge,
  unavailableProjectionRead,
} from "./postgresql-projection-read.js";
import type { PostgresqlProjectionRead } from "./postgresql-projection-read.js";
import { isReadingWanted, readingWishesTable } from "./postgresql-reading-wishes.js";
import type { PostgresqlReadingWishes } from "./postgresql-reading-wishes.js";

/** The batches of a page whose caller names no limit, which `decodeExecutionPublicationPage` applies as well. */
const defaultPageLimit = 50;

/** Configuration for current E1 reads from shared PostgreSQL storage. */
export type PostgresqlExecutionProjectionReaderOptions = Readonly<{
  /** Caller-owned runtime. The reader does not close it. */
  runtime: PostgresqlRuntime;
  /** Required positive safe-integer age bound for nonterminal aligned projection watermarks. */
  maxAgeMs: number;
  /** Is asked for a new reading of an instance that is not current, or soon will not be. It does not change the answer. */
  wishes?: Pick<PostgresqlReadingWishes, "ask">;
}>;

/**
 * Reads one complete aligned E1 and occurrence projection from one statement snapshot. Occurrences that stopped for good at a
 * gap (`FlowNodeOccurrenceProjectionStatus.Lost`) are not waited for: the execution then counts alone.
 *
 * `page` and `export` return `NotFound` only when the exact registered instance is absent.
 * Everything else that cannot be served fails closed as `Unavailable`. It carries no cause where a later observation ends
 * it: a projection that is absent, behind, too old, or without the stamp of a whole observation, which rows older than the
 * stamps lack (migration 0009). It carries one where nothing does: a stored gap, a row no writer leaves, a lost batch or
 * record, or drift between redundant values. That is judged first, so it is reported also while the projection is not
 * current. An `ExecutionPublicationCursorError` blames the caller, so it needs a cursor past the
 * head or a whole retained batch around it. PostgreSQL query failures propagate as infrastructure failures. Successful
 * values are detached. Terminal aligned projections and those of a released instance use the statement clock and need no stamp, because no
 * later producer observation is required; recovery observes every other instance again (`postgresql-operate-recovery-candidates.ts`).
 */
export class PostgresqlExecutionProjectionReader {
  readonly #runtime: PostgresqlRuntime;
  readonly #maxAgeMs: number;
  readonly #wishes: PostgresqlExecutionProjectionReaderOptions["wishes"];

  constructor(options: PostgresqlExecutionProjectionReaderOptions) {
    this.#runtime = options.runtime;
    this.#wishes = options.wishes;
    this.#maxAgeMs = requireProjectionMaximumAge(options.maxAgeMs);
  }

  async page(
    processInstanceId: string,
    requestValue: ExecutionPublicationRequest,
  ): Promise<PostgresqlProjectionRead<PublicExecutionPublicationPage>> {
    const request = decodeExecutionPublicationRequest(structuredClone(requestValue));
    const processId = exactText(processInstanceId, "processInstanceId");
    return await this.#read(processId, request, false) as
      PostgresqlProjectionRead<PublicExecutionPublicationPage>;
  }

  async export(
    processInstanceId: string,
  ): Promise<PostgresqlProjectionRead<ExecutionPublicationExport>> {
    const processId = exactText(processInstanceId, "processInstanceId");
    return await this.#read(processId, { afterRevision: 0 }, true) as
      PostgresqlProjectionRead<ExecutionPublicationExport>;
  }

  async #read(
    processInstanceId: string,
    request: ExecutionPublicationRequest,
    exported: boolean,
  ): Promise<
    PostgresqlProjectionRead<PublicExecutionPublicationPage | ExecutionPublicationExport>
  > {
    const result = await this.#runtime.query<ExecutionReadRow>({
      text: executionReadSql,
      values: [
        Buffer.from(processInstanceId, "utf8"),
        request.afterRevision,
        request.limit ?? defaultPageLimit,
        exported,
      ],
    });
    let read;
    try {
      read = decodeRead(result.rows, request, exported, this.#maxAgeMs);
    } catch (error: unknown) {
      if (error instanceof ExecutionPublicationCursorError) throw error;
      read = unavailableProjectionRead(error);
    }
    // No new reading mends what is damaged.
    const isAnswered = read.kind === PostgresqlProjectionReadKind.Available;
    if (isAnswered || (read.kind === PostgresqlProjectionReadKind.Unavailable && read.cause === undefined)) {
      this.#wishForReading(processInstanceId, result.rows[0], isAnswered);
    }
    return read;
  }

  #wishForReading(processInstanceId: string, row: ExecutionReadRow | undefined, isAnswered: boolean): void {
    if (this.#wishes === undefined || row === undefined) return;
    const time = (value: unknown) => value === null || value === undefined ? null : Number(value);
    const stamps = [time(row.last_complete_observed_at_epoch_ms),
      ...(row.occurrence_status === FlowNodeOccurrenceProjectionStatus.Lost ? [] : [time(row.occurrence_observed_at_epoch_ms)])];
    const known = stamps.filter((stamp) => stamp !== null);
    const nowEpochMs = Number(row.now_epoch_ms);
    const instance = {
      observation: row.observation, status: row.status, isUnknownToEngine: row.is_unknown_to_engine === true,
      observedAtEpochMs: known.length < stamps.length ? null : Math.min(...known), wishedAtEpochMs: time(row.wished_at_epoch_ms), nowEpochMs,
    };
    if (isReadingWanted(instance, isAnswered, this.#maxAgeMs)) this.#wishes.ask(processInstanceId, nowEpochMs);
  }
}

/**
 * Registration membership, both projection authorities, the selected suffix, and the database clock
 * belong to one MVCC statement. Splitting them into separate reads would allow a committed population
 * or producer-head advance to be presented as a coherent older result. `around_batch` is the last batch before a cursor
 * that starts none; whether the cursor lies in it takes its payload and records too (`liesInRetainedBatch`).
 */
const executionReadSql = `
  WITH statement_clock AS MATERIALIZED (
    SELECT floor(extract(epoch FROM clock_timestamp()) * 1000)::bigint AS now_epoch_ms
  ),
  population_control AS MATERIALIZED (
    SELECT population_head
    FROM bpmn_platform.operate_incident_snapshot_control
    WHERE singleton = true
  ),
  registration AS MATERIALIZED (
    SELECT p.*
    FROM bpmn_platform.operate_process_instances AS p
    CROSS JOIN population_control AS control
    WHERE p.process_instance_id = $1
      AND p.population_ordinal <= control.population_head
  ),
  selected_batches AS MATERIALIZED (
    SELECT b.*
    FROM bpmn_platform.operate_execution_publication_batches AS b
    WHERE b.process_instance_id = $1
      AND ($4::boolean OR b.from_revision >= $2)
    ORDER BY b.from_revision
    LIMIT CASE WHEN $4::boolean THEN NULL::bigint ELSE $3::bigint END
  ),
  around_batch AS MATERIALIZED (
    SELECT b.*
    FROM bpmn_platform.operate_execution_publication_batches AS b
    WHERE b.process_instance_id = $1
      AND b.from_revision < $2
      AND NOT EXISTS (SELECT 1 FROM selected_batches AS s WHERE s.from_revision = $2)
    ORDER BY b.from_revision DESC
    LIMIT 1
  ),
  read_batches AS (
    SELECT s.*, false AS lies_around FROM selected_batches AS s
    UNION ALL
    SELECT a.*, true AS lies_around FROM around_batch AS a
  )
  SELECT
    clock.now_epoch_ms::text,
    control.population_head::text,
    (SELECT count(*)::text FROM bpmn_platform.operate_process_instances) AS registration_count,
    (SELECT operate_records::text FROM bpmn_platform.lost_instance_records) AS lost_records,
    p.ordinal::text AS registration_ordinal,
    p.population_ordinal::text,
    p.process_instance_id,
    p.process_id,
    p.definition_version::text,
    p.source_sha256,
    p.public_identity_json,
    p.process_locator,
    p.observation,
    p.unknown_to_engine_since_epoch_ms IS NOT NULL AS is_unknown_to_engine,
    (SELECT wish.asked_at_epoch_ms::text FROM ${readingWishesTable} AS wish WHERE wish.process_instance_id = p.process_instance_id) AS wished_at_epoch_ms,
    e.identity_json,
    e.status,
    e.head_revision::text,
    e.producer_head_revision::text,
    e.current_json,
    e.last_complete_observed_at_epoch_ms::text,
    e.current_process_status,
    e.current_stopped,
    ${executionGapsSql("p.process_instance_id")} AS execution_gaps,
    o.identity_json AS occurrence_identity_json,
    o.status AS occurrence_status,
    o.head_revision::text AS occurrence_head_revision,
    o.producer_head_revision::text AS occurrence_producer_head_revision,
    o.last_complete_observed_at_epoch_ms::text AS occurrence_observed_at_epoch_ms,
    (
      SELECT count(*)
      FROM bpmn_platform.operate_flow_node_occurrences AS n
      WHERE n.hosting_process_instance_id = p.process_instance_id
        AND ${isOpenOccurrenceSql("n")}
    )::text AS occurrence_open_count,
    b.lies_around,
    b.from_revision::text,
    b.through_revision::text,
    b.command_id,
    b.batch_json,
    x.revision::text,
    x.batch_from_revision::text,
    x.record_json
  FROM statement_clock AS clock
  LEFT JOIN population_control AS control ON true
  LEFT JOIN registration AS p ON true
  LEFT JOIN bpmn_platform.operate_execution_publications AS e
    ON e.process_instance_id = p.process_instance_id
  LEFT JOIN bpmn_platform.operate_flow_node_occurrence_publications AS o
    ON o.process_instance_id = p.process_instance_id
  LEFT JOIN read_batches AS b
    ON b.process_instance_id = e.process_instance_id
  LEFT JOIN bpmn_platform.operate_execution_publication_records AS x
    ON x.process_instance_id = b.process_instance_id
      AND x.batch_from_revision = b.from_revision
  ORDER BY b.from_revision ASC NULLS LAST, x.revision ASC NULLS LAST
`;

function decodeRead(
  rows: readonly ExecutionReadRow[],
  request: ExecutionPublicationRequest,
  exported: boolean,
  maxAgeMs: number,
): PostgresqlProjectionRead<PublicExecutionPublicationPage | ExecutionPublicationExport> {
  const first = rows[0];
  if (first === undefined) throw new TypeError("projection read returned no context");
  const nowEpochMs = nonnegative(first.now_epoch_ms, "statement clock");
  const populationHead = nonnegative(first.population_head, "population head");
  if (first.registration_ordinal === null) {
    const registrationCount = nonnegative(first.registration_count, "registration count");
    if (registrationCount > populationHead) throw new TypeError("projection population control drifted");
    // Whether it is one of those whose record is lost, nobody can tell. The incident list reports the loss.
    if (nonnegative(first.lost_records, "lost records") > 0) throw new ProjectionNotCurrentError("the instance may be one whose record is lost");
    return { kind: PostgresqlProjectionReadKind.NotFound };
  }
  const instance = decodeExactRegistration(first, populationHead);
  const identity = publicationIdentityForPublicProcessInstance(instance);
  // The retained image is judged first and by itself, as recovery judges it: a broken one is no matter of its age.
  if (first.identity_json !== null && canonicalText(identity) !== canonicalText(decodeExactJson<unknown>(first.identity_json))) {
    throw new TypeError("execution identity drifted from registration");
  }
  if ((first.occurrence_status !== null || first.occurrence_identity_json !== null) &&
    first.occurrence_identity_json !== occurrenceIdentityText(identity)) {
    throw new TypeError("occurrence identity drifted from registration");
  }
  const current = first.current_json === null ? null : decodeRetainedCurrent(identity, {
    headRevision: positive(first.head_revision, "execution head"),
    producerHeadRevision: positive(first.producer_head_revision, "execution producer head"),
  }, first.current_json);
  if ((current?.state.status ?? null) !== first.current_process_status || (current?.stopped ?? null) !== first.current_stopped) {
    throw new TypeError("execution current image drifted from redundant columns");
  }
  const execution = decodeHeader("execution", identity, {
    status: first.status,
    headRevision: first.head_revision,
    producerHeadRevision: first.producer_head_revision,
    observedAtEpochMs: first.last_complete_observed_at_epoch_ms,
  }, current !== null);
  const lost = first.occurrence_status === FlowNodeOccurrenceProjectionStatus.Lost;
  const occurrence = lost ? null : decodeHeader("occurrence", identity, {
    status: first.occurrence_status,
    headRevision: first.occurrence_head_revision,
    producerHeadRevision: first.occurrence_producer_head_revision,
    observedAtEpochMs: first.occurrence_observed_at_epoch_ms,
  }, true);
  // So are the batches: damage to what the statement selected lasts, however old the projection or behind it is.
  const { batches, gaps, throughRevision, refusesCursor } = decodeSelection(
    rows, identity, request, exported, first.head_revision === null ? 0 : nonnegative(first.head_revision, "execution head"));
  if (execution === null) throw new ProjectionNotCurrentError("the instance has no execution projection to read");
  if (occurrence === null && !lost) throw new ProjectionNotCurrentError("the instance has no occurrence projection to read");
  const { headRevision } = execution;
  // Recovery takes no occurrence page over that knows of a later head than the execution it retains.
  if (occurrence !== null && occurrence.producerHeadRevision > headRevision) throw new TypeError("occurrence head passed the execution head");
  if (current === null || !execution.whole || (occurrence !== null && (!occurrence.whole || occurrence.headRevision !== headRevision))) {
    throw new ProjectionNotCurrentError("the projections have not reached one head yet");
  }
  const isReleased = first.status === ExecutionPublicationProjectionStatus.Released;
  const terminal = first.observation === "closed" && (isReleased || isOver(current));
  const stamps = [execution.observedAtEpochMs, ...(occurrence === null ? [] : [occurrence.observedAtEpochMs])];
  const observedAt = stamps.filter((stamp) => stamp !== null);
  const observedAfterEpochMs = terminal ? nowEpochMs : Math.min(...observedAt);
  if (observedAt.some((stamp) => stamp > nowEpochMs) ||
    (!terminal && (observedAt.length < stamps.length || nowEpochMs - observedAfterEpochMs > maxAgeMs))) {
    throw new ProjectionNotCurrentError("the last whole observation is unknown or not fresh");
  }
  if (terminal && !lost && current.stopped === undefined && nonnegative(first.occurrence_open_count, "open occurrence count") !== 0) {
    throw new ProjectionNotCurrentError("terminal occurrence projection retains an open occurrence");
  }
  if (refusesCursor) throw new ExecutionPublicationCursorError();
  const shown = withRelease(current, isReleased);
  const value = exported
    ? decodeExecutionPublicationExport({
        format: executionPublicationExportFormat,
        ...identity,
        headRevision,
        batches,
        current: shown,
        gaps,
      }, identity)
    : decodePublicExecutionPublicationPage({
        ...identity,
        requestedAfterRevision: request.afterRevision,
        pageThroughRevision: throughRevision,
        headRevision,
        batches,
        current: throughRevision === headRevision ? shown : null,
        gaps,
      }, { ...identity, ...request });
  return {
    kind: PostgresqlProjectionReadKind.Available,
    read: {
      value: structuredClone(value),
      freshness: {
        observedAfterEpochMs,
        maxAgeMs,
      },
    },
  };
}

/**
 * The retained batches that answer the request, or that its cursor starts none of them, which a projection that is not
 * current cannot blame on the caller. Batches and gaps cover every revision up to the head, so what they leave out is damage.
 */
function decodeSelection(
  rows: readonly ExecutionReadRow[],
  identity: PublicationIdentity,
  { afterRevision, limit }: ExecutionPublicationRequest,
  exported: boolean,
  headRevision: number,
): Readonly<{
  batches: readonly CommittedTransitionBatch[]; gaps: readonly ExecutionHistoryGap[]; throughRevision: number; refusesCursor: boolean;
}> {
  const batches = decodeBatches(rows.filter((row) => row.lies_around === false), identity, headRevision);
  const gaps = decodeExecutionGaps(rows[0]!.execution_gaps);
  const refused = { batches: [], gaps: [], throughRevision: afterRevision, refusesCursor: true };
  if (afterRevision > headRevision || gaps.some((gap) => gap.afterRevision < afterRevision && afterRevision < gap.throughRevision)) return refused;
  const around = afterRevision < headRevision && batches[0]?.fromRevision !== afterRevision &&
      !gaps.some((gap) => gap.afterRevision === afterRevision)
    ? batchAround(rows.filter((row) => row.lies_around === true), identity, afterRevision, headRevision)
    : null;
  const { throughRevision, passed } = readOnWithGaps(around?.throughRevision ?? afterRevision, batches, gaps);
  if (throughRevision !== headRevision && (exported || throughRevision > headRevision || batches.length !== (limit ?? defaultPageLimit))) {
    throw new TypeError("the retained execution batches do not end at the head");
  }
  return around === null ? { batches, gaps: passed, throughRevision, refusesCursor: false } : refused;
}

function decodeExactRegistration(row: ExecutionReadRow, populationHead: number) {
  const instance = decodePublicProcessInstanceIdentity(JSON.parse(
    exactText(row.public_identity_json, "registration identity"),
  ));
  if (
    canonicalPlainText(instance) !== row.public_identity_json ||
    exactByteText(row.process_instance_id) !== instance.processInstanceId ||
    exactByteText(row.process_id) !== instance.definition.processId ||
    positive(row.definition_version, "definition version") !== instance.definition.version ||
    exactText(row.source_sha256, "source digest") !== instance.definition.source.sha256 ||
    positive(row.population_ordinal, "population ordinal") > populationHead ||
    positive(row.registration_ordinal, "registration ordinal") < 1 ||
    exactByteText(row.process_locator).length < 1 ||
    !["active", "closed", "indeterminate"].includes(String(row.observation))
  ) {
    throw new TypeError("execution registration identity drifted");
  }
  return instance;
}

type ProjectionHeader = Readonly<{
  headRevision: number;
  producerHeadRevision: number;
  /** Whether it reached its producer's head and carries what is committed there. */
  whole: boolean;
  /** When it was last seen whole, `null` while it is not and for a row older than the stamps. */
  observedAtEpochMs: number | null;
}>;

/**
 * What a projection's row is, by the columns its writers set together (`postgresql-execution-recovery-storage.ts`,
 * `postgresql-flow-node-occurrence-recovery-storage.ts`): `null` for one that is absent, marked unavailable, which
 * recovery makes or repairs, or marked as of an instance that can be read no more, and a header for a healthy or a released one. Throws for a gap, which recovery never continues over, and
 * for columns no writer leaves: only a row that reached its producer's head and `carriesHead`, the state committed there,
 * is observed as whole. The schema gives both tables one set of statuses.
 */
function decodeHeader(
  label: string,
  { processInstanceId }: PublicationIdentity,
  row: Readonly<Record<"status" | Exclude<keyof ProjectionHeader, "whole">, unknown>>,
  carriesHead: boolean,
): ProjectionHeader | null {
  switch (row.status) {
    case null:
    case ExecutionPublicationProjectionStatus.Unavailable:
    case ExecutionPublicationProjectionStatus.EndedOutside:
      return null;
    case ExecutionPublicationProjectionStatus.Gap:
      throw new DiagnosedFailure(FailureDiagnosis.ExecutionHistoryRefused, { processInstanceId });
    case ExecutionPublicationProjectionStatus.Released:
      if (nonnegative(row.headRevision, `${label} head`) === 0) return null;
      break;
    case ExecutionPublicationProjectionStatus.Healthy:
      break;
    default:
      throw new TypeError(`${label} status is unknown`);
  }
  const headRevision = positive(row.headRevision, `${label} head`);
  const producerHeadRevision = positive(row.producerHeadRevision, `${label} producer head`);
  const observedAtEpochMs = row.observedAtEpochMs === null ? null
    : nonnegative(row.observedAtEpochMs, `${label} completion watermark`);
  const whole = headRevision === producerHeadRevision && carriesHead;
  if (!whole && observedAtEpochMs !== null) {
    throw new TypeError(`${label} completion watermark contradicts the projection's head`);
  }
  return { headRevision, producerHeadRevision, whole, observedAtEpochMs };
}

/** The retained batch of `rows` when `cursor` lies inside it, else `null`. */
function batchAround(
  rows: readonly ExecutionReadRow[], identity: PublicationIdentity, cursor: number, headRevision: number,
): CommittedTransitionBatch | null {
  const [batch] = decodeBatches(rows, identity, headRevision);
  return batch !== undefined && batch.fromRevision < cursor && cursor < batch.throughRevision ? batch : null;
}

/** A batch whose redundant columns agree with its payload. */
function decodeBatch(row: Pick<ExecutionReadRow, "from_revision" | "through_revision" | "command_id" | "batch_json">): CommittedTransitionBatch {
  const batch = decodeExactJson<CommittedTransitionBatch>(row.batch_json);
  if (
    batch.fromRevision !== nonnegative(row.from_revision, "batch from revision") ||
    batch.throughRevision !== positive(row.through_revision, "batch through revision") ||
    batch.commandId !== exactByteText(row.command_id)
  ) {
    throw new TypeError("execution batch redundant columns drifted");
  }
  return batch;
}

/** The batches of `rows`, each in the published form, at or before the head, and in agreement with its columns and records. */
function decodeBatches(rows: readonly ExecutionReadRow[], identity: PublicationIdentity, headRevision: number): CommittedTransitionBatch[] {
  const batches: CommittedTransitionBatch[] = [];
  const recordsFrom = Map.groupBy(rows.filter((row) => row.batch_from_revision !== null),
    (row) => nonnegative(row.batch_from_revision, "record batch cursor"));
  const seen = new Set<number>();
  for (const row of rows) {
    if (row.from_revision === null) continue;
    const fromRevision = nonnegative(row.from_revision, "batch from revision");
    if (seen.has(fromRevision)) continue;
    const batch = decodeBatch(row);
    decodeExecutionPublicationPage({
      ...identity,
      requestedAfterRevision: batch.fromRevision,
      pageThroughRevision: batch.throughRevision,
      headRevision,
      batches: [batch],
      current: null,
    }, { ...identity, afterRevision: batch.fromRevision, limit: 1 });
    const records = recordsFrom.get(fromRevision) ?? [];
    if (records.length !== batch.transitions.length) {
      throw new TypeError("execution record count drifted");
    }
    batch.transitions.forEach((transition, index) => {
      const record = records[index];
      if (
        record === undefined ||
        positive(record.revision, "record revision") !== transition.revision ||
        exactText(record.record_json, "record JSON") !== canonicalText(transition)
      ) {
        throw new TypeError("execution record redundant values drifted");
      }
    });
    batches.push(batch);
    seen.add(fromRevision);
  }
  return batches;
}

function decodeExactJson<T>(value: unknown): T {
  const encoded = exactText(value, "canonical JSON");
  const decoded = JSON.parse(encoded) as T;
  if (canonicalText(decoded) !== encoded) throw new TypeError("stored JSON is not canonical");
  return decoded;
}

function canonicalText(value: unknown): string {
  return new TextDecoder().decode(serializeCanonicalExecutionPublicationValue(value));
}

function canonicalPlainText(value: unknown): string {
  return JSON.stringify(value);
}

function exactText(value: unknown, label = "text"): string {
  if (typeof value !== "string" || value.length === 0 || !value.isWellFormed()) {
    throw new TypeError(`${label} must be nonempty well-formed text`);
  }
  return value;
}

function exactByteText(value: unknown): string {
  if (!(value instanceof Uint8Array) || value.byteLength === 0) {
    throw new TypeError("stored byte text is invalid");
  }
  return decodeExactText(value);
}

function nonnegative(value: unknown, label: string): number {
  const decoded = integer(value);
  if (decoded === null || decoded < 0) throw new TypeError(`${label} is invalid`);
  return decoded;
}

function positive(value: unknown, label: string): number {
  const decoded = nonnegative(value, label);
  if (decoded < 1) throw new TypeError(`${label} is not positive`);
  return decoded;
}

function integer(value: unknown): number | null {
  const decoded = typeof value === "string" && /^(?:0|[1-9][0-9]*)$/u.test(value)
    ? Number(value)
    : typeof value === "bigint" ? Number(value) : value;
  return typeof decoded === "number" && Number.isSafeInteger(decoded) ? decoded : null;
}

type ExecutionReadRow = PostgresqlRow & Readonly<{
  now_epoch_ms: unknown;
  population_head: unknown;
  registration_count: unknown;
  lost_records: unknown;
  registration_ordinal: unknown;
  population_ordinal: unknown;
  process_instance_id: unknown;
  process_id: unknown;
  definition_version: unknown;
  source_sha256: unknown;
  public_identity_json: unknown;
  process_locator: unknown;
  observation: unknown;
  is_unknown_to_engine: unknown;
  wished_at_epoch_ms: unknown;
  identity_json: unknown;
  status: unknown;
  head_revision: unknown;
  producer_head_revision: unknown;
  current_json: unknown;
  last_complete_observed_at_epoch_ms: unknown;
  current_process_status: unknown;
  current_stopped: unknown;
  execution_gaps: unknown;
  occurrence_identity_json: unknown;
  occurrence_status: unknown;
  occurrence_head_revision: unknown;
  occurrence_producer_head_revision: unknown;
  occurrence_observed_at_epoch_ms: unknown;
  occurrence_open_count: unknown;
  /** Whether the row's batch is the one around the cursor; `null` where the statement read no batch. */
  lies_around: unknown;
  from_revision: unknown;
  through_revision: unknown;
  command_id: unknown;
  batch_json: unknown;
  revision: unknown;
  batch_from_revision: unknown;
  record_json: unknown;
}>;
