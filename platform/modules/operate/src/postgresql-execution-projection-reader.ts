import { Buffer } from "node:buffer";

import {
  DiagnosedFailure,
  FailureDiagnosis,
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
  PublicExecutionPublicationPage,
  ExecutionPublicationRequest,
  PublicationIdentity,
} from "@bpmn-lean/platform-contracts";
import type {
  PostgresqlRow,
  PostgresqlRuntime,
} from "@bpmn-lean/platform-postgresql-runtime";
import { decodeExactText } from "@bpmn-lean/platform-postgresql-runtime/exact-text";
import { joinByKeySql } from "@bpmn-lean/platform-recovery-runtime";

import {
  ExecutionPublicationCursorError,
  ExecutionPublicationProjectionStatus,
} from "./execution-publication-contracts.js";
import type { ExecutionExportHead, ExecutionExportPortionRead } from "./execution-publication-export-stream.js";
import { isOver, readOnWithGaps, withRelease } from "./execution-publication-projection.js";
import { decodeExecutionGaps, decodeRetainedCurrent, executionGapsSql } from "./execution-publication-storage.js";
import { FlowNodeOccurrenceProjectionStatus, occurrenceIdentityText } from "./flow-node-occurrence-projection.js";
import { isOpenOccurrenceSql } from "./flow-node-occurrence-storage.js";
import {
  PostgresqlProjectionReadKind,
  ProjectionNotCurrentError,
  requireConfirmedState,
  requirePermittedAge,
  requireProjectionMaximumAge,
  stateConfirmedAtSql,
  unavailableProjectionRead,
} from "./postgresql-projection-read.js";
import type { PostgresqlProjectionRead } from "./postgresql-projection-read.js";
import { isReadingWanted, readingWishesTable } from "./postgresql-reading-wishes.js";
import type { PostgresqlReadingWishes } from "./postgresql-reading-wishes.js";

/** The batches of a page whose caller names no limit, which `decodeExecutionPublicationPage` applies as well. */
const defaultPageLimit = 50;
/** So many batches of an export are held at a time. */
const exportPortionBatches = 100;

/** Configuration for current E1 reads from shared PostgreSQL storage. */
export type PostgresqlExecutionProjectionReaderOptions = Readonly<{
  /** Caller-owned runtime. The reader does not close it. */
  runtime: PostgresqlRuntime;
  /** How long ago a history that has not ended may have been confirmed last to be exported, a positive safe integer. A page tells it with its age. */
  maxAgeMs: number;
  /** Is asked for a new reading of an instance that is not current, or soon will not be. It does not change the answer. */
  wishes?: Pick<PostgresqlReadingWishes, "ask">;
  /** Throws `InstanceDeletedError` where the instance ended and its data was deleted. Asked only of one that is not registered. */
  refuseDeleted?(processInstanceId: string): Promise<void>;
}>;

/**
 * Reads one complete aligned E1 and occurrence projection from one statement snapshot. Occurrences that stopped for good at a
 * gap (`FlowNodeOccurrenceProjectionStatus.Lost`) are not waited for: the execution then counts alone.
 *
 * `page` and `export` return `NotFound` only when the exact registered instance is absent. `export` reads no batch: it judges that
 * the batches and gaps cover the head, by their numbers, and `exportPortion` judges each batch as a page does.
 * Everything else that cannot be served fails closed as `Unavailable`. It carries no cause where a later observation ends
 * it, but says why: a projection that is absent or behind, or of which nobody knows when it was confirmed (`requireConfirmedState`), and for an
 * export also one that was confirmed too long ago, which a page serves with its age. It carries one where nothing does: a stored gap, a row no writer leaves, a lost batch or
 * record, or drift between redundant values. That is judged first, so it is reported also while the projection is not
 * current. An `ExecutionPublicationCursorError` blames the caller, so it needs a cursor past the
 * head or a whole retained batch around it. PostgreSQL query failures propagate as infrastructure failures. Successful
 * values are detached. Terminal aligned projections and those of a released instance use the statement clock and need no confirmation, because
 * nothing can be added to them.
 */
export class PostgresqlExecutionProjectionReader {
  readonly #runtime: PostgresqlRuntime;
  readonly #maxAgeMs: number;
  readonly #wishes: PostgresqlExecutionProjectionReaderOptions["wishes"];
  readonly #refuseDeleted: PostgresqlExecutionProjectionReaderOptions["refuseDeleted"];

  constructor(options: PostgresqlExecutionProjectionReaderOptions) {
    this.#runtime = options.runtime;
    this.#wishes = options.wishes;
    this.#refuseDeleted = options.refuseDeleted;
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
  ): Promise<PostgresqlProjectionRead<ExecutionExportHead>> {
    const processId = exactText(processInstanceId, "processInstanceId");
    return await this.#read(processId, { afterRevision: 0 }, true) as
      PostgresqlProjectionRead<ExecutionExportHead>;
  }

  /**
   * The next batches of an export from `fromRevision` on, below the head that `export` told. It asks nothing of how current the
   * instance is: what lies below a head is not changed any more.
   */
  async exportPortion(
    { definition, processInstanceId, headRevision }: Pick<ExecutionExportHead["envelope"], "definition" | "processInstanceId" | "headRevision">,
    fromRevision: number,
  ): Promise<ExecutionExportPortionRead> {
    const { rows } = await this.#runtime.query<ExecutionReadRow>({
      text: executionExportPortionSql,
      values: [Buffer.from(processInstanceId, "utf8"), fromRevision, headRevision, exportPortionBatches],
    });
    try {
      const batches = decodeBatches(rows, { definition, processInstanceId }, headRevision);
      const texts = rows.flatMap((row) => typeof row.batch_json === "string" ? [row.batch_json] : []);
      return { kind: PostgresqlProjectionReadKind.Available, portion: batches.map((batch, index) => ({ batch, text: texts[index]! })) };
    } catch (error: unknown) {
      return unavailableProjectionRead(error);
    }
  }

  async #read(
    processInstanceId: string,
    request: ExecutionPublicationRequest,
    exported: boolean,
  ): Promise<
    PostgresqlProjectionRead<PublicExecutionPublicationPage | ExecutionExportHead>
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
    if (result.rows[0]?.registration_ordinal === null) await this.#refuseDeleted?.(processInstanceId);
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
    const nowEpochMs = Number(row.now_epoch_ms);
    const instance = {
      observation: row.observation, status: row.status, isUnknownToEngine: row.is_unknown_to_engine === true,
      confirmedAtEpochMs: time(row.confirmed_at_epoch_ms), wishedAtEpochMs: time(row.wished_at_epoch_ms), nowEpochMs,
    };
    if (isReadingWanted(instance, isAnswered, this.#maxAgeMs)) this.#wishes.ask(processInstanceId, nowEpochMs);
  }
}

/** `expression` in the first row of the answer, where `decodeRead` reads what is said of the instance, and in no other. */
const inFirstRow = (expression: string): string => `CASE WHEN row_number() OVER answer_order = 1 THEN ${expression} END`;

/**
 * Registration membership, both projection authorities, the selected suffix, and the database clock
 * belong to one MVCC statement. Splitting them into separate reads would allow a committed population
 * or producer-head advance to be presented as a coherent older result. `around_batch` is the last batch before a cursor
 * that starts none; whether the cursor lies in it takes its payload and records too (`batchAround`). A cursor at the head or
 * past it lies in none, so there it is not read: an open page asks at the head again and again.
 *
 * It answers one row for each record, and a history has many. What is long or takes a subquery stands in one of them alone, so
 * that it is made and sent once: what is said of the instance in the first row, a batch's text in the first row of that batch.
 *
 * A batch's records are found by their key, within its revisions, so that a page reads those of its own batches and no others
 * of the history. No writer stores a record past the head or in a gap; no batch looks such a one up, so `stray_record` does.
 *
 * The registrations are counted only where the instance is not found, which is where `decodeRead` asks: each count reads all.
 *
 * An export is told the bytes of its batch texts in UTF-8 before it begins, within the time limit of one statement. In a
 * database of that encoding `octet_length` takes the number from where a long text is held, without unpacking it.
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
    WHERE p.process_instance_id = $1 AND p.observation <> 'deleted'
      AND p.population_ordinal <= control.population_head
  ),
  selected_batches AS MATERIALIZED (
    SELECT b.*
    FROM bpmn_platform.operate_execution_publication_batches AS b
    WHERE b.process_instance_id = $1
      AND NOT $4::boolean AND b.from_revision >= $2
    ORDER BY b.from_revision
    LIMIT $3::bigint
  ),
  around_batch AS MATERIALIZED (
    SELECT b.*
    FROM bpmn_platform.operate_execution_publication_batches AS b
    WHERE b.process_instance_id = $1
      AND b.from_revision < $2
      AND $2 < (SELECT head_revision FROM bpmn_platform.operate_execution_publications WHERE process_instance_id = $1)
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
    CASE WHEN p.ordinal IS NULL THEN (SELECT count(*)::text FROM bpmn_platform.operate_process_instances) END AS registration_count,
    CASE WHEN p.ordinal IS NULL THEN (SELECT operate_records::text FROM bpmn_platform.lost_instance_records) END AS lost_records,
    p.ordinal::text AS registration_ordinal,
    p.population_ordinal::text,
    p.process_instance_id,
    p.process_id,
    p.definition_version::text,
    p.source_sha256,
    ${inFirstRow("p.public_identity_json")} AS public_identity_json,
    p.process_locator,
    p.observation,
    p.unknown_to_engine_since_epoch_ms IS NOT NULL AS is_unknown_to_engine,
    ${inFirstRow(`(SELECT wish.asked_at_epoch_ms::text FROM ${readingWishesTable} AS wish WHERE wish.process_instance_id = p.process_instance_id)`)} AS wished_at_epoch_ms,
    ${inFirstRow("e.identity_json")} AS identity_json,
    e.status,
    e.head_revision::text,
    e.producer_head_revision::text,
    ${inFirstRow("e.current_json")} AS current_json,
    e.current_process_status,
    e.current_stopped,
    ${inFirstRow(`${stateConfirmedAtSql("p", "e")}::text`)} AS confirmed_at_epoch_ms,
    ${inFirstRow(executionGapsSql("p.process_instance_id"))} AS execution_gaps,
    ${inFirstRow(`COALESCE(
      (SELECT s.revision FROM bpmn_platform.operate_execution_publication_records AS s
        WHERE s.process_instance_id = p.process_instance_id AND s.revision > e.head_revision ORDER BY s.revision LIMIT 1),
      (SELECT g.after_revision FROM bpmn_platform.operate_execution_history_gaps AS g
        WHERE g.process_instance_id = p.process_instance_id AND g.through_revision >= (
          SELECT s.revision FROM bpmn_platform.operate_execution_publication_records AS s
          WHERE s.process_instance_id = p.process_instance_id AND s.revision > g.after_revision ORDER BY s.revision LIMIT 1)
        LIMIT 1)
    )`)} AS stray_record,
    ${inFirstRow(`CASE WHEN $4::boolean THEN (
      SELECT jsonb_build_array(count(*)::text, COALESCE(sum(CASE WHEN getdatabaseencoding() = 'UTF8' THEN octet_length(h.batch_json)
          ELSE octet_length(convert_to(h.batch_json, 'UTF8')) END), 0)::text,
        COALESCE(sum(h.through_revision - h.from_revision), 0)::text)
      FROM bpmn_platform.operate_execution_publication_batches AS h
      WHERE h.process_instance_id = p.process_instance_id AND h.from_revision < e.head_revision
    ) END`)} AS export_size,
    ${inFirstRow(`CASE WHEN $4::boolean THEN (
      SELECT count(*)::text FROM bpmn_platform.operate_execution_publication_records AS h
      WHERE h.process_instance_id = p.process_instance_id AND h.revision <= e.head_revision
    ) END`)} AS export_records,
    ${inFirstRow("o.identity_json")} AS occurrence_identity_json,
    o.status AS occurrence_status,
    o.head_revision::text AS occurrence_head_revision,
    o.producer_head_revision::text AS occurrence_producer_head_revision,
    ${inFirstRow(`(
      SELECT count(*)
      FROM bpmn_platform.operate_flow_node_occurrences AS n
      WHERE n.hosting_process_instance_id = p.process_instance_id
        AND ${isOpenOccurrenceSql("n")}
    )::text`)} AS occurrence_open_count,
    b.lies_around,
    b.from_revision::text,
    b.through_revision::text,
    b.command_id,
    CASE WHEN row_number() OVER (PARTITION BY b.from_revision ORDER BY x.revision) = 1 THEN b.batch_json END AS batch_json,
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
  ${joinByKeySql("bpmn_platform.operate_execution_publication_records", "x",
    "x.process_instance_id = b.process_instance_id AND x.revision > b.from_revision AND x.revision <= b.through_revision AND x.batch_from_revision = b.from_revision")}
  WINDOW answer_order AS (ORDER BY b.from_revision ASC NULLS LAST, x.revision ASC NULLS LAST)
  ORDER BY b.from_revision ASC NULLS LAST, x.revision ASC NULLS LAST
`;

/** The batches of one portion of an export with their records, in the columns that `decodeBatches` reads. */
const executionExportPortionSql = `
  SELECT
    b.from_revision::text,
    b.through_revision::text,
    b.command_id,
    CASE WHEN row_number() OVER (PARTITION BY b.from_revision ORDER BY x.revision) = 1 THEN b.batch_json END AS batch_json,
    x.revision::text,
    x.batch_from_revision::text,
    x.record_json
  FROM (
    SELECT * FROM bpmn_platform.operate_execution_publication_batches AS batch
    WHERE process_instance_id = $1 AND from_revision >= $2 AND from_revision < $3
    ORDER BY batch.from_revision
    LIMIT $4::bigint
  ) AS b
  ${joinByKeySql("bpmn_platform.operate_execution_publication_records", "x",
    "x.process_instance_id = b.process_instance_id AND x.revision > b.from_revision AND x.revision <= b.through_revision AND x.batch_from_revision = b.from_revision")}
  ORDER BY b.from_revision, x.revision
`;

function decodeRead(
  rows: readonly ExecutionReadRow[],
  request: ExecutionPublicationRequest,
  exported: boolean,
  maxAgeMs: number,
): PostgresqlProjectionRead<PublicExecutionPublicationPage | ExecutionExportHead> {
  const first = rows[0];
  if (first === undefined) throw new TypeError("projection read returned no context");
  const nowEpochMs = nonnegative(first.now_epoch_ms, "statement clock");
  const populationHead = nonnegative(first.population_head, "population head");
  if (first.registration_ordinal === null) {
    const registrationCount = nonnegative(first.registration_count, "registration count");
    if (registrationCount > populationHead) throw new TypeError("projection population control drifted");
    // Whether it is one of those whose record is lost, nobody can tell. The incident list reports the loss.
    if (nonnegative(first.lost_records, "lost records") > 0) throw new ProjectionNotCurrentError("Records of Process instances are lost, and this one may be among them.");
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
  }, current !== null);
  const lost = first.occurrence_status === FlowNodeOccurrenceProjectionStatus.Lost;
  const occurrence = lost ? null : decodeHeader("occurrence", identity, {
    status: first.occurrence_status,
    headRevision: first.occurrence_head_revision,
    producerHeadRevision: first.occurrence_producer_head_revision,
  }, true);
  // So are the batches: damage to what the statement selected lasts, however old the projection or behind it is.
  const retainedHead = first.head_revision === null ? 0 : nonnegative(first.head_revision, "execution head");
  const selection = exported ? decodeExportSelection(first, retainedHead) : decodeSelection(rows, identity, request, retainedHead);
  if (execution === null) throw new ProjectionNotCurrentError("The platform has not read this Process instance yet.");
  if (occurrence === null && !lost) throw new ProjectionNotCurrentError("The platform has not read the steps of this Process instance yet.");
  const { headRevision } = execution;
  // Recovery takes no occurrence page over that knows of a later head than the execution it retains.
  if (occurrence !== null && occurrence.producerHeadRevision > headRevision) throw new TypeError("occurrence head passed the execution head");
  if (current === null || !execution.whole || (occurrence !== null && (!occurrence.whole || occurrence.headRevision !== headRevision))) {
    throw new ProjectionNotCurrentError("The platform has not read the whole history of this Process instance yet.");
  }
  const isReleased = first.status === ExecutionPublicationProjectionStatus.Released;
  const terminal = first.observation === "closed" && (isReleased || isOver(current));
  const observedAfterEpochMs = terminal ? nowEpochMs : requireConfirmedState(first.confirmed_at_epoch_ms, nowEpochMs, "this Process instance");
  if (exported) {
    requirePermittedAge(observedAfterEpochMs, nowEpochMs, maxAgeMs,
      (age, permitted) => `The state of this Process instance was last confirmed ${age} ago, and none older than ${permitted} is exported.`);
  }
  if (terminal && !lost && current.stopped === undefined && nonnegative(first.occurrence_open_count, "open occurrence count") !== 0) {
    throw new ProjectionNotCurrentError("This Process instance has ended, and the platform has not read the end of each of its steps yet.");
  }
  const shown = withRelease(current, isReleased);
  let value: PublicExecutionPublicationPage | ExecutionExportHead;
  if ("batchCount" in selection) {
    const { batchCount, batchBytes, gaps } = selection;
    // The state is judged as the page at the head judges it, which holds no batch.
    decodePublicExecutionPublicationPage({
      ...identity, requestedAfterRevision: headRevision, pageThroughRevision: headRevision, headRevision, batches: [], current: shown, gaps: [],
    }, { ...identity, afterRevision: headRevision });
    value = { envelope: { format: executionPublicationExportFormat, ...identity, headRevision, current: shown, gaps }, batchCount, batchBytes };
  } else {
    const { batches, gaps, throughRevision, refusesCursor } = selection;
    if (refusesCursor) throw new ExecutionPublicationCursorError();
    value = decodePublicExecutionPublicationPage({
      ...identity,
      requestedAfterRevision: request.afterRevision,
      pageThroughRevision: throughRevision,
      headRevision,
      batches,
      current: throughRevision === headRevision ? shown : null,
      gaps,
    }, { ...identity, ...request });
  }
  return {
    kind: PostgresqlProjectionReadKind.Available,
    read: {
      value: structuredClone(value),
      freshness: {
        observedAfterEpochMs,
        nowEpochMs,
        maxAgeMs,
      },
    },
  };
}

/**
 * What an export tells before its batches are read. Batches and gaps cover every revision up to the head and each revision of a
 * batch has its record, so a number that falls short is damage.
 */
function decodeExportSelection(
  first: ExecutionReadRow, headRevision: number,
): Readonly<{ batchCount: number; batchBytes: number; gaps: readonly ExecutionHistoryGap[] }> {
  const gaps = decodeExecutionGaps(first.execution_gaps);
  requireNoStrayRecord(first);
  if (!Array.isArray(first.export_size)) throw new TypeError("the size of the retained execution batches is not told");
  const [batchCount, batchBytes, covered] = first.export_size.map((value: unknown) => nonnegative(value, "export size")) as [number, number, number];
  if (gaps.reduce((total, gap) => total + gap.throughRevision - gap.afterRevision, covered) !== headRevision) {
    throw new TypeError("the retained execution batches do not end at the head");
  }
  if (nonnegative(first.export_records, "export records") !== covered) throw new TypeError("execution record count drifted");
  return { batchCount, batchBytes, gaps };
}

function requireNoStrayRecord(first: ExecutionReadRow): void {
  if ((first.stray_record ?? null) !== null) throw new TypeError("an execution record lies in no batch");
}

/**
 * The retained batches that answer the request, or that its cursor starts none of them, which a projection that is not
 * current cannot blame on the caller. Batches and gaps cover every revision up to the head, so what they leave out is damage.
 */
function decodeSelection(
  rows: readonly ExecutionReadRow[],
  identity: PublicationIdentity,
  { afterRevision, limit }: ExecutionPublicationRequest,
  headRevision: number,
): Readonly<{
  batches: readonly CommittedTransitionBatch[]; gaps: readonly ExecutionHistoryGap[]; throughRevision: number; refusesCursor: boolean;
}> {
  const batches = decodeBatches(rows.filter((row) => row.lies_around === false), identity, headRevision);
  const gaps = decodeExecutionGaps(rows[0]!.execution_gaps);
  requireNoStrayRecord(rows[0]!);
  const refused = { batches: [], gaps: [], throughRevision: afterRevision, refusesCursor: true };
  if (afterRevision > headRevision || gaps.some((gap) => gap.afterRevision < afterRevision && afterRevision < gap.throughRevision)) return refused;
  const around = afterRevision < headRevision && batches[0]?.fromRevision !== afterRevision &&
      !gaps.some((gap) => gap.afterRevision === afterRevision)
    ? batchAround(rows.filter((row) => row.lies_around === true), identity, afterRevision, headRevision)
    : null;
  const { throughRevision, passed } = readOnWithGaps(around?.throughRevision ?? afterRevision, batches, gaps);
  if (throughRevision !== headRevision && (throughRevision > headRevision || batches.length !== (limit ?? defaultPageLimit))) {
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
  return { headRevision, producerHeadRevision, whole: headRevision === producerHeadRevision && carriesHead };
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
  current_process_status: unknown;
  current_stopped: unknown;
  confirmed_at_epoch_ms: unknown;
  execution_gaps: unknown;
  stray_record: unknown;
  occurrence_identity_json: unknown;
  occurrence_status: unknown;
  occurrence_head_revision: unknown;
  occurrence_producer_head_revision: unknown;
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
