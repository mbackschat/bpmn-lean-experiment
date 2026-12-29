import { Buffer } from "node:buffer";

import {
  decodeExecutionPublicationPage,
  decodePublicProcessInstanceIdentity,
  serializeCanonicalExecutionPublicationValue,
} from "@bpmn-lean/platform-contracts";
import type {
  CommittedTransitionBatch,
  CurrentCommittedExecution,
  ExecutionHistoryGap,
  PublicationIdentity,
} from "@bpmn-lean/platform-contracts";
import type {
  PostgresqlRow,
  PostgresqlSession,
} from "@bpmn-lean/platform-postgresql-runtime";
import { decodeExactText } from "@bpmn-lean/platform-postgresql-runtime/exact-text";

import {
  ExecutionPublicationProjectionStatus,
  ExecutionPublicationStoredValueError,
} from "./execution-publication-contracts.js";
import type {
  ExecutionPublicationHead,
  ExecutionPublicationProjectionImage,
} from "./execution-publication-contracts.js";
import {
  projectionIdentityFromRegistration,
  replayStoredExecutionPublication,
} from "./execution-publication-projection.js";
import type { ExecutionPublicationAddition } from "./execution-publication-projection.js";
import type { OperateProcessRegistration } from "./incident-contracts.js";
import {
  requireObservation,
} from "./incident-values.js";

export type StoredExecutionPublication = Readonly<{
  registration: OperateProcessRegistration;
  image: ExecutionPublicationProjectionImage | null;
  /** Whether the engine did not know the instance when it was last asked (`noteUnknownToEngine`). */
  unknownToEngine: boolean;
}>;

/** Reads one registration and its complete publication prefix from one MVCC snapshot, and proves all of it. No recovery step does so (`readStoredExecutionEnd`). */
export async function readStoredExecutionPublication(
  session: PostgresqlSession,
  processInstanceId: string,
): Promise<StoredExecutionPublication | null> {
  const result = await session.query({
    text: publicationReadSql,
    values: [encodeByteText(processInstanceId)],
  });
  try {
    return decodeStoredPublication(result.rows);
  } catch (error: unknown) {
    if (error instanceof ExecutionPublicationStoredValueError) throw error;
    throw new ExecutionPublicationStoredValueError(error);
  }
}

export type StoredExecutionHead = Omit<StoredExecutionPublication, "image"> & Readonly<{ head: ExecutionPublicationHead | null }>;

/** `readStoredExecutionPublication` without the history, so that it costs the same however long that is. */
export async function readStoredExecutionHead(session: PostgresqlSession, processInstanceId: string): Promise<StoredExecutionHead | null> {
  const { rows: [row] } = await session.query({ text: headReadSql, values: [encodeByteText(processInstanceId)] });
  return row === undefined ? null : decodeStoredHead(row);
}

function decodeStoredHead(row: PostgresqlRow): StoredExecutionHead {
  try {
    const registration = decodeRegistration(row);
    return { registration, unknownToEngine: row.registration_unknown_since !== null, head: row.identity_json === null ? null : decodeHead(row, registration) };
  } catch (error: unknown) {
    throw new ExecutionPublicationStoredValueError(error);
  }
}

/**
 * `readStoredExecutionHead` for whoever goes on from there, which holds only where the stored history ends at the head. Damage
 * before its last part is found by whoever reads that part.
 */
export async function readStoredExecutionEnd(session: PostgresqlSession, processInstanceId: string): Promise<StoredExecutionHead | null> {
  const { rows: [row] } = await session.query({ text: endReadSql, values: [encodeByteText(processInstanceId)] });
  if (row === undefined) return null;
  const stored = decodeStoredHead(row);
  try {
    requireEnd(stored.head, [row.last_batch_revision, row.last_gap_revision]);
  } catch (error: unknown) {
    throw new ExecutionPublicationStoredValueError(error);
  }
  return stored;
}

function requireEnd(head: ExecutionPublicationHead | null, lastRevisions: readonly unknown[]): void {
  const end = Math.max(0, ...lastRevisions.map((value) => value === null ? 0 : requirePositive(value, "last stored revision")));
  const headRevision = head?.headRevision ?? 0;
  const producerHeadRevision = head?.producerHeadRevision ?? 0;
  if (end !== headRevision || producerHeadRevision < headRevision || (headRevision === 0 && producerHeadRevision > 0)) {
    throw new TypeError("the stored publication history does not end at its head");
  }
}

/** Whether two readings of one instance are of the same head, and so of the same history (`ExecutionPublicationHead`). */
export function sameExecutionHead(left: ExecutionPublicationHead | null, right: ExecutionPublicationHead | null): boolean {
  const head = (image: ExecutionPublicationHead | null) => image === null ? null : {
    identity: image.identity, status: image.status, headRevision: image.headRevision,
    producerHeadRevision: image.producerHeadRevision, current: image.current,
  };
  return sameCanonicalValue(head(left), head(right));
}

/**
 * Keeps every other writer of the instance's projections out until the transaction ends. It is a statement of its own,
 * before the read: a statement that waits for the lock goes on with the snapshot it took before it waited.
 */
export async function lockProjectedInstance(session: PostgresqlSession, processInstanceId: string): Promise<void> {
  await session.query({
    text: `
      SELECT process_instance_id
      FROM bpmn_platform.operate_process_instances
      WHERE process_instance_id = $1
      FOR UPDATE
    `,
    values: [encodeByteText(processInstanceId)],
  });
}

/**
 * Closes the registration of an instance retained to its end (`isFinal`), under the caller's `lockProjectedInstance`. That
 * lock is all it needs. The incident snapshot takes its own rows before the registration, so none of them is touched here.
 */
export async function closeFinishedRegistration(session: PostgresqlSession, processInstanceId: string): Promise<void> {
  await session.query({
    text: `
      UPDATE bpmn_platform.operate_process_instances
      SET observation = 'closed', history_read_at_epoch_ms = NULL, unknown_to_engine_since_epoch_ms = NULL
      WHERE process_instance_id = $1 AND (observation <> 'closed' OR history_read_at_epoch_ms IS NOT NULL)
    `,
    values: [encodeByteText(processInstanceId)],
  });
}

/**
 * Notes until when the engine's history of the instance is read, under the caller's `lockProjectedInstance`. A running
 * instance is read about twice a minute and the time is asked for in hours, so one of the last ten minutes stays.
 */
export async function noteHistoryRead(session: PostgresqlSession, image: ExecutionPublicationHead): Promise<void> {
  const nothingFollows = image.status === ExecutionPublicationProjectionStatus.EndedOutside;
  if (!nothingFollows && !isWhole(image)) return;
  await session.query({
    text: nothingFollows ? `
      UPDATE bpmn_platform.operate_process_instances
      SET history_read_at_epoch_ms = NULL
      WHERE process_instance_id = $1 AND history_read_at_epoch_ms IS NOT NULL
    ` : `
      UPDATE bpmn_platform.operate_process_instances
      SET history_read_at_epoch_ms = floor(extract(epoch FROM clock_timestamp()) * 1000)::bigint
      WHERE process_instance_id = $1
        AND history_read_at_epoch_ms < floor(extract(epoch FROM clock_timestamp()) * 1000)::bigint - 600000
    `,
    values: [encodeByteText(image.identity.processInstanceId)],
  });
}

/** Notes since when the engine does not know the instance, under the caller's `lockProjectedInstance`. */
export async function noteUnknownToEngine(session: PostgresqlSession, processInstanceId: string): Promise<void> {
  await session.query({
    text: `
      UPDATE bpmn_platform.operate_process_instances
      SET unknown_to_engine_since_epoch_ms = floor(extract(epoch FROM clock_timestamp()) * 1000)::bigint
      WHERE process_instance_id = $1 AND unknown_to_engine_since_epoch_ms IS NULL
    `,
    values: [encodeByteText(processInstanceId)],
  });
}

/** Notes that the engine knows the instance again, under the caller's `lockProjectedInstance`. */
export async function noteKnownToEngine(session: PostgresqlSession, processInstanceId: string): Promise<void> {
  await session.query({
    text: "UPDATE bpmn_platform.operate_process_instances SET unknown_to_engine_since_epoch_ms = NULL WHERE process_instance_id = $1",
    values: [encodeByteText(processInstanceId)],
  });
}

/** Whether both name one registration. What was observed of it may change between them: no page or mark depends on that. */
export function sameRegistration(left: OperateProcessRegistration, right: OperateProcessRegistration): boolean {
  return sameCanonicalValue(left, { ...right, observation: left.observation });
}

/** Whether whoever wrote `image` saw the instance whole: up to its producer's head, with the state committed there. */
function isWhole(image: ExecutionPublicationHead): boolean {
  return image.status === ExecutionPublicationProjectionStatus.Healthy &&
    image.current !== null &&
    image.headRevision === image.producerHeadRevision;
}

/** The gaps of the instance whose id is the SQL `processInstanceId`. A statement that reads execution batches reads them too. */
export function executionGapsSql(processInstanceId: string): string {
  return `COALESCE((
    SELECT jsonb_agg(jsonb_build_object(
      'after_revision', gap.after_revision::text,
      'through_revision', gap.through_revision::text,
      'noticed_at_epoch_ms', gap.noticed_at_epoch_ms::text,
      'early', gap.early
    ) ORDER BY gap.after_revision)
    FROM bpmn_platform.operate_execution_history_gaps AS gap
    WHERE gap.process_instance_id = ${processInstanceId}
  ), '[]'::jsonb)`;
}

export function decodeExecutionGaps(value: unknown): readonly ExecutionHistoryGap[] {
  if (!Array.isArray(value)) throw new TypeError("stored execution history gaps are not a list");
  return value.map((row: PostgresqlRow) => {
    if (typeof row.early !== "boolean") throw new TypeError("early must be a boolean");
    return {
      afterRevision: requireNonnegative(row.after_revision, "after_revision"),
      throughRevision: requirePositive(row.through_revision, "through_revision"),
      noticedAtEpochMs: requireNonnegative(row.noticed_at_epoch_ms, "noticed_at_epoch_ms"),
      ...(row.early ? { early: true } : {}),
    };
  });
}

/** Writes what one page added to `prior`. A whole image is written even where nothing changed, for the time it was seen at. */
export async function writeAppliedExecutionPublication(
  session: PostgresqlSession,
  prior: ExecutionPublicationHead,
  { head, gaps, batches }: ExecutionPublicationAddition,
): Promise<void> {
  if (sameExecutionHead(prior, head) && !isWhole(head)) return;
  await writeExecutionPublicationHeader(session, head);
  for (const { afterRevision, throughRevision, noticedAtEpochMs, early } of gaps) {
    await session.query({
      text: `
        INSERT INTO bpmn_platform.operate_execution_history_gaps (
          process_instance_id, after_revision, through_revision, noticed_at_epoch_ms, early
        ) VALUES ($1, $2, $3, $4, $5)
      `,
      values: [encodeByteText(head.identity.processInstanceId), afterRevision, throughRevision, noticedAtEpochMs, early === true],
    });
  }
  await insertExecutionPublicationBatches(session, head.identity.processInstanceId, batches);
}

/** Writes the header, stamped with the database's time exactly where `image` is whole. */
export async function writeExecutionPublicationHeader(
  session: PostgresqlSession,
  image: ExecutionPublicationHead,
): Promise<void> {
  await session.query({
    text: `
      INSERT INTO bpmn_platform.operate_execution_publications (
        process_instance_id, identity_json, status, head_revision,
        producer_head_revision, current_json, last_complete_observed_at_epoch_ms,
        current_process_status, current_stopped
      ) VALUES (
        $1, $2, $3, $4, $5, $6,
        CASE WHEN $7 THEN
          floor(extract(epoch FROM clock_timestamp()) * 1000)::bigint
        ELSE NULL END,
        $8, $9
      )
      ON CONFLICT (process_instance_id) DO UPDATE SET
        identity_json = excluded.identity_json,
        status = excluded.status,
        head_revision = excluded.head_revision,
        producer_head_revision = excluded.producer_head_revision,
        current_json = excluded.current_json,
        last_complete_observed_at_epoch_ms = excluded.last_complete_observed_at_epoch_ms,
        current_process_status = excluded.current_process_status,
        current_stopped = excluded.current_stopped
    `,
    values: [
      encodeByteText(image.identity.processInstanceId),
      canonicalText(image.identity),
      image.status,
      image.headRevision,
      image.producerHeadRevision,
      image.current === null ? null : canonicalText(image.current),
      isWhole(image),
      image.current?.state.status ?? null,
      image.current?.stopped ?? null,
    ],
  });
}

async function insertExecutionPublicationBatches(
  session: PostgresqlSession,
  processInstanceId: string,
  batches: readonly CommittedTransitionBatch[],
): Promise<void> {
  for (const batch of batches) {
    await session.query({
      text: `
        INSERT INTO bpmn_platform.operate_execution_publication_batches (
          process_instance_id, from_revision, through_revision, command_id, batch_json
        ) VALUES ($1, $2, $3, $4, $5)
      `,
      values: [
        encodeByteText(processInstanceId),
        batch.fromRevision,
        batch.throughRevision,
        encodeByteText(batch.commandId),
        canonicalText(batch),
      ],
    });
    for (const record of batch.transitions) {
      await session.query({
        text: `
          INSERT INTO bpmn_platform.operate_execution_publication_records (
            process_instance_id, revision, batch_from_revision, record_json
          ) VALUES ($1, $2, $3, $4)
        `,
        values: [
          encodeByteText(processInstanceId),
          record.revision,
          batch.fromRevision,
          canonicalText(record),
        ],
      });
    }
  }
}

export function encodeByteText(value: string): Uint8Array {
  if (value.length === 0 || !value.isWellFormed()) {
    throw new TypeError("PostgreSQL byte text must be nonempty well-formed Unicode");
  }
  return Buffer.from(value, "utf8");
}

export function sameCanonicalValue(left: unknown, right: unknown): boolean {
  return canonicalText(left) === canonicalText(right);
}

const registrationSql = `
    WITH registration AS MATERIALIZED (
      SELECT
        ordinal,
        process_instance_id,
        process_id,
        definition_version,
        source_sha256,
        public_identity_json,
        process_locator,
        observation,
        unknown_to_engine_since_epoch_ms
      FROM bpmn_platform.operate_process_instances
      WHERE process_instance_id = $1
    )
`;

const headColumnsSql = `
      r.ordinal AS registration_ordinal,
      r.process_instance_id AS registration_process_instance_id,
      r.process_id AS registration_process_id,
      r.definition_version AS registration_definition_version,
      r.source_sha256 AS registration_source_sha256,
      r.public_identity_json AS registration_identity_json,
      r.process_locator AS registration_locator,
      r.observation AS registration_observation,
      r.unknown_to_engine_since_epoch_ms::text AS registration_unknown_since,
      e.identity_json,
      e.status,
      e.head_revision,
      e.producer_head_revision,
      e.current_json
`;

const headReadSql = `${registrationSql}
    SELECT ${headColumnsSql}
    FROM registration r
    LEFT JOIN bpmn_platform.operate_execution_publications e
      ON e.process_instance_id = r.process_instance_id
`;

const endReadSql = `${registrationSql}
    SELECT ${headColumnsSql},
      (
        SELECT b.through_revision::text
        FROM bpmn_platform.operate_execution_publication_batches b
        WHERE b.process_instance_id = r.process_instance_id
        ORDER BY b.from_revision DESC
        LIMIT 1
      ) AS last_batch_revision,
      (
        SELECT gap.through_revision::text
        FROM bpmn_platform.operate_execution_history_gaps gap
        WHERE gap.process_instance_id = r.process_instance_id
        ORDER BY gap.after_revision DESC
        LIMIT 1
      ) AS last_gap_revision
    FROM registration r
    LEFT JOIN bpmn_platform.operate_execution_publications e
      ON e.process_instance_id = r.process_instance_id
`;

const publicationReadSql = `${registrationSql}
    SELECT ${headColumnsSql},
      ${executionGapsSql("r.process_instance_id")} AS execution_gaps,
      b.from_revision,
      b.through_revision,
      b.command_id,
      b.batch_json,
      x.revision,
      x.batch_from_revision,
      x.record_json
    FROM registration r
    LEFT JOIN bpmn_platform.operate_execution_publications e
      ON e.process_instance_id = r.process_instance_id
    LEFT JOIN bpmn_platform.operate_execution_publication_batches b
      ON b.process_instance_id = e.process_instance_id
    LEFT JOIN bpmn_platform.operate_execution_publication_records x
      ON x.process_instance_id = b.process_instance_id
      AND x.batch_from_revision = b.from_revision
    ORDER BY b.from_revision ASC NULLS LAST, x.revision ASC NULLS LAST
`;

function decodeStoredPublication(
  rows: readonly PostgresqlRow[],
): StoredExecutionPublication | null {
  const first = rows[0];
  if (first === undefined) return null;
  const registration = decodeRegistration(first);
  const unknownToEngine = first.registration_unknown_since !== null;
  if (first.identity_json === null) {
    requireAllNull(first, [
      "status", "head_revision", "producer_head_revision", "current_json", "from_revision",
      "through_revision", "command_id", "batch_json", "revision",
      "batch_from_revision", "record_json",
    ]);
    return { registration, image: null, unknownToEngine };
  }
  return { registration, image: decodeImage(rows, registration), unknownToEngine };
}

function decodeRegistration(row: PostgresqlRow): OperateProcessRegistration {
  const processInstanceId = decodeByteText(
    row.registration_process_instance_id,
    "registration_process_instance_id",
  );
  const identityJson = requireText(
    row.registration_identity_json,
    "registration_identity_json",
  );
  const instance = decodePublicProcessInstanceIdentity(JSON.parse(identityJson));
  if (
    JSON.stringify(instance) !== identityJson ||
    instance.processInstanceId !== processInstanceId ||
    instance.definition.processId !== decodeByteText(
      row.registration_process_id,
      "registration_process_id",
    ) ||
    instance.definition.version !== requirePositive(
      row.registration_definition_version,
      "registration_definition_version",
    ) ||
    instance.definition.source.sha256 !== requireText(
      row.registration_source_sha256,
      "registration_source_sha256",
    )
  ) {
    throw new TypeError("stored registration identity disagrees with its key");
  }
  return {
    ordinal: requirePositive(row.registration_ordinal, "registration_ordinal"),
    instance,
    locator: decodeByteText(row.registration_locator, "registration_locator"),
    observation: requireObservation(row.registration_observation),
  };
}

function decodeImage(
  rows: readonly PostgresqlRow[],
  registration: OperateProcessRegistration,
): ExecutionPublicationProjectionImage {
  const first = rows[0]!;
  const { identity, ...header } = decodeHead(first, registration);
  const batches = decodeBatches(rows);
  requireExactRecords(batches, rows);
  return replayStoredExecutionPublication(identity, header, batches, decodeExecutionGaps(first.execution_gaps));
}

function decodeHead(row: PostgresqlRow, registration: OperateProcessRegistration): ExecutionPublicationHead {
  const identity = projectionIdentityFromRegistration(registration);
  const storedIdentity = decodeExactJson(
    requireText(row.identity_json, "identity_json"),
    (value) => value as PublicationIdentity,
  );
  if (!sameCanonicalValue(identity, storedIdentity)) {
    throw new TypeError("stored publication identity disagrees with registration");
  }
  const header = decodeHeader(row);
  return { identity, ...header, current: decodeRetainedCurrent(identity, header, row.current_json) };
}

function decodeHeader(row: PostgresqlRow): Readonly<{
  status: ExecutionPublicationProjectionStatus;
  headRevision: number;
  producerHeadRevision: number | null;
}> {
  return {
    status: requireStatus(row.status),
    headRevision: requireNonnegative(row.head_revision, "head_revision"),
    producerHeadRevision: row.producer_head_revision === null
      ? null
      : requirePositive(row.producer_head_revision, "producer_head_revision"),
  };
}

/**
 * The state a projection retains, `null` for none, by the one rule of recovery and every reader: it is the state committed
 * at the projection's head, and is retained only while that is the producer's head too. Whether the projection is current
 * enough to be served is another question.
 */
export function decodeRetainedCurrent(
  identity: PublicationIdentity,
  { headRevision, producerHeadRevision }: Readonly<{ headRevision: number; producerHeadRevision: number | null }>,
  currentJson: unknown,
): CurrentCommittedExecution | null {
  if (currentJson === null) return null;
  const current = decodeExactJson(
    requireText(currentJson, "current_json"),
    (value) => value as CurrentCommittedExecution,
  );
  if (headRevision !== producerHeadRevision) {
    throw new TypeError("a stored current state is not of the producer's head");
  }
  decodeExecutionPublicationPage({
    ...identity,
    requestedAfterRevision: headRevision,
    pageThroughRevision: headRevision,
    headRevision,
    batches: [],
    current,
  }, { ...identity, afterRevision: headRevision, limit: 1 });
  return current;
}

function decodeBatches(rows: readonly PostgresqlRow[]): CommittedTransitionBatch[] {
  const batches: CommittedTransitionBatch[] = [];
  let priorFromRevision: number | null = null;
  for (const row of rows) {
    if (row.from_revision === null) continue;
    const fromRevision = requireNonnegative(row.from_revision, "from_revision");
    if (fromRevision === priorFromRevision) continue;
    const batch = decodeExactJson(
      requireText(row.batch_json, "batch_json"),
      (value) => value as CommittedTransitionBatch,
    );
    if (
      batch.fromRevision !== fromRevision ||
      batch.throughRevision !== requirePositive(row.through_revision, "through_revision") ||
      batch.commandId !== decodeByteText(row.command_id, "command_id")
    ) {
      throw new TypeError("stored publication batch columns disagree");
    }
    batches.push(batch);
    priorFromRevision = fromRevision;
  }
  return batches;
}

function requireExactRecords(
  batches: readonly CommittedTransitionBatch[],
  rows: readonly PostgresqlRow[],
): void {
  const expected = batches.flatMap((batch) => batch.transitions.map((record) => ({
    revision: record.revision,
    batchFromRevision: batch.fromRevision,
    encoded: canonicalText(record),
  })));
  const actual = rows.filter((row) => row.revision !== null);
  if (expected.length !== actual.length) {
    throw new TypeError("stored publication record count disagrees");
  }
  expected.forEach((record, index) => {
    const row = actual[index];
    if (
      row === undefined ||
      requirePositive(row.revision, "revision") !== record.revision ||
      requireNonnegative(row.batch_from_revision, "batch_from_revision") !==
        record.batchFromRevision ||
      requireText(row.record_json, "record_json") !== record.encoded
    ) {
      throw new TypeError("stored publication record changed");
    }
  });
}

function requireAllNull(row: PostgresqlRow, names: readonly string[]): void {
  for (const name of names) {
    if (row[name] !== null) throw new TypeError("publication outer join is inconsistent");
  }
}

function requireStatus(value: unknown): ExecutionPublicationProjectionStatus {
  switch (value) {
    case ExecutionPublicationProjectionStatus.Healthy:
    case ExecutionPublicationProjectionStatus.Gap:
    case ExecutionPublicationProjectionStatus.Unavailable:
    case ExecutionPublicationProjectionStatus.EndedOutside:
    case ExecutionPublicationProjectionStatus.Released:
      return value;
    default:
      throw new TypeError("stored publication status is invalid");
  }
}

function decodeExactJson<T>(
  encoded: string,
  decode: (value: unknown) => T,
): T {
  const decoded = decode(JSON.parse(encoded));
  if (canonicalText(decoded) !== encoded) {
    throw new TypeError("stored publication JSON is not canonical");
  }
  return decoded;
}

function decodeByteText(value: unknown, name: string): string {
  if (!(value instanceof Uint8Array) || value.byteLength === 0) {
    throw new TypeError(`${name} must be nonempty bytes`);
  }
  return decodeExactText(value);
}

function requireText(value: unknown, name: string): string {
  if (typeof value !== "string" || value.length === 0) {
    throw new TypeError(`${name} must be nonempty text`);
  }
  return value;
}

function requirePositive(value: unknown, name: string): number {
  const decoded = decodeInteger(value);
  if (decoded === null || decoded <= 0) {
    throw new RangeError(`${name} must be a positive safe integer`);
  }
  return decoded;
}

function requireNonnegative(value: unknown, name: string): number {
  const decoded = decodeInteger(value);
  if (decoded === null || decoded < 0) {
    throw new RangeError(`${name} must be a nonnegative safe integer`);
  }
  return decoded;
}

function decodeInteger(value: unknown): number | null {
  const decoded = typeof value === "string" && /^(?:0|[1-9][0-9]*)$/u.test(value)
    ? Number(value)
    : typeof value === "bigint" ? Number(value) : value;
  return typeof decoded === "number" && Number.isSafeInteger(decoded) ? decoded : null;
}

function canonicalText(value: unknown): string {
  return new TextDecoder().decode(serializeCanonicalExecutionPublicationValue(value));
}
