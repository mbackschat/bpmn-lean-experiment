import {
  decodePublicProcessInstanceIdentity,
  serializeCanonicalExecutionPublicationValue,
} from "@bpmn-lean/platform-contracts";
import type {
  CommittedTransitionBatch,
  FlowNodeOccurrenceBatch,
} from "@bpmn-lean/platform-contracts";
import type {
  PostgresqlRow,
  PostgresqlSession,
} from "@bpmn-lean/platform-postgresql-runtime";
import { decodeExactText } from "@bpmn-lean/platform-postgresql-runtime/exact-text";

import {
  ExecutionPublicationProjectionStatus,
} from "./execution-publication-contracts.js";
import type {
  ExecutionPublicationHead,
  ExecutionPublicationProjectionImage,
} from "./execution-publication-contracts.js";
import {
  projectionIdentityFromRegistration,
  replayStoredExecutionPublication,
} from "./execution-publication-projection.js";
import { decodeExecutionGaps, decodeRetainedCurrent, executionGapsSql } from "./execution-publication-storage.js";
import {
  canonicalBatchText,
  canonicalOccurrenceText,
  createEmptyFlowNodeOccurrenceProjection,
  FlowNodeOccurrenceProjectionStatus,
  FlowNodeOccurrenceStoredValueError,
  isCompleteExecution,
  occurrenceIdentityFromRegistration,
  occurrenceIdentityText,
  replayStoredFlowNodeOccurrences,
} from "./flow-node-occurrence-projection.js";
import type {
  FlowNodeOccurrenceHead,
  FlowNodeOccurrenceProjectionImage,
  ProjectedFlowNodeOccurrence,
} from "./flow-node-occurrence-projection.js";
import type { OperateProcessRegistration } from "./incident-contracts.js";
import { countsAt, decodeStepContribution, stepCounts } from "./step-contribution.js";
import type { StepContribution, StepCounts } from "./step-contribution.js";

/** What the step of the occurrences goes on from: the ends of both histories, and nothing of what lies before. */
export type StoredOccurrenceEnd = Readonly<{
  registration: OperateProcessRegistration;
  execution: ExecutionPublicationHead | null;
  /** The batches of the execution after the head of the occurrences, at most `followingBatches`. */
  following: readonly CommittedTransitionBatch[];
  occurrence: FlowNodeOccurrenceHead | null;
  open: readonly ProjectedFlowNodeOccurrence[];
  /** The stored contribution to the statistics, which the page must find unchanged when it is written. */
  contribution: StoredContribution | null;
  executionSeenAtEpochMs: number | null;
}>;

export type StoredContribution = Readonly<{ text: string; value: StepContribution }>;

/** As many as a page of occurrences can have. */
const followingBatches = 100;

export type PostgresqlOccurrenceSnapshot = Readonly<{
  registration: OperateProcessRegistration;
  execution: ExecutionPublicationProjectionImage | null;
  occurrence: FlowNodeOccurrenceProjectionImage | null;
  /** When the stored execution was last seen whole; `null` where it is not, or was stored before that time was. */
  executionSeenAtEpochMs: number | null;
}>;

/** Whether the execution of a coherent read can admit a page now; until then occurrence recovery waits. */
export function hasReadyExecutionAuthority(
  end: StoredOccurrenceEnd,
): end is StoredOccurrenceEnd & Readonly<{ execution: ExecutionPublicationHead }> {
  return admitsOccurrences(end.execution, end.occurrence);
}

/** `hasReadyExecutionAuthority` of two heads. */
export function admitsOccurrences<Execution extends ExecutionPublicationHead>(
  execution: Execution | null, occurrence: FlowNodeOccurrenceHead | null,
): execution is Execution {
  return isCompleteExecution(execution) && execution.headRevision >= (occurrence?.headRevision ?? 0);
}

/** The head of the occurrences stored of a registered instance, which costs the same however long its history is. */
export async function readStoredOccurrenceHead(
  session: PostgresqlSession, registration: OperateProcessRegistration,
): Promise<FlowNodeOccurrenceHead | null> {
  const { rows: [row] } = await session.query({
    text: `
      SELECT
        identity_json AS occurrence_identity_json,
        status AS occurrence_status,
        head_revision::text AS occurrence_head_revision,
        producer_head_revision::text AS occurrence_producer_head_revision
      FROM bpmn_platform.operate_flow_node_occurrence_publications
      WHERE process_instance_id = $1
    `,
    values: [encodePostgresqlText(registration.instance.processInstanceId)],
  });
  if (row === undefined) return null;
  try {
    return decodeOccurrenceHead(row, registration);
  } catch (error: unknown) {
    throw new FlowNodeOccurrenceStoredValueError(error);
  }
}

/** As `sameExecutionHead`. */
export function sameOccurrenceHead(left: FlowNodeOccurrenceHead | null, right: FlowNodeOccurrenceHead | null): boolean {
  if (left === null || right === null) return left === right;
  return occurrenceIdentityText(left.identity) === occurrenceIdentityText(right.identity) && left.status === right.status &&
    left.headRevision === right.headRevision && left.producerHeadRevision === right.producerHeadRevision;
}

function decodeOccurrenceHead(row: PostgresqlRow, registration: OperateProcessRegistration): FlowNodeOccurrenceHead {
  const identity = occurrenceIdentityFromRegistration(registration);
  if (requireString(row, "occurrence_identity_json") !== occurrenceIdentityText(identity)) {
    throw new TypeError("stored occurrence identity disagrees with registration");
  }
  return {
    identity,
    status: requireOccurrenceStatus(row),
    headRevision: requireNonnegative(row, "occurrence_head_revision"),
    producerHeadRevision: requireNullablePositive(row, "occurrence_producer_head_revision"),
  };
}

/**
 * Reads, in one statement snapshot, what the step of the occurrences goes on from. What it costs grows with the open occurrences and
 * not with the length of the history. The parts are judged where they meet, and damage before that is found by whoever reads it.
 */
export async function readStoredOccurrenceEnd(session: PostgresqlSession, processInstanceId: string): Promise<StoredOccurrenceEnd | null> {
  const { rows: [row] } = await session.query({ text: endReadSql, values: [encodePostgresqlText(processInstanceId)] });
  try {
    return row === undefined ? null : decodeOccurrenceEnd(row);
  } catch (error: unknown) {
    throw new FlowNodeOccurrenceStoredValueError(error);
  }
}

const publicationHeadsSql = `
  p.ordinal::text AS registration_ordinal,
  p.public_identity_json,
  p.process_locator,
  p.observation,
  o.identity_json AS occurrence_identity_json,
  o.status AS occurrence_status,
  o.head_revision::text AS occurrence_head_revision,
  o.producer_head_revision::text AS occurrence_producer_head_revision,
  e.identity_json AS execution_identity_json,
  e.status AS execution_status,
  e.head_revision::text AS execution_head_revision,
  e.producer_head_revision::text AS execution_producer_head_revision,
  e.current_json AS execution_current_json,
  e.last_complete_observed_at_epoch_ms::text AS execution_observed_at_epoch_ms`;

const publicationsSql = `
  bpmn_platform.operate_process_instances p
  LEFT JOIN bpmn_platform.operate_execution_publications e
    ON e.process_instance_id = p.process_instance_id
  LEFT JOIN bpmn_platform.operate_flow_node_occurrence_publications o
    ON o.process_instance_id = p.process_instance_id`;

const endReadSql = `
  SELECT ${publicationHeadsSql},
    (
      SELECT b.through_revision::text
      FROM bpmn_platform.operate_flow_node_occurrence_batches b
      WHERE b.process_instance_id = p.process_instance_id
      ORDER BY b.from_revision DESC
      LIMIT 1
    ) AS last_occurrence_revision,
    COALESCE((
      SELECT jsonb_agg(jsonb_build_object(
        'from_revision', b.from_revision::text,
        'through_revision', b.through_revision::text,
        'command_id_hex', encode(b.command_id, 'hex'),
        'batch_json', b.batch_json
      ) ORDER BY b.from_revision)
      FROM (
        SELECT * FROM bpmn_platform.operate_execution_publication_batches AS stored
        WHERE stored.process_instance_id = p.process_instance_id AND stored.from_revision >= COALESCE(o.head_revision, 0)
        ORDER BY stored.from_revision
        LIMIT ${String(followingBatches)}
      ) AS b
    ), '[]'::jsonb) AS execution_batches,
    COALESCE((
      SELECT jsonb_agg(jsonb_build_object(
        'revision', r.revision::text,
        'batch_from_revision', r.batch_from_revision::text,
        'record_json', r.record_json
      ) ORDER BY r.revision)
      FROM bpmn_platform.operate_execution_publication_records r
      WHERE r.process_instance_id = p.process_instance_id
        AND r.revision > COALESCE(o.head_revision, 0)
        AND r.revision <= (
          SELECT next.through_revision
          FROM bpmn_platform.operate_execution_publication_batches AS next
          WHERE next.process_instance_id = p.process_instance_id AND next.from_revision = COALESCE(o.head_revision, 0)
        )
    ), '[]'::jsonb) AS execution_records,
    COALESCE((
      SELECT jsonb_agg(jsonb_build_object(
        'start_revision', n.start_revision::text,
        'start_index', n.start_index::text,
        'occurrence_json', n.occurrence_json
      ) ORDER BY n.start_revision, n.start_index)
      FROM bpmn_platform.operate_flow_node_occurrences n
      WHERE n.hosting_process_instance_id = p.process_instance_id AND ${isOpenOccurrenceSql("n")}
    ), '[]'::jsonb) AS open_occurrence_rows,
    (
      SELECT c.contribution_json
      FROM bpmn_platform.operate_step_contributions c
      WHERE c.process_instance_id = p.process_instance_id
    ) AS contribution_json
  FROM ${publicationsSql}
  WHERE p.process_instance_id = $1
`;

function decodeOccurrenceEnd(row: PostgresqlRow): StoredOccurrenceEnd {
  const registration = decodeRegistration(row);
  const execution = decodeExecutionHead(row, registration);
  const occurrence = row.occurrence_identity_json === null ? null : decodeOccurrenceHead(row, registration);
  const contribution = decodeStoredContribution(row);
  const executionSeenAtEpochMs = requireNullablePositive(row, "execution_observed_at_epoch_ms");
  // Lost occurrences stop before a gap, where the two histories no longer meet, and nothing goes on from them.
  if (occurrence?.status === FlowNodeOccurrenceProjectionStatus.Lost) {
    return { registration, execution, following: [], occurrence, open: [], contribution, executionSeenAtEpochMs };
  }
  const headRevision = occurrence?.headRevision ?? 0;
  requireOccurrenceEnd(row, execution, occurrence);
  const following = decodeExecutionBatches(row);
  requireFollowing(following, headRevision, execution?.headRevision ?? 0);
  requireExactExecutionRecords(following.slice(0, 1), requireObjectArray(row, "execution_records"));
  const open = decodeOccurrenceRows(row, "open_occurrence_rows");
  if (open.some(({ startRevision, terminal }) => startRevision > headRevision || terminal !== null)) {
    throw new TypeError("stored open occurrences do not belong to the head");
  }
  requireCountedOpenSteps(registration.instance.processInstanceId, open, countsAt(contribution?.value ?? null, headRevision));
  return { registration, execution, following, occurrence, open, contribution, executionSeenAtEpochMs };
}

function requireOccurrenceEnd(row: PostgresqlRow, execution: ExecutionPublicationHead | null, occurrence: FlowNodeOccurrenceHead | null): void {
  const { headRevision, producerHeadRevision } = occurrence ?? { headRevision: 0, producerHeadRevision: null };
  if ((requireNullablePositive(row, "last_occurrence_revision") ?? 0) !== headRevision) throw new TypeError("the stored occurrences do not end at their head");
  if (headRevision === 0 ? producerHeadRevision !== null
    : producerHeadRevision === null || producerHeadRevision < headRevision || execution === null || execution.headRevision < producerHeadRevision) {
    throw new TypeError("the stored occurrence head has no E1 authority");
  }
}

/** The batches follow each other from the occurrences' head on, to the end of the execution or as far as they were read. */
function requireFollowing(following: readonly CommittedTransitionBatch[], occurrenceHead: number, executionHead: number): void {
  let revision = occurrenceHead;
  for (const { fromRevision, throughRevision } of following) {
    if (fromRevision !== revision) throw new TypeError("stored E1 batches do not follow the occurrences");
    revision = throughRevision;
  }
  if (revision > executionHead || (following.length < followingBatches && revision !== executionHead)) throw new TypeError("stored E1 batches do not end at its head");
}

/** The count of the open steps is compared, since they are at hand. That of the ended ones is what the pages made of it. */
function requireCountedOpenSteps(processInstanceId: string, open: readonly ProjectedFlowNodeOccurrence[], counts: readonly StepCounts[] | null): void {
  if (counts === null) return;
  const counted = counts.filter(([, amount]) => amount > 0).map(([elementId, amount]) => [elementId, amount]);
  const stored = stepCounts(processInstanceId, open).map(([elementId, amount]) => [elementId, amount]);
  if (JSON.stringify(counted) !== JSON.stringify(stored)) throw new TypeError("stored open occurrences disagree with their count");
}

/** The stored contribution of the instance to the statistics. */
export async function readStoredContribution(session: PostgresqlSession, processInstanceId: string): Promise<StoredContribution | null> {
  const { rows: [row] } = await session.query({
    text: "SELECT contribution_json FROM bpmn_platform.operate_step_contributions WHERE process_instance_id = $1",
    values: [encodePostgresqlText(processInstanceId)],
  });
  try {
    return row === undefined ? null : decodeStoredContribution(row);
  } catch (error: unknown) {
    throw new FlowNodeOccurrenceStoredValueError(error);
  }
}

function decodeStoredContribution({ contribution_json: text }: PostgresqlRow): StoredContribution | null {
  return text === null ? null : { text: String(text), value: decodeStepContribution(text) };
}

/** Reads registration, occurrence state, and the retained E1, complete or not, in one statement snapshot. */
export async function readPostgresqlOccurrenceSnapshot(
  session: PostgresqlSession,
  processInstanceId: string,
): Promise<PostgresqlOccurrenceSnapshot | null> {
  const result = await session.query({
    text: `
      SELECT ${publicationHeadsSql},
        COALESCE((
          SELECT jsonb_agg(jsonb_build_object(
            'from_revision', b.from_revision::text,
            'through_revision', b.through_revision::text,
            'command_id_hex', encode(b.command_id, 'hex'),
            'batch_json', b.batch_json
          ) ORDER BY b.from_revision)
          FROM bpmn_platform.operate_execution_publication_batches b
          WHERE b.process_instance_id = p.process_instance_id
        ), '[]'::jsonb) AS execution_batches,
        COALESCE((
          SELECT jsonb_agg(jsonb_build_object(
            'revision', r.revision::text,
            'batch_from_revision', r.batch_from_revision::text,
            'record_json', r.record_json
          ) ORDER BY r.revision)
          FROM bpmn_platform.operate_execution_publication_records r
          WHERE r.process_instance_id = p.process_instance_id
        ), '[]'::jsonb) AS execution_records,
        ${executionGapsSql("p.process_instance_id")} AS execution_gaps,
        COALESCE((
          SELECT jsonb_agg(jsonb_build_object(
            'from_revision', b.from_revision::text,
            'through_revision', b.through_revision::text,
            'command_id_hex', encode(b.command_id, 'hex'),
            'batch_json', b.batch_json
          ) ORDER BY b.from_revision)
          FROM bpmn_platform.operate_flow_node_occurrence_batches b
          WHERE b.process_instance_id = p.process_instance_id
        ), '[]'::jsonb) AS occurrence_batches,
        COALESCE((
          SELECT jsonb_agg(jsonb_build_object(
            'start_revision', n.start_revision::text,
            'start_index', n.start_index::text,
            'occurrence_json', n.occurrence_json
          ) ORDER BY n.start_revision, n.start_index)
          FROM bpmn_platform.operate_flow_node_occurrences n
          WHERE n.hosting_process_instance_id = p.process_instance_id
        ), '[]'::jsonb) AS occurrence_rows
      FROM ${publicationsSql}
      WHERE p.process_instance_id = $1
    `,
    values: [encodePostgresqlText(processInstanceId)],
  });
  try {
    const row = result.rows[0];
    if (row === undefined) return null;
    return decodePostgresqlOccurrenceSnapshotRow(row);
  } catch (error: unknown) {
    if (error instanceof FlowNodeOccurrenceStoredValueError) throw error;
    throw new FlowNodeOccurrenceStoredValueError(error);
  }
}

function decodePostgresqlOccurrenceSnapshotRow(row: PostgresqlRow): PostgresqlOccurrenceSnapshot {
  const registration = decodeRegistration(row);
  const execution = decodeExecution(row, registration);
  return {
    registration,
    execution,
    occurrence: decodeOccurrence(row, registration, execution),
    executionSeenAtEpochMs: requireNullablePositive(row, "execution_observed_at_epoch_ms"),
  };
}

/**
 * Whether the stored occurrence `row` does not say how it ended, which a damaged one does not either. The text is canonical,
 * and a quotation mark within an id is escaped, so that nothing else in it reads like this. PostgreSQL cannot be asked for the member itself: `jsonb` refuses a text with an
 * escaped U+0000, which an id may hold.
 */
export function isOpenOccurrenceSql(row: string): string {
  return `position('"terminal":"' in ${row}.occurrence_json) = 0`;
}

export function encodePostgresqlText(value: string): Buffer {
  const exact = requireInputText(value, "PostgreSQL exact text");
  return Buffer.from(exact, "utf8");
}

/** The registration alone of a row with the columns of `publicationHeadsSql`. */
export function decodeRegistration(row: PostgresqlRow): OperateProcessRegistration {
  const encoded = requireString(row, "public_identity_json");
  const instance = decodePublicProcessInstanceIdentity(JSON.parse(encoded));
  if (JSON.stringify(instance) !== encoded) {
    throw new TypeError("stored Process instance identity is not canonical");
  }
  const observation = requireString(row, "observation");
  if (
    observation !== "active" &&
    observation !== "closed" &&
    observation !== "indeterminate"
  ) {
    throw new TypeError("stored Process instance observation is invalid");
  }
  return {
    ordinal: requirePositive(row, "registration_ordinal"),
    instance,
    locator: requireByteText(row, "process_locator"),
    observation,
  };
}

function decodeExecutionHead(row: PostgresqlRow, registration: OperateProcessRegistration): ExecutionPublicationHead | null {
  if (row.execution_identity_json === null) return null;
  const identity = projectionIdentityFromRegistration(registration);
  const storedIdentity = decodeExactJson(
    requireString(row, "execution_identity_json"),
    (value) => value,
    canonicalText,
  );
  if (canonicalText(identity) !== canonicalText(storedIdentity)) {
    throw new TypeError("stored E1 identity disagrees with registration");
  }
  const status = requireExecutionStatus(row);
  const headRevision = requireNonnegative(row, "execution_head_revision");
  const producerHeadRevision = requireNullablePositive(
    row,
    "execution_producer_head_revision",
  );
  return { identity, status, headRevision, producerHeadRevision, current: decodeRetainedCurrent(identity, { headRevision, producerHeadRevision }, row.execution_current_json) };
}

function decodeExecution(
  row: PostgresqlRow,
  registration: OperateProcessRegistration,
): ExecutionPublicationProjectionImage | null {
  const head = decodeExecutionHead(row, registration);
  if (head === null) return null;
  const batches = decodeExecutionBatches(row);
  requireExactExecutionRecords(batches, requireObjectArray(row, "execution_records"));
  return replayStoredExecutionPublication(head.identity, head, batches, decodeExecutionGaps(row.execution_gaps));
}

function decodeExecutionBatches(row: PostgresqlRow): CommittedTransitionBatch[] {
  return requireObjectArray(row, "execution_batches").map((stored) => {
    const encoded = requireString(stored, "batch_json");
    const batch = decodeExactJson(
      encoded,
      (value) => value as CommittedTransitionBatch,
      canonicalText,
    );
    if (
      batch.fromRevision !== requireNonnegative(stored, "from_revision") ||
      batch.throughRevision !== requirePositive(stored, "through_revision") ||
      batch.commandId !== requireHexByteText(stored, "command_id_hex")
    ) {
      throw new TypeError("stored E1 batch columns disagree");
    }
    return batch;
  });
}

function requireExactExecutionRecords(
  batches: readonly CommittedTransitionBatch[],
  rows: readonly PostgresqlRow[],
): void {
  const expected = batches.flatMap((batch) => batch.transitions.map((record) => ({
    revision: record.revision,
    batchFromRevision: batch.fromRevision,
    encoded: canonicalText(record),
  })));
  if (expected.length !== rows.length) {
    throw new TypeError("stored E1 record count disagrees");
  }
  expected.forEach((record, index) => {
    const row = rows[index];
    if (
      row === undefined ||
      requirePositive(row, "revision") !== record.revision ||
      requireNonnegative(row, "batch_from_revision") !== record.batchFromRevision ||
      requireString(row, "record_json") !== record.encoded
    ) {
      throw new TypeError("stored E1 record changed");
    }
  });
}

function decodeOccurrence(
  row: PostgresqlRow,
  registration: OperateProcessRegistration,
  execution: ExecutionPublicationProjectionImage | null,
): FlowNodeOccurrenceProjectionImage | null {
  if (row.occurrence_identity_json === null) return null;
  const { identity, status, headRevision, producerHeadRevision } = decodeOccurrenceHead(row, registration);
  const batches = decodeOccurrenceBatches(row);
  let image = createEmptyFlowNodeOccurrenceProjection(identity);
  if (headRevision > 0) {
    if (producerHeadRevision === null || execution === null) {
      throw new TypeError("positive occurrence head has no E1 authority");
    }
    image = replayStoredFlowNodeOccurrences(identity, producerHeadRevision, batches, execution);
  } else if (batches.length > 0 || producerHeadRevision !== null) {
    throw new TypeError("revision-zero occurrence projection retained content");
  }
  const storedOccurrences = decodeOccurrenceRows(row, "occurrence_rows");
  if (
    image.headRevision !== headRevision ||
    storedOccurrences.length !== image.occurrences.length ||
    storedOccurrences.some((occurrence, index) =>
      canonicalOccurrenceText(occurrence) !==
        canonicalOccurrenceText(image.occurrences[index]!)
    )
  ) {
    throw new TypeError("stored occurrence projection columns disagree");
  }
  return { ...image, status };
}

function decodeOccurrenceBatches(row: PostgresqlRow): FlowNodeOccurrenceBatch[] {
  return requireObjectArray(row, "occurrence_batches").map((stored) => {
    const encoded = requireString(stored, "batch_json");
    const batch = JSON.parse(encoded) as FlowNodeOccurrenceBatch;
    if (
      canonicalBatchText(batch) !== encoded ||
      batch.fromRevision !== requireNonnegative(stored, "from_revision") ||
      batch.throughRevision !== requirePositive(stored, "through_revision") ||
      batch.commandId !== requireHexByteText(stored, "command_id_hex")
    ) {
      throw new TypeError("stored occurrence batch columns disagree");
    }
    return batch;
  });
}

function decodeOccurrenceRows(row: PostgresqlRow, field: "occurrence_rows" | "open_occurrence_rows"): ProjectedFlowNodeOccurrence[] {
  return requireObjectArray(row, field).map((stored) => {
    const encoded = requireString(stored, "occurrence_json");
    const occurrence = JSON.parse(encoded) as ProjectedFlowNodeOccurrence;
    if (
      canonicalOccurrenceText(occurrence) !== encoded ||
      occurrence.startRevision !== requirePositive(stored, "start_revision") ||
      occurrence.startIndex !== requireNonnegative(stored, "start_index")
    ) {
      throw new TypeError("stored occurrence row columns disagree");
    }
    return occurrence;
  });
}

function requireExecutionStatus(row: PostgresqlRow): ExecutionPublicationProjectionStatus {
  switch (row.execution_status) {
    case ExecutionPublicationProjectionStatus.Healthy:
    case ExecutionPublicationProjectionStatus.Gap:
    case ExecutionPublicationProjectionStatus.Unavailable:
    case ExecutionPublicationProjectionStatus.EndedOutside:
    case ExecutionPublicationProjectionStatus.Released:
      return row.execution_status;
    default:
      throw new TypeError("stored E1 status is invalid");
  }
}

function requireOccurrenceStatus(row: PostgresqlRow): FlowNodeOccurrenceProjectionStatus {
  switch (row.occurrence_status) {
    case FlowNodeOccurrenceProjectionStatus.Healthy:
    case FlowNodeOccurrenceProjectionStatus.Gap:
    case FlowNodeOccurrenceProjectionStatus.Unavailable:
    case FlowNodeOccurrenceProjectionStatus.EndedOutside:
    case FlowNodeOccurrenceProjectionStatus.Lost:
      return row.occurrence_status;
    default:
      throw new TypeError("stored occurrence status is invalid");
  }
}

function decodeExactJson<T>(
  encoded: string,
  decode: (value: unknown) => T,
  encode: (value: T) => string,
): T {
  const decoded = decode(JSON.parse(encoded));
  if (encode(decoded) !== encoded) {
    throw new TypeError("stored publication JSON is not canonical");
  }
  return decoded;
}

function canonicalText(value: unknown): string {
  return new TextDecoder().decode(serializeCanonicalExecutionPublicationValue(value));
}

function requireObjectArray(row: PostgresqlRow, field: string): PostgresqlRow[] {
  const value = row[field];
  if (
    !Array.isArray(value) ||
    value.some((item) => typeof item !== "object" || item === null || Array.isArray(item))
  ) {
    throw new TypeError(`PostgreSQL stored value has invalid ${field}`);
  }
  return value as PostgresqlRow[];
}

function requireString(row: PostgresqlRow, field: string): string {
  const value = row[field];
  if (typeof value !== "string" || value.length === 0) {
    throw new TypeError(`PostgreSQL stored value has invalid ${field}`);
  }
  return value;
}

function requireByteText(row: PostgresqlRow, field: string): string {
  const value = row[field];
  if (!(value instanceof Uint8Array)) {
    throw new TypeError(`PostgreSQL stored value has invalid ${field}`);
  }
  try {
    return requireInputText(decodeExactText(value), field);
  } catch (error: unknown) {
    throw new TypeError(`PostgreSQL stored value has invalid ${field}`, { cause: error });
  }
}

function requireHexByteText(row: PostgresqlRow, field: string): string {
  const value = requireString(row, field);
  if (!/^(?:[0-9a-f]{2})+$/u.test(value)) {
    throw new TypeError(`PostgreSQL stored value has invalid ${field}`);
  }
  try {
    return requireInputText(decodeExactText(Buffer.from(value, "hex")), field);
  } catch (error: unknown) {
    throw new TypeError(`PostgreSQL stored value has invalid ${field}`, { cause: error });
  }
}

function requirePositive(row: PostgresqlRow, field: string): number {
  const value = requireSafeInteger(row, field);
  if (value <= 0) throw new TypeError(`PostgreSQL stored value has invalid ${field}`);
  return value;
}

function requireNonnegative(row: PostgresqlRow, field: string): number {
  const value = requireSafeInteger(row, field);
  if (value < 0) throw new TypeError(`PostgreSQL stored value has invalid ${field}`);
  return value;
}

function requireNullablePositive(row: PostgresqlRow, field: string): number | null {
  return row[field] === null ? null : requirePositive(row, field);
}

function requireSafeInteger(row: PostgresqlRow, field: string): number {
  const raw = row[field];
  const value = typeof raw === "string" && /^(?:0|[1-9][0-9]*)$/u.test(raw)
    ? Number(raw)
    : raw;
  if (typeof value !== "number" || !Number.isSafeInteger(value)) {
    throw new TypeError(`PostgreSQL stored value has invalid ${field}`);
  }
  return value;
}

function requireInputText(value: string, field: string): string {
  if (typeof value !== "string" || value.length === 0 || !value.isWellFormed()) {
    throw new TypeError(`${field} must be nonempty well-formed text`);
  }
  return value;
}
