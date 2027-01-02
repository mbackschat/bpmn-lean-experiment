import type {
  PostgresqlRow,
  PostgresqlRuntime,
} from "@bpmn-lean/platform-postgresql-runtime";
import { decodeExactText } from "@bpmn-lean/platform-postgresql-runtime/exact-text";
import { columnKey, RecoveryCandidatePager } from "@bpmn-lean/platform-recovery-runtime";
import type {
  RecoveryCandidatePage,
  RecoveryCandidatePopulation,
} from "@bpmn-lean/platform-recovery-runtime";

import type { DefinitionReference } from "./contracts.js";
import type { DefinitionScheduleReference } from "./definition-schedule-contracts.js";
import { dueTimerProcessesSql } from "./postgresql-definition-timer-start-repository.js";
import { unreadHistoryDaysSql } from "./postgresql-history-days.js";

export const DefinitionsRecoveryFamily = {
  /** A process with versions whose engine registration has no recorded answer, registered in version order. */
  EngineRegistration: "definitions.engine-registration",
  ConfirmedRegistration: "definitions.confirmed-registration",
  DirectStart: "definitions.direct-start",
  Schedule: "definitions.schedule",
  MessageStart: "definitions.message-start",
  /** A process with a timer that the engine is to be told or asked of. */
  TimerStart: "definitions.timer-start",
  /** A version whose file nobody has read for its days of history. */
  HistoryDays: "definitions.history-days",
} as const;

export type DefinitionsRecoveryFamily =
  typeof DefinitionsRecoveryFamily[keyof typeof DefinitionsRecoveryFamily];

export type DefinitionsRecoveryCandidate =
  | Readonly<{
      family: typeof DefinitionsRecoveryFamily.EngineRegistration | typeof DefinitionsRecoveryFamily.TimerStart;
      processId: string;
    }>
  | Readonly<{
      family: typeof DefinitionsRecoveryFamily.ConfirmedRegistration;
      processInstanceId: string;
    }>
  | Readonly<{
      family: typeof DefinitionsRecoveryFamily.DirectStart;
      processInstanceId: string;
    }>
  | Readonly<{
      family: typeof DefinitionsRecoveryFamily.Schedule;
      reference: Readonly<{
        processId: string;
        version: number;
        scheduleId: string;
      }>;
    }>
  | Readonly<{
      family: typeof DefinitionsRecoveryFamily.MessageStart;
      publicationId: string;
    }>
  | Readonly<{
      family: typeof DefinitionsRecoveryFamily.HistoryDays;
      reference: DefinitionReference;
    }>;

const candidateLimit = 10_000;
const itemKeyByteLimit = 4_096;
const encoder = new TextEncoder();

/** Bounded, read-only candidate discovery for shared Definitions recovery; one source keeps the place of every family. */
export class PostgresqlDefinitionsRecoveryCandidateSource {
  readonly #runtime: PostgresqlRuntime;
  readonly #pager = new RecoveryCandidatePager();

  constructor(runtime: PostgresqlRuntime) {
    this.#runtime = runtime;
  }

  async listCandidateKeys(
    family: DefinitionsRecoveryFamily,
    limit: number,
  ): Promise<RecoveryCandidatePage> {
    requireLimit(limit);
    return await this.#pager.page(this.#runtime, {
      ...recoveryPopulation(family),
      family,
      itemKey: (row) => encodeDefinitionsRecoveryCandidateKey(decodeCandidateRow(family, row)),
    }, limit);
  }
}

/**
 * A schedule the engine keeps and nobody cancels has nothing to report before it is due, so asking at every poll would
 * only load the engine. It is a candidate again ten seconds early, for a database clock behind the engine's, so its
 * instance is shown as soon as it starts. The engine keeps a cancelled one until two minutes after its instant, so it is
 * asked to delete it only then. Both instants are canonical UTC text, whose order in "C" is that of time: a
 * cast would let one corrupt row fail the page of them all.
 */
const waitingSchedule = `
  schedule.state IN ('scheduled', 'cancelled')
  AND schedule.due_at COLLATE "C" > to_char(
    (clock_timestamp() + CASE schedule.state WHEN 'scheduled' THEN interval '10 seconds' ELSE interval '-2 minutes' END)
      AT TIME ZONE 'UTC',
    'YYYY-MM-DD"T"HH24:MI:SS.MS"Z"'
  )
`;

function recoveryPopulation(
  family: DefinitionsRecoveryFamily,
): Pick<RecoveryCandidatePopulation, "text" | "key"> {
  switch (family) {
    case DefinitionsRecoveryFamily.EngineRegistration:
      return {
        text: `
          SELECT DISTINCT definition.process_id
          FROM bpmn_platform.definition_versions AS definition
          WHERE NOT EXISTS (
            SELECT 1 FROM bpmn_platform.definition_engine_registrations AS registration
            WHERE registration.process_id = definition.process_id
              AND registration.version = definition.version
          )
        `,
        key: columnKey("process_id"),
      };
    case DefinitionsRecoveryFamily.ConfirmedRegistration:
      return {
        text: `
          SELECT process_instance_id
          FROM bpmn_platform.confirmed_process_instances
          WHERE state = 'confirmed' AND (operate_pending OR work_pending)
        `,
        key: columnKey("process_instance_id"),
      };
    case DefinitionsRecoveryFamily.DirectStart:
      return {
        text: `
          SELECT process_instance_id
          FROM bpmn_platform.confirmed_process_instances
          WHERE state IN ('reserved', 'starting', 'indeterminate')
        `,
        key: columnKey("process_instance_id"),
      };
    case DefinitionsRecoveryFamily.Schedule:
      return {
        text: `
          SELECT schedule.process_id, schedule.version, schedule.schedule_id
          FROM bpmn_platform.definition_schedules AS schedule
          WHERE (
            schedule.state IN ('creating', 'creatingHost', 'scheduled', 'cancelling')
            OR NOT schedule.cleanup_complete
            OR (
              schedule.state = 'started'
              AND NOT EXISTS (
                SELECT 1
                FROM bpmn_platform.confirmed_process_instances AS confirmed
                WHERE confirmed.process_instance_id = schedule.process_instance_id
                  AND confirmed.state IN ('confirmed', 'deleted')
              )
            )
          )
          AND NOT (${waitingSchedule})
        `,
        key: {
          columns: "process_id, version, schedule_id",
          place: "$2, $3, $4",
          of: (row) => [row.process_id, row.version, row.schedule_id],
        },
      };
    case DefinitionsRecoveryFamily.MessageStart:
      return {
        text: `
          SELECT publication.publication_id
          FROM bpmn_platform.message_start_publications AS publication
          WHERE publication.state IN ('reserved', 'starting', 'indeterminate')
            OR (publication.state = 'accepted' AND NOT publication.confirmation_stored)
        `,
        key: columnKey("publication_id"),
      };
    case DefinitionsRecoveryFamily.TimerStart:
      return {
        text: dueTimerProcessesSql("floor(extract(epoch FROM clock_timestamp()) * 1000)::bigint"),
        key: columnKey("process_id"),
      };
    case DefinitionsRecoveryFamily.HistoryDays:
      return {
        text: unreadHistoryDaysSql,
        key: { columns: "process_id, version", place: "$2, $3", of: (row) => [row.process_id, row.version] },
      };
    default:
      return assertNever(family);
  }
}

/** Encodes one closed candidate as strict canonical JSON bytes. */
export function encodeDefinitionsRecoveryCandidateKey(
  candidate: DefinitionsRecoveryCandidate,
): Uint8Array {
  const encoded = candidateKeyBytes(candidate);
  if (encoded.byteLength > itemKeyByteLimit) {
    throw new TypeError("Definitions recovery candidate key exceeds 4096 bytes");
  }
  return encoded;
}

/** The lease key of a schedule; `null` for one whose key is longer than a lease key may be, which no Worker ever recovers. */
export function definitionScheduleLeaseKey(reference: DefinitionScheduleReference): Uint8Array | null {
  const encoded = candidateKeyBytes({ family: DefinitionsRecoveryFamily.Schedule, reference });
  return encoded.byteLength > itemKeyByteLimit ? null : encoded;
}

function candidateKeyBytes(candidate: DefinitionsRecoveryCandidate): Uint8Array {
  let value: readonly unknown[];
  switch (candidate.family) {
    case DefinitionsRecoveryFamily.EngineRegistration:
    case DefinitionsRecoveryFamily.TimerStart:
      requireIdentity(candidate.processId, "processId");
      value = [candidate.processId];
      break;
    case DefinitionsRecoveryFamily.ConfirmedRegistration:
    case DefinitionsRecoveryFamily.DirectStart:
      requireIdentity(candidate.processInstanceId, "processInstanceId");
      value = [candidate.processInstanceId];
      break;
    case DefinitionsRecoveryFamily.Schedule:
      requireIdentity(candidate.reference.processId, "processId");
      requireVersion(candidate.reference.version);
      requireIdentity(candidate.reference.scheduleId, "scheduleId");
      value = [
        candidate.reference.processId,
        candidate.reference.version,
        candidate.reference.scheduleId,
      ];
      break;
    case DefinitionsRecoveryFamily.MessageStart:
      requireIdentity(candidate.publicationId, "publicationId");
      value = [candidate.publicationId];
      break;
    case DefinitionsRecoveryFamily.HistoryDays:
      requireIdentity(candidate.reference.processId, "processId");
      requireVersion(candidate.reference.version);
      value = [candidate.reference.processId, candidate.reference.version];
      break;
    default:
      return assertNever(candidate);
  }
  return encoder.encode(JSON.stringify(value));
}

/** Decodes only the exact canonical form for the supplied closed family. */
export function decodeDefinitionsRecoveryCandidateKey(
  family: DefinitionsRecoveryFamily,
  itemKey: Uint8Array,
): DefinitionsRecoveryCandidate {
  if (!(itemKey instanceof Uint8Array) || itemKey.byteLength === 0) {
    throw new TypeError("Definitions recovery candidate key must be nonempty bytes");
  }
  if (itemKey.byteLength > itemKeyByteLimit) {
    throw new TypeError("Definitions recovery candidate key exceeds 4096 bytes");
  }
  let value: unknown;
  try {
    value = JSON.parse(decodeExactText(itemKey));
  } catch (cause: unknown) {
    throw new TypeError("Definitions recovery candidate key is not UTF-8 JSON", {
      cause,
    });
  }
  if (!Array.isArray(value)) {
    throw new TypeError("Definitions recovery candidate key must be a JSON array");
  }
  let candidate: DefinitionsRecoveryCandidate;
  switch (family) {
    case DefinitionsRecoveryFamily.EngineRegistration:
    case DefinitionsRecoveryFamily.TimerStart:
      requireArrayLength(value, 1);
      requireIdentity(value[0], "processId");
      candidate = { family, processId: value[0] };
      break;
    case DefinitionsRecoveryFamily.ConfirmedRegistration:
    case DefinitionsRecoveryFamily.DirectStart:
      requireArrayLength(value, 1);
      requireIdentity(value[0], "processInstanceId");
      candidate = { family, processInstanceId: value[0] };
      break;
    case DefinitionsRecoveryFamily.Schedule:
      requireArrayLength(value, 3);
      requireIdentity(value[0], "processId");
      requireVersion(value[1]);
      requireIdentity(value[2], "scheduleId");
      candidate = {
        family,
        reference: {
          processId: value[0],
          version: value[1],
          scheduleId: value[2],
        },
      };
      break;
    case DefinitionsRecoveryFamily.MessageStart:
      requireArrayLength(value, 1);
      requireIdentity(value[0], "publicationId");
      candidate = { family, publicationId: value[0] };
      break;
    case DefinitionsRecoveryFamily.HistoryDays:
      requireArrayLength(value, 2);
      requireIdentity(value[0], "processId");
      requireVersion(value[1]);
      candidate = { family, reference: { processId: value[0], version: value[1] } };
      break;
    default:
      return assertNever(family);
  }
  if (!sameBytes(itemKey, encodeDefinitionsRecoveryCandidateKey(candidate))) {
    throw new TypeError("Definitions recovery candidate key is not canonical JSON");
  }
  return candidate;
}

function decodeCandidateRow(
  family: DefinitionsRecoveryFamily,
  row: PostgresqlRow,
): DefinitionsRecoveryCandidate {
  switch (family) {
    case DefinitionsRecoveryFamily.EngineRegistration:
    case DefinitionsRecoveryFamily.TimerStart:
      return { family, processId: decodeByteText(row.process_id) };
    case DefinitionsRecoveryFamily.ConfirmedRegistration:
    case DefinitionsRecoveryFamily.DirectStart:
      return {
        family,
        processInstanceId: decodeByteText(row.process_instance_id),
      };
    case DefinitionsRecoveryFamily.Schedule:
      return {
        family,
        reference: {
          processId: decodeByteText(row.process_id),
          version: decodeVersion(row.version),
          scheduleId: decodeByteText(row.schedule_id),
        },
      };
    case DefinitionsRecoveryFamily.MessageStart:
      return {
        family,
        publicationId: decodeByteText(row.publication_id),
      };
    case DefinitionsRecoveryFamily.HistoryDays:
      return { family, reference: { processId: decodeByteText(row.process_id), version: decodeVersion(row.version) } };
    default:
      return assertNever(family);
  }
}

function decodeByteText(value: unknown): string {
  if (!(value instanceof Uint8Array)) {
    throw new TypeError("PostgreSQL Definitions recovery identity must be bytea");
  }
  const decoded = decodeExactText(value);
  requireIdentity(decoded, "PostgreSQL recovery identity");
  return decoded;
}

function decodeVersion(value: unknown): number {
  const decoded = typeof value === "string" ? Number(value) : value;
  requireVersion(decoded);
  return decoded;
}

function requireLimit(limit: number): void {
  if (!Number.isSafeInteger(limit) || limit < 1 || limit > candidateLimit) {
    throw new TypeError("Definitions recovery candidate limit must be 1..10000");
  }
}

function requireIdentity(value: unknown, label: string): asserts value is string {
  if (
    typeof value !== "string" ||
    value.length === 0 ||
    !value.isWellFormed()
  ) {
    throw new TypeError(`${label} must be nonempty well-formed Unicode`);
  }
}

function requireVersion(value: unknown): asserts value is number {
  if (!Number.isSafeInteger(value) || (value as number) < 1) {
    throw new TypeError("Definitions recovery version must be a positive safe integer");
  }
}

function requireArrayLength(value: unknown[], length: number): void {
  if (value.length !== length) {
    throw new TypeError("Definitions recovery candidate key has the wrong shape");
  }
}

function sameBytes(left: Uint8Array, right: Uint8Array): boolean {
  return left.byteLength === right.byteLength &&
    left.every((value, index) => value === right[index]);
}

function assertNever(value: never): never {
  throw new TypeError(`Unsupported Definitions recovery family: ${String(value)}`);
}
