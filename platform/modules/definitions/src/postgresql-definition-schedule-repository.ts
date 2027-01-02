import { isDeepStrictEqual } from "node:util";

import type {
  PostgresqlRuntime,
  PostgresqlSession,
} from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlRow } from "@bpmn-lean/platform-postgresql-runtime";
import { readableItems, removeRecoveryItem } from "@bpmn-lean/platform-recovery-runtime";

import { DamagedEntryKind, UndecodableValueError } from "@bpmn-lean/platform-contracts";
import { failTheList, readableEntries, type PassOver } from "./damaged-entries.js";
import type { DefinitionReference } from "./contracts.js";
import {
  DefinitionScheduleIntegrityError,
  DefinitionScheduleState,
} from "./definition-schedule-contracts.js";
import type {
  DefinitionScheduleCancellationOrigin,
  DefinitionScheduleRecord,
  DefinitionScheduleReference,
  DefinitionScheduleRepository,
  DefinitionScheduleReservation,
  DefinitionScheduleTransition,
  NewDefinitionScheduleRecord,
} from "./definition-schedule-contracts.js";
import { dateHeld, isTerminalSchedule, requireCanonicalDueAt, requireOwnSchedule, requireRemovableSchedule, storedDueAt } from "./definition-schedule-values.js";
import {
  decodeNonemptyDefinitionMetadata,
  encodeNullablePostgresqlText,
  encodePostgresqlText,
  hasPostgresqlCode,
  metadataSqlValues,
  requireBoolean,
  requireNonemptyByteText,
  requireNonemptyString,
  requireNullableByteText,
  requireNullableString,
  requirePositiveSafeInteger,
  snapshotDefinitionMetadata,
} from "./postgresql-definition-values.js";
import { DefinitionsRecoveryFamily, definitionScheduleLeaseKey } from "./postgresql-definitions-recovery-candidate-source.js";

/** How often a reservation is tried whose date or ID was held, and was free by the time its holder was looked up. */
const reservationAttempts = 3;

/** Shared immutable Schedule intents and compare-and-set lifecycle storage. */
export class PostgresqlDefinitionScheduleRepository
  implements DefinitionScheduleRepository {
  readonly #runtime: PostgresqlRuntime;

  constructor(runtime: PostgresqlRuntime) {
    this.#runtime = runtime;
  }

  async reserve(
    record: NewDefinitionScheduleRecord,
  ): Promise<DefinitionScheduleReservation> {
    const exact = snapshotNewRecord(record);
    for (let attempt = 1; ; attempt += 1) {
      try {
        return await this.#insertOrFind(exact);
      } catch (error: unknown) {
        if (!hasPostgresqlCode(error, "23505")) throw error;
        const holder = await this.#holderOf(exact.identity.processInstanceId);
        if (holder !== null && !isDeepStrictEqual(holder.reference, exact.reference)) throw dateHeld(exact.reference, holder.reference, holder.state);
        // None holds the date: its holder was cancelled or removed in between, or it is the other private identity that is in use.
        if (attempt === reservationAttempts) {
          throw new DefinitionScheduleIntegrityError(
            "schedule private identity collides with another durable schedule",
          );
        }
      }
    }
  }

  async #insertOrFind(exact: NewDefinitionScheduleRecord): Promise<DefinitionScheduleReservation> {
    const result = await this.#runtime.query({
      text: `
        INSERT INTO bpmn_platform.definition_schedules (
          process_id, version, schedule_id, source_kind, source_id,
          source_sha256, source_byte_length, source_declared_encoding,
          source_decoded_as, source_overlay_id, source_overlay_sha256, semantic_profile, start_capabilities_json,
          timer_start_event_id, timer_duration_ms, due_at,
          process_instance_id, host_schedule_id,
          state, cleanup_complete, cancellation_origin,
          process_locator, refusal_code
        ) VALUES ($1, $2, $3, $4, $5, $6, $7, $8, $9, $10, $11, $12, $13, $14, $15, $16, $17, $18, 'creating', false, NULL, NULL, NULL)
        ON CONFLICT (process_id, version, schedule_id) DO NOTHING
        RETURNING *
      `,
      values: [
        encodePostgresqlText(exact.reference.processId),
        exact.reference.version,
        encodePostgresqlText(exact.reference.scheduleId),
        ...metadataSqlValues(exact.definition),
        encodePostgresqlText(exact.timerStart.startEventId),
        exact.timerStart.durationMs,
        exact.dueAt,
        encodePostgresqlText(exact.identity.processInstanceId),
        encodePostgresqlText(exact.identity.hostScheduleId),
      ],
    });
    const inserted = result.rows[0];
    if (inserted !== undefined) {
      return { inserted: true, record: requireOwnSchedule(exact.reference, decodeRecord(inserted)) };
    }
    const existing = await this.get(exact.reference);
    if (existing === null) {
      throw new DefinitionScheduleIntegrityError(
        "schedule conflict winner disappeared",
      );
    }
    return { inserted: false, record: existing };
  }

  async get(
    reference: DefinitionScheduleReference,
  ): Promise<DefinitionScheduleRecord | null> {
    return await getRecord(this.#runtime, reference);
  }

  async #holderOf(processInstanceId: string): Promise<DefinitionScheduleRecord | null> {
    const result = await this.#runtime.query({
      text: `
        SELECT * FROM bpmn_platform.definition_schedules
        WHERE process_instance_id = $1 AND state <> 'cancelled'
      `,
      values: [encodePostgresqlText(processInstanceId)],
    });
    const row = result.rows[0];
    return row === undefined ? null : decodeRecord(row);
  }

  async listForDefinition(
    reference: DefinitionReference,
    passOver: PassOver = failTheList,
  ): Promise<ReadonlyArray<DefinitionScheduleRecord>> {
    const result = await this.#runtime.query({
      text: `
        SELECT * FROM bpmn_platform.definition_schedules
        WHERE process_id = $1 AND version = $2
        ORDER BY schedule_id ASC
      `,
      values: [encodePostgresqlText(reference.processId), reference.version],
    });
    return readableEntries(DamagedEntryKind.PlannedStart, result.rows, (row) => {
      const record = decodeRecord(row);
      return requireOwnSchedule({ ...reference, scheduleId: record.reference.scheduleId }, record);
    }, passOver);
  }

  async listForReconciliation(reportUnreadable: (error: unknown) => void): Promise<ReadonlyArray<DefinitionScheduleReference>> {
    const result = await this.#runtime.query({
      text: `
        SELECT process_id, version, schedule_id FROM bpmn_platform.definition_schedules
        WHERE state IN ('creating', 'creatingHost', 'scheduled', 'cancelling', 'started')
          OR NOT cleanup_complete
        ORDER BY process_id ASC, version ASC, schedule_id ASC
      `,
    });
    return readableItems(result.rows, decodeReference, reportUnreadable);
  }

  async compareAndSet(
    judged: DefinitionScheduleRecord,
    transition: DefinitionScheduleTransition,
  ): Promise<DefinitionScheduleRecord | null> {
    const { reference } = judged;
    const next = applyTransition(judged, transition);
    requireLegalTransition(judged, next);
    return await this.#runtime.transaction(async (session) => {
      if (!isDeepStrictEqual(await getRecord(session, reference, true), judged)) return null;
      const result = await session.query({
        text: `
          UPDATE bpmn_platform.definition_schedules
          SET state = $1, cleanup_complete = $2, cancellation_origin = $3,
            process_locator = $4, refusal_code = $5
          WHERE process_id = $6 AND version = $7 AND schedule_id = $8
          RETURNING *
        `,
        values: [
          next.state,
          next.cleanupComplete,
          next.cancellationOrigin,
          encodeNullablePostgresqlText(next.processLocator),
          next.refusalCode,
          encodePostgresqlText(reference.processId),
          reference.version,
          encodePostgresqlText(reference.scheduleId),
        ],
      });
      const row = result.rows[0];
      return row === undefined ? null : requireOwnSchedule(reference, decodeRecord(row));
    });
  }

  async requestCancellation(
    reference: DefinitionScheduleReference,
  ): Promise<DefinitionScheduleRecord | null> {
    return await this.#runtime.transaction(async (session) => {
      const current = await getRecord(session, reference, true);
      if (current === null) return null;
      const transition = cancellationTransition(current);
      if (transition === null) return current;
      const next = applyTransition(current, transition);
      requireLegalTransition(current, next);
      const result = await session.query({
        text: `
          UPDATE bpmn_platform.definition_schedules
          SET state = $1, cleanup_complete = $2, cancellation_origin = $3
          WHERE process_id = $4 AND version = $5 AND schedule_id = $6
            AND state = $7
          RETURNING *
        `,
        values: [
          next.state,
          next.cleanupComplete,
          next.cancellationOrigin,
          encodePostgresqlText(reference.processId),
          reference.version,
          encodePostgresqlText(reference.scheduleId),
          current.state,
        ],
      });
      const row = result.rows[0];
      if (row === undefined) {
        throw new DefinitionScheduleIntegrityError(
          "locked schedule changed inside its cancellation transaction",
        );
      }
      return requireOwnSchedule(reference, decodeRecord(row));
    });
  }

  async remove(judged: DefinitionScheduleRecord): Promise<boolean> {
    requireRemovableSchedule(judged);
    const { reference } = judged;
    const itemKey = definitionScheduleLeaseKey(reference);
    return await this.#runtime.transaction(async (session) => {
      const remove = async (): Promise<boolean> => {
        if (!isDeepStrictEqual(await getRecord(session, reference, true), judged)) return false;
        await session.query({
          text: "DELETE FROM bpmn_platform.definition_schedules WHERE process_id = $1 AND version = $2 AND schedule_id = $3",
          values: [encodePostgresqlText(reference.processId), reference.version, encodePostgresqlText(reference.scheduleId)],
        });
        return true;
      };
      return itemKey === null ? await remove() : await removeRecoveryItem(session, { family: DefinitionsRecoveryFamily.Schedule, itemKey }, remove);
    });
  }
}

async function getRecord(
  session: PostgresqlSession,
  reference: DefinitionScheduleReference,
  lock: boolean = false,
): Promise<DefinitionScheduleRecord | null> {
  const result = await session.query({
    text: `
      SELECT * FROM bpmn_platform.definition_schedules
      WHERE process_id = $1 AND version = $2 AND schedule_id = $3
      ${lock ? "FOR UPDATE" : ""}
    `,
    values: [
      encodePostgresqlText(reference.processId),
      reference.version,
      encodePostgresqlText(reference.scheduleId),
    ],
  });
  const row = result.rows[0];
  return row === undefined ? null : requireOwnSchedule(reference, decodeRecord(row));
}

function snapshotNewRecord(
  record: NewDefinitionScheduleRecord,
): NewDefinitionScheduleRecord {
  const definition = snapshotDefinitionMetadata(record.definition);
  requireInputString(record.reference.processId, "reference.processId");
  requireInputString(record.reference.scheduleId, "reference.scheduleId");
  if (
    record.reference.version !== definition.version ||
    record.reference.processId !== definition.processId
  ) throw new TypeError("schedule reference must match its definition");
  requireInputString(record.timerStart.startEventId, "timerStart.startEventId");
  if (record.timerStart.durationMs !== null &&
      (!Number.isSafeInteger(record.timerStart.durationMs) ||
        record.timerStart.durationMs <= 0)) {
    throw new TypeError("timerStart.durationMs must be null or a positive safe integer");
  }
  const dueAt = requireCanonicalDueAt(record.dueAt);
  requireInputString(record.identity.processInstanceId, "processInstanceId");
  requireInputString(record.identity.hostScheduleId, "hostScheduleId");
  return {
    reference: { ...record.reference },
    definition,
    timerStart: { ...record.timerStart },
    dueAt,
    identity: { ...record.identity },
  };
}

function decodeReference(row: PostgresqlRow): DefinitionScheduleReference {
  return {
    processId: requireNonemptyByteText(row, "process_id"),
    version: requirePositiveSafeInteger(row, "version"),
    scheduleId: requireNonemptyByteText(row, "schedule_id"),
  };
}

export function decodePostgresqlDefinitionScheduleRecord(
  row: PostgresqlRow,
): DefinitionScheduleRecord {
  const definition = decodeNonemptyDefinitionMetadata(row);
  const timerStart = {
    startEventId: requireNonemptyByteText(row, "timer_start_event_id"),
    durationMs: row.timer_duration_ms === null
      ? null
      : requirePositiveSafeInteger(row, "timer_duration_ms"),
  };
  if (
    definition.startCapabilities.timerStarts.length !== 1 ||
    definition.startCapabilities.timerStarts[0]?.startEventId !== timerStart.startEventId ||
    definition.startCapabilities.timerStarts[0]?.durationMs !== timerStart.durationMs
  ) throw new UndecodableValueError("PostgreSQL schedule has divergent Timer Start capability");
  const dueAt = storedDueAt(requireNonemptyString(row, "due_at"));
  const state = decodeState(requireNonemptyString(row, "state"));
  const cancellationOrigin = decodeCancellationOrigin(
    requireNullableString(row, "cancellation_origin"),
  );
  const processLocator = requireNullableByteText(row, "process_locator");
  const refusalCode = requireNullableString(row, "refusal_code");
  requireStateFields(state, cancellationOrigin, processLocator, refusalCode);
  const cleanupComplete = requireBoolean(row, "cleanup_complete");
  if (!isTerminalSchedule(state) && cleanupComplete) {
    throw new UndecodableValueError("PostgreSQL schedule cleaned a nonterminal Schedule");
  }
  return {
    reference: decodeReference(row),
    definition,
    timerStart,
    dueAt,
    identity: {
      processInstanceId: requireNonemptyByteText(row, "process_instance_id"),
      hostScheduleId: requireNonemptyByteText(row, "host_schedule_id"),
    },
    state,
    cleanupComplete,
    cancellationOrigin,
    processLocator,
    refusalCode,
  };
}

const decodeRecord = decodePostgresqlDefinitionScheduleRecord;

function cancellationTransition(
  current: DefinitionScheduleRecord,
): DefinitionScheduleTransition | null {
  switch (current.state) {
    case DefinitionScheduleState.Creating:
      return { state: DefinitionScheduleState.Cancelled, cleanupComplete: true };
    case DefinitionScheduleState.CreatingHost:
    case DefinitionScheduleState.Scheduled:
      return {
        state: DefinitionScheduleState.Cancelling,
        cancellationOrigin: current.state,
      };
    case DefinitionScheduleState.Cancelling:
    case DefinitionScheduleState.Started:
    case DefinitionScheduleState.Refused:
    case DefinitionScheduleState.Missed:
    case DefinitionScheduleState.Cancelled:
      return null;
    default:
      return assertNever(current.state);
  }
}

function applyTransition(
  current: DefinitionScheduleRecord,
  transition: DefinitionScheduleTransition,
): DefinitionScheduleRecord {
  return {
    ...current,
    state: transition.state,
    cleanupComplete: transition.cleanupComplete ?? current.cleanupComplete,
    cancellationOrigin: transition.cancellationOrigin === undefined
      ? (transition.state === DefinitionScheduleState.Cancelling
          ? current.cancellationOrigin
          : null)
      : transition.cancellationOrigin,
    processLocator: transition.processLocator === undefined
      ? current.processLocator
      : transition.processLocator,
    refusalCode: transition.refusalCode === undefined
      ? current.refusalCode
      : transition.refusalCode,
  };
}

function requireLegalTransition(
  current: DefinitionScheduleRecord,
  next: DefinitionScheduleRecord,
): void {
  const legal = current.state === next.state
    ? isTerminalSchedule(current.state) && !current.cleanupComplete && next.cleanupComplete
    : legalNextStates(current.state).includes(next.state);
  if (!legal) {
    throw new DefinitionScheduleIntegrityError(
      `illegal schedule transition ${current.state} -> ${next.state}`,
    );
  }
  requireStateFields(
    next.state,
    next.cancellationOrigin,
    next.processLocator,
    next.refusalCode,
  );
}

function legalNextStates(
  state: DefinitionScheduleState,
): readonly DefinitionScheduleState[] {
  switch (state) {
    case DefinitionScheduleState.Creating:
      return [DefinitionScheduleState.CreatingHost, DefinitionScheduleState.Cancelled];
    case DefinitionScheduleState.CreatingHost:
      return [
        DefinitionScheduleState.Scheduled,
        DefinitionScheduleState.Cancelling,
        DefinitionScheduleState.Started,
        DefinitionScheduleState.Refused,
        DefinitionScheduleState.Missed,
      ];
    case DefinitionScheduleState.Scheduled:
      return [
        DefinitionScheduleState.Cancelling,
        DefinitionScheduleState.Started,
        DefinitionScheduleState.Refused,
        DefinitionScheduleState.Missed,
      ];
    case DefinitionScheduleState.Cancelling:
      return [
        DefinitionScheduleState.Cancelled,
        DefinitionScheduleState.Started,
        DefinitionScheduleState.Refused,
        DefinitionScheduleState.Missed,
      ];
    case DefinitionScheduleState.Started:
    case DefinitionScheduleState.Refused:
    case DefinitionScheduleState.Missed:
    case DefinitionScheduleState.Cancelled:
      return [];
    default:
      return assertNever(state);
  }
}

function requireStateFields(
  state: DefinitionScheduleState,
  origin: DefinitionScheduleCancellationOrigin | null,
  processLocator: string | null,
  refusalCode: string | null,
): void {
  if ((state === DefinitionScheduleState.Cancelling) !== (origin !== null)) {
    throw new UndecodableValueError("PostgreSQL schedule has invalid cancellation origin");
  }
  if ((state === DefinitionScheduleState.Started) !==
      (processLocator !== null)) {
    throw new UndecodableValueError("PostgreSQL schedule has invalid Process locator");
  }
  if (processLocator !== null && !isNonemptyWellFormed(processLocator)) {
    throw new UndecodableValueError("PostgreSQL schedule has malformed Process locator");
  }
  if ((state === DefinitionScheduleState.Refused) !== (refusalCode !== null)) {
    throw new UndecodableValueError("PostgreSQL schedule has invalid refusal code");
  }
  if (refusalCode !== null && !isNonemptyWellFormed(refusalCode)) {
    throw new UndecodableValueError("PostgreSQL schedule has malformed refusal code");
  }
}

function decodeState(value: string): DefinitionScheduleState {
  if (Object.values(DefinitionScheduleState).includes(value as DefinitionScheduleState)) {
    return value as DefinitionScheduleState;
  }
  throw new UndecodableValueError("PostgreSQL schedule has invalid state");
}

function decodeCancellationOrigin(
  value: string | null,
): DefinitionScheduleCancellationOrigin | null {
  if (value === null || value === DefinitionScheduleState.CreatingHost ||
      value === DefinitionScheduleState.Scheduled) return value;
  throw new UndecodableValueError("PostgreSQL schedule has invalid cancellation origin");
}

function requireInputString(value: string, label: string): void {
  if (!isNonemptyWellFormed(value)) {
    throw new TypeError(`${label} must be nonempty well-formed Unicode`);
  }
}

function isNonemptyWellFormed(value: string): boolean {
  return typeof value === "string" && value.length > 0 && value.isWellFormed();
}

function assertNever(value: never): never {
  throw new TypeError(`Unsupported definition schedule state: ${String(value)}`);
}
