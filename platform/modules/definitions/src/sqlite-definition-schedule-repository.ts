import { definitionSchedulesIndexesSql, definitionSchedulesTableSql } from "./definition-sqlite-tables.js";
import { decodeStoredSourceOverlayIdentity, sourceOverlaySqlValues } from "./definition-overlay-values.js";
import { exactRows, readableItems, withExactTexts } from "@bpmn-lean/platform-recovery-runtime";
import { DatabaseSync } from "node:sqlite";
import type { SQLOutputValue } from "node:sqlite";
import { isDeepStrictEqual } from "node:util";

import { DamagedEntryKind, UndecodableValueError } from "@bpmn-lean/platform-contracts";
import { failTheList, readableEntries, type PassOver } from "./damaged-entries.js";
import type {
  DefinitionMetadata,
    DefinitionReference,
} from "./contracts.js";
import {
  decodeDefinitionStartCapabilities,
  encodeDefinitionStartCapabilities,
} from "./definition-capabilities.js";
import {
  DefinitionScheduleIntegrityError,
  DefinitionScheduleState,
} from "./definition-schedule-contracts.js";
import { dateHeld, isTerminalSchedule, requireCanonicalDueAt, requireOwnSchedule, requireRemovableSchedule, storedDueAt } from "./definition-schedule-values.js";
import { requireDefinitionDatabaseSchemaEpoch } from "./database-schema-epoch.js";
import { immediately } from "./sqlite-immediate-transaction.js";
import type {
  DefinitionScheduleCancellationOrigin,
  DefinitionScheduleRecord,
  DefinitionScheduleReference,
  DefinitionScheduleRepository,
  DefinitionScheduleReservation,
  DefinitionScheduleTransition,
  NewDefinitionScheduleRecord,
} from "./definition-schedule-contracts.js";

const defaultBusyTimeoutMs = 5_000;

/** Durable immutable schedule intents and compare-and-set lifecycle transitions. */
export class SqliteDefinitionScheduleRepository
implements DefinitionScheduleRepository {
  readonly #database: DatabaseSync;

  constructor(databaseFile: string, busyTimeoutMs: number = defaultBusyTimeoutMs) {
    requirePositiveSafeInteger(busyTimeoutMs, "busyTimeoutMs");
    this.#database = new DatabaseSync(databaseFile);
    this.#database.exec(`PRAGMA busy_timeout = ${busyTimeoutMs}`);
    try {
      requireDefinitionDatabaseSchemaEpoch(this.#database);
      initializeSchema(this.#database);
    } catch (error: unknown) {
      this.#database.close();
      throw error;
    }
  }

  get isOpen(): boolean {
    return this.#database.isOpen;
  }

  async reserve(
    record: NewDefinitionScheduleRecord,
  ): Promise<DefinitionScheduleReservation> {
    this.#database.exec("BEGIN IMMEDIATE");
    try {
      const existing = this.#get(record.reference);
      if (existing !== null) {
        this.#database.exec("COMMIT");
        return { inserted: false, record: existing };
      }
      const holder = this.#database.prepare(
        "SELECT process_id, version, schedule_id, state FROM definition_schedules WHERE process_instance_id = ? AND state <> 'cancelled'",
      ).get(record.identity.processInstanceId);
      if (holder !== undefined) throw dateHeld(record.reference, decodeReference(holder), holder.state);
      this.#insert(record);
      const inserted = this.#require(record.reference);
      this.#database.exec("COMMIT");
      return { inserted: true, record: inserted };
    } catch (error: unknown) {
      if (this.#database.isTransaction) {
        this.#database.exec("ROLLBACK");
      }
      if (isSqliteConstraint(error)) {
        throw new DefinitionScheduleIntegrityError(
          "schedule private identity collides with another durable schedule",
        );
      }
      throw error;
    }
  }

  async get(
    reference: DefinitionScheduleReference,
  ): Promise<DefinitionScheduleRecord | null> {
    return this.#get(reference);
  }

  async listForDefinition(
    reference: DefinitionReference,
    passOver: PassOver = failTheList,
  ): Promise<ReadonlyArray<DefinitionScheduleRecord>> {
    return readableEntries(DamagedEntryKind.PlannedStart, exactRows(this.#database.prepare(`
      ${selectColumns}
      WHERE process_id = ? AND version = ?
      ORDER BY schedule_id COLLATE BINARY ASC
    `), reference.processId, reference.version), (row) => {
      const record = decodeRecord(row);
      return requireOwnSchedule({ ...reference, scheduleId: record.reference.scheduleId }, record);
    }, passOver);
  }

  async listForReconciliation(reportUnreadable: (error: unknown) => void): Promise<ReadonlyArray<DefinitionScheduleReference>> {
    const open = this.#database.prepare(`
      SELECT CAST(process_id AS BLOB) AS process_id, version, CAST(schedule_id AS BLOB) AS schedule_id
      FROM definition_schedules
      WHERE state IN ('creating', 'creatingHost', 'scheduled', 'cancelling', 'started')
         OR cleanup_complete = 0
      ORDER BY process_id COLLATE BINARY ASC, version ASC,
        schedule_id COLLATE BINARY ASC
    `);
    // As a number, one integer beyond 2^53 would fail the read of every row.
    open.setReadBigInts(true);
    return readableItems(open.all(), (row) =>
      decodeReference({ ...withExactTexts(row, "process_id", "schedule_id"), version: Number(row.version) }), reportUnreadable);
  }

  async compareAndSet(
    judged: DefinitionScheduleRecord,
    transition: DefinitionScheduleTransition,
  ): Promise<DefinitionScheduleRecord | null> {
    const { reference } = judged;
    const next = applyTransition(judged, transition);
    requireLegalTransition(judged, next);
    return immediately(this.#database, () => {
      if (!isDeepStrictEqual(this.#get(reference), judged)) return null;
      const row = this.#database.prepare(`
        UPDATE definition_schedules
        SET state = ?, cleanup_complete = ?, cancellation_origin = ?,
          process_locator = ?, refusal_code = ?
        WHERE process_id = ? AND version = ? AND schedule_id = ?
        RETURNING *
      `).get(
        next.state,
        next.cleanupComplete ? 1 : 0,
        next.cancellationOrigin,
        next.processLocator,
        next.refusalCode,
        reference.processId,
        reference.version,
        reference.scheduleId,
      );
      return row === undefined ? null : requireOwnSchedule(reference, decodeRecord(row));
    });
  }

  async requestCancellation(
    reference: DefinitionScheduleReference,
  ): Promise<DefinitionScheduleRecord | null> {
    this.#database.exec("BEGIN IMMEDIATE");
    try {
      const current = this.#get(reference);
      if (current === null) {
        this.#database.exec("COMMIT");
        return null;
      }
      let transition: DefinitionScheduleTransition | null = null;
      switch (current.state) {
        case DefinitionScheduleState.Creating:
          transition = {
            state: DefinitionScheduleState.Cancelled,
            cleanupComplete: true,
          };
          break;
        case DefinitionScheduleState.CreatingHost:
        case DefinitionScheduleState.Scheduled:
          transition = {
            state: DefinitionScheduleState.Cancelling,
            cancellationOrigin: current.state,
          };
          break;
        case DefinitionScheduleState.Cancelling:
        case DefinitionScheduleState.Started:
        case DefinitionScheduleState.Refused:
        case DefinitionScheduleState.Missed:
        case DefinitionScheduleState.Cancelled:
          break;
        default:
          assertNever(current.state);
      }
      if (transition !== null) {
        const next = applyTransition(current, transition);
        requireLegalTransition(current, next);
        this.#database.prepare(`
          UPDATE definition_schedules
          SET state = ?, cleanup_complete = ?, cancellation_origin = ?
          WHERE process_id = ? AND version = ? AND schedule_id = ?
            AND state = ?
        `).run(
          next.state,
          next.cleanupComplete ? 1 : 0,
          next.cancellationOrigin,
          reference.processId,
          reference.version,
          reference.scheduleId,
          current.state,
        );
      }
      const result = this.#require(reference);
      this.#database.exec("COMMIT");
      return result;
    } catch (error: unknown) {
      if (this.#database.isTransaction) {
        this.#database.exec("ROLLBACK");
      }
      throw error;
    }
  }

  async remove(judged: DefinitionScheduleRecord): Promise<boolean> {
    requireRemovableSchedule(judged);
    const { reference } = judged;
    return immediately(this.#database, () => {
      if (!isDeepStrictEqual(this.#get(reference), judged)) return false;
      this.#database.prepare("DELETE FROM definition_schedules WHERE process_id = ? AND version = ? AND schedule_id = ?")
        .run(reference.processId, reference.version, reference.scheduleId);
      return true;
    });
  }

  close(): void {
    if (this.#database.isOpen) {
      this.#database.close();
    }
  }

  #get(reference: DefinitionScheduleReference): DefinitionScheduleRecord | null {
    const row = this.#database.prepare(`
      ${selectColumns}
      WHERE process_id = ? AND version = ? AND schedule_id = ?
    `).get(reference.processId, reference.version, reference.scheduleId);
    return row === undefined ? null : requireOwnSchedule(reference, decodeRecord(row));
  }

  #require(reference: DefinitionScheduleReference): DefinitionScheduleRecord {
    const record = this.#get(reference);
    if (record === null) {
      throw new DefinitionScheduleIntegrityError(
        "schedule row disappeared inside its database transaction",
      );
    }
    return record;
  }

  #insert(record: NewDefinitionScheduleRecord): void {
    this.#database.prepare(`
      INSERT INTO definition_schedules (
        process_id, version, schedule_id, source_kind, source_id, source_sha256,
        source_byte_length, source_declared_encoding, source_decoded_as,
        source_overlay_id, source_overlay_sha256, semantic_profile, start_capabilities_json, timer_start_event_id,
        timer_duration_ms, due_at, process_instance_id, host_schedule_id, state,
        cleanup_complete, cancellation_origin, process_locator, refusal_code
      ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, 0, NULL, NULL, NULL)
    `).run(
      record.reference.processId,
      record.reference.version,
      record.reference.scheduleId,
      record.definition.source.kind,
      record.definition.source.id,
      record.definition.source.sha256,
      record.definition.source.byteLength,
      record.definition.source.declaredEncoding,
      record.definition.source.decodedAs,
      ...sourceOverlaySqlValues(record.definition.sourceOverlay),
      record.definition.semanticProfile,
      encodeDefinitionStartCapabilities(record.definition.startCapabilities),
      record.timerStart.startEventId,
      record.timerStart.durationMs,
      record.dueAt,
      record.identity.processInstanceId,
      record.identity.hostScheduleId,
      DefinitionScheduleState.Creating,
    );
  }
}

const selectColumns = `SELECT
  process_id, version, schedule_id, source_kind, source_id, source_sha256,
  source_byte_length, source_declared_encoding, source_decoded_as,
  source_overlay_id, source_overlay_sha256, semantic_profile, start_capabilities_json, timer_start_event_id,
  timer_duration_ms, due_at, process_instance_id, host_schedule_id, state,
  cleanup_complete, cancellation_origin, process_locator, refusal_code
FROM definition_schedules`;

function initializeSchema(database: DatabaseSync): void {
  database.exec(definitionSchedulesTableSql);
  database.exec(definitionSchedulesIndexesSql);
}

function decodeReference(row: Record<string, SQLOutputValue>): DefinitionScheduleReference {
  return {
    processId: requireNonemptyString(row, "process_id"),
    version: requirePositiveSafeInteger(row, "version"),
    scheduleId: requireNonemptyString(row, "schedule_id"),
  };
}

function decodeRecord(row: Record<string, SQLOutputValue>): DefinitionScheduleRecord {
  const sourceKind = requireString(row, "source_kind");
  const decodedAs = requireNullableString(row, "source_decoded_as");
  if (sourceKind !== "bpmnSource" || (decodedAs !== null && decodedAs !== "UTF-8")) {
    throw new UndecodableValueError("SQLite schedule row has invalid source identity");
  }
  const state = decodeState(requireString(row, "state"));
  const cancellationOrigin = decodeCancellationOrigin(
    requireNullableString(row, "cancellation_origin"),
  );
  const processLocator = requireNullableString(row, "process_locator");
  const refusalCode = requireNullableString(row, "refusal_code");
  requireStateFields(state, cancellationOrigin, processLocator, refusalCode);
  const definition = decodeDefinition(row, sourceKind, decodedAs);
  const timerStart = {
    startEventId: requireNonemptyString(row, "timer_start_event_id"),
    durationMs: row.timer_duration_ms === null
      ? null
      : requirePositiveSafeInteger(row, "timer_duration_ms"),
  };
  if (
    definition.startCapabilities.timerStarts.length !== 1 ||
    definition.startCapabilities.timerStarts[0]?.startEventId !==
      timerStart.startEventId ||
    definition.startCapabilities.timerStarts[0]?.durationMs !== timerStart.durationMs
  ) {
    throw new UndecodableValueError("SQLite schedule row has divergent Timer Start capability");
  }
  const dueAt = storedDueAt(requireNonemptyString(row, "due_at"));
  const cleanupComplete = requireBoolean(row, "cleanup_complete");
  if (!isTerminalSchedule(state) && cleanupComplete) {
    throw new UndecodableValueError("SQLite schedule row cleaned a nonterminal Schedule");
  }
  return {
    reference: decodeReference(row),
    definition,
    timerStart,
    dueAt,
    identity: {
      processInstanceId: requireNonemptyString(row, "process_instance_id"),
      hostScheduleId: requireNonemptyString(row, "host_schedule_id"),
    },
    state,
    cleanupComplete,
    cancellationOrigin,
    processLocator,
    refusalCode,
  };
}

function decodeDefinition(
  row: Record<string, SQLOutputValue>,
  sourceKind: "bpmnSource",
  decodedAs: "UTF-8" | null,
): DefinitionMetadata {
  return {
    processId: requireNonemptyString(row, "process_id"),
    version: requirePositiveSafeInteger(row, "version"),
    source: {
      kind: sourceKind,
      id: requireNonemptyString(row, "source_id"),
      sha256: requireString(row, "source_sha256"),
      byteLength: requireNonnegativeSafeInteger(row, "source_byte_length"),
      declaredEncoding: requireNullableString(row, "source_declared_encoding"),
      decodedAs,
    },
    semanticProfile: requireNonemptyString(row, "semantic_profile"),
    sourceOverlay: decodeStoredSourceOverlayIdentity(row.source_overlay_id, row.source_overlay_sha256),
    startCapabilities: decodeDefinitionStartCapabilities(
      requireString(row, "start_capabilities_json"),
    ),
  };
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

function legalNextStates(state: DefinitionScheduleRecord["state"]): readonly DefinitionScheduleRecord["state"][] {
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
  state: DefinitionScheduleRecord["state"],
  origin: DefinitionScheduleCancellationOrigin | null,
  processLocator: string | null,
  refusalCode: string | null,
): void {
  if ((state === DefinitionScheduleState.Cancelling) !== (origin !== null)) {
    throw new UndecodableValueError("SQLite schedule row has invalid cancellation origin");
  }
  if (
    (state === DefinitionScheduleState.Started) !==
      (processLocator !== null)
  ) {
    throw new UndecodableValueError("SQLite schedule row has invalid Process locator");
  }
  if (
    processLocator !== null &&
    (processLocator.length === 0 || !processLocator.isWellFormed())
  ) {
    throw new UndecodableValueError("SQLite schedule row has malformed Process locator");
  }
  if ((state === DefinitionScheduleState.Refused) !== (refusalCode !== null)) {
    throw new UndecodableValueError("SQLite schedule row has invalid refusal code");
  }
  if (refusalCode !== null && (refusalCode.length === 0 || !refusalCode.isWellFormed())) {
    throw new UndecodableValueError("SQLite schedule row has malformed refusal code");
  }
}

function decodeState(value: string): DefinitionScheduleRecord["state"] {
  if (Object.values(DefinitionScheduleState).some((state) => state === value)) {
    return value as DefinitionScheduleRecord["state"];
  }
  throw new UndecodableValueError("SQLite schedule row has invalid state");
}

function decodeCancellationOrigin(
  value: string | null,
): DefinitionScheduleCancellationOrigin | null {
  if (
    value === null ||
    value === DefinitionScheduleState.CreatingHost ||
    value === DefinitionScheduleState.Scheduled
  ) {
    return value;
  }
  throw new UndecodableValueError("SQLite schedule row has invalid cancellation_origin");
}

function requireString(row: Record<string, SQLOutputValue>, field: string): string {
  const value = row[field];
  if (typeof value !== "string") {
    throw new UndecodableValueError(`SQLite schedule row has invalid ${field}`);
  }
  return value;
}

function requireNonemptyString(
  row: Record<string, SQLOutputValue>,
  field: string,
): string {
  const value = requireString(row, field);
  if (value.length === 0 || !value.isWellFormed()) {
    throw new UndecodableValueError(`SQLite schedule row has invalid ${field}`);
  }
  return value;
}

function requireNullableString(
  row: Record<string, SQLOutputValue>,
  field: string,
): string | null {
  const value = row[field];
  if (value !== null && typeof value !== "string") {
    throw new UndecodableValueError(`SQLite schedule row has invalid ${field}`);
  }
  return value;
}

function requirePositiveSafeInteger(
  rowOrValue: Record<string, SQLOutputValue> | number,
  field: string,
): number {
  const value = typeof rowOrValue === "number" ? rowOrValue : rowOrValue[field];
  if (typeof value !== "number" || !Number.isSafeInteger(value) || value <= 0) {
    throw new UndecodableValueError(`SQLite schedule row has invalid ${field}`);
  }
  return value;
}

function requireNonnegativeSafeInteger(
  row: Record<string, SQLOutputValue>,
  field: string,
): number {
  const value = row[field];
  if (typeof value !== "number" || !Number.isSafeInteger(value) || value < 0) {
    throw new UndecodableValueError(`SQLite schedule row has invalid ${field}`);
  }
  return value;
}

function requireBoolean(row: Record<string, SQLOutputValue>, field: string): boolean {
  const value = row[field];
  if (value !== 0 && value !== 1) {
    throw new UndecodableValueError(`SQLite schedule row has invalid ${field}`);
  }
  return value === 1;
}

function isSqliteConstraint(error: unknown): boolean {
  return error instanceof Error &&
    (
      ("code" in error && typeof error.code === "string" &&
        error.code.startsWith("SQLITE_CONSTRAINT")) ||
      error.message.startsWith("UNIQUE constraint failed:")
    );
}

function assertNever(value: never): never {
  throw new TypeError(`Unsupported definition schedule state: ${String(value)}`);
}
