import { DatabaseSync } from "node:sqlite";
import type { SQLOutputValue } from "node:sqlite";

import { UndecodableValueError } from "@bpmn-lean/platform-contracts";
import { readableItems, withExactTexts } from "@bpmn-lean/platform-recovery-runtime";

import {
  ConfirmedProcessInstanceIntegrityError,
  ConfirmedProcessInstanceState,
  ConfirmedProcessInstanceStoredValueError,
} from "./confirmed-process-instance-contracts.js";
import type {
  ConfirmedProcessInstancePublication,
  ConfirmedProcessInstanceRecord,
  ConfirmedProcessInstanceRepository,
  ConfirmedProcessInstanceReservationResult,
  ConfirmedProcessInstanceSubscriber,
  ConfirmedProcessInstanceStart,
  DirectProcessInstanceIntent,
  DirectProcessInstanceReservation,
  InstanceStarter,
} from "./confirmed-process-instance-contracts.js";
import {
  decodeDirectIntent,
  decodeStartCommandBytes,
  decodeStarter,
  decodePublicInstance,
  encodeDirectIntent,
  encodePublicInstance,
  requireAllowedTransition,
  requireDirectEvidence,
  requireOwnInstance,
  requireState,
  sameConfirmedRecord,
  sameIntent,
  samePublication,
  sameStart,
  sameStartCommandBytes,
  snapshotConfirmedPublication,
  snapshotDirectIntent,
  snapshotStartCommandBytes,
  starterMember,
  storedStarter,
  takenOver,
} from "./confirmed-process-instance-values.js";
import {
  confirmedProcessInstancesTableSql,
  requireDefinitionDatabaseSchemaEpoch,
} from "./database-schema-epoch.js";
import { immediately } from "./sqlite-immediate-transaction.js";

const defaultBusyTimeoutMs = 5_000;
/** Exact durable owner for confirmation, direct-start recovery, and subscriber markers. */
export class SqliteConfirmedProcessInstanceRepository
  implements ConfirmedProcessInstanceRepository {
  readonly #database: DatabaseSync;

  constructor(
    databaseFile: string,
    busyTimeoutMs: number = defaultBusyTimeoutMs,
  ) {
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

  /**
   * Which of `processInstanceIds` the platform has a record of: a confirmed start or an accepted Message start. A start whose end is
   * `open` is none yet, since the instance at its address may be that of another start, and a failed one is none at all. A planned
   * start is none in any state: its identity belongs to the date, whose instance the process's own timer or another planned start may
   * have begun. One that did begin it confirms it as every start does.
   */
  async recordedInstances(processInstanceIds: readonly string[]): Promise<Readonly<{ recorded: ReadonlySet<string>; open: ReadonlySet<string> }>> {
    const decided = this.#database.prepare(`
      SELECT max(decided) AS decided FROM (
        SELECT state = 'confirmed' AS decided FROM confirmed_process_instances WHERE process_instance_id = ?1 AND state NOT IN ('integrityFailure', 'addressTaken')
        UNION ALL SELECT state = 'accepted' FROM message_start_publications WHERE process_instance_id = ?1 AND state NOT IN ('integrityFailure', 'addressTaken')
      )
    `);
    const read = processInstanceIds.map((processInstanceId) => [processInstanceId, decided.get(processInstanceId)?.decided] as const);
    return { recorded: new Set(read.filter(([, one]) => one === 1).map(([id]) => id)), open: new Set(read.filter(([, one]) => one === 0).map(([id]) => id)) };
  }

  /**
   * Who started each of `processInstanceIds`, by its ID; one that is not in the answer has no starter that is known. One whose
   * starter cannot be read is none either, and goes to `reportUnreadable`.
   */
  async startersOf(processInstanceIds: readonly string[], reportUnreadable: (error: unknown) => void): Promise<ReadonlyMap<string, string | null>> {
    const starter = this.#database.prepare(`
      SELECT starter_kind, started_by FROM confirmed_process_instances
      WHERE process_instance_id = ? AND state = 'confirmed' AND starter_kind IS NOT NULL
    `);
    const held = processInstanceIds.flatMap((processInstanceId) => {
      const row = starter.get(processInstanceId);
      return row === undefined ? [] : [{ processInstanceId, row }];
    });
    return new Map(readableItems(held, ({ processInstanceId, row }) =>
      [processInstanceId, decodeStarter(row.starter_kind, requireNullableStringField(row, "started_by"))?.person ?? null] as const, reportUnreadable));
  }

  async confirm(
    publication: ConfirmedProcessInstancePublication,
    intent: DirectProcessInstanceIntent | null = null,
    starter?: InstanceStarter,
  ): Promise<ConfirmedProcessInstanceReservationResult> {
    return this.#insert(
      publication,
      encodeDirectIntent(intent),
      null,
      ConfirmedProcessInstanceState.Confirmed,
      starter,
    );
  }

  async reserveDirect(
    reservation: DirectProcessInstanceReservation,
  ): Promise<ConfirmedProcessInstanceReservationResult> {
    return this.#insert(
      reservation,
      encodeDirectIntent(snapshotDirectIntent(reservation.intent)),
      snapshotStartCommandBytes(reservation.startCommandBytes),
      ConfirmedProcessInstanceState.Reserved,
      reservation.starter,
    );
  }

  async get(
    processInstanceId: string,
  ): Promise<ConfirmedProcessInstanceRecord | null> {
    return this.#get(processInstanceId);
  }

  #get(processInstanceId: string): ConfirmedProcessInstanceRecord | null {
    const row = this.#database.prepare(`
      SELECT * FROM confirmed_process_instances WHERE process_instance_id = ?
    `).get(processInstanceId);
    return row === undefined ? null : requireOwnInstance(processInstanceId, decodeRow(row));
  }

  async listForReconciliation(reportUnreadable: (error: unknown) => void): Promise<ReadonlyArray<string>> {
    return readableItems(this.#database.prepare(`
      SELECT CAST(process_instance_id AS BLOB) AS process_instance_id FROM confirmed_process_instances
      WHERE state IN ('reserved', 'starting', 'indeterminate')
        OR (state = 'confirmed' AND (operate_pending = 1 OR work_pending = 1))
      ORDER BY process_instance_id COLLATE BINARY ASC
    `).all(), (row) => requireStringField(withExactTexts(row, "process_instance_id"), "process_instance_id"), reportUnreadable);
  }

  async listConfirmed(reportUnreadable: (error: unknown) => void): Promise<ReadonlyArray<string>> {
    return readableItems(this.#database.prepare(`
      SELECT CAST(process_instance_id AS BLOB) AS process_instance_id FROM confirmed_process_instances
      WHERE state = 'confirmed'
      ORDER BY process_instance_id COLLATE BINARY ASC
    `).all(), (row) => requireStringField(withExactTexts(row, "process_instance_id"), "process_instance_id"), reportUnreadable);
  }

  async compareAndSetState(
    judged: ConfirmedProcessInstanceRecord,
    next: ConfirmedProcessInstanceState,
  ): Promise<ConfirmedProcessInstanceRecord | null> {
    requireAllowedTransition(judged.state, next);
    const { processInstanceId } = judged.instance;
    return immediately(this.#database, () => {
      const current = this.#get(processInstanceId);
      if (current === null || !sameConfirmedRecord(current, judged)) return null;
      const pending = next === ConfirmedProcessInstanceState.Confirmed ? 1 : 0;
      const row = this.#database.prepare(`
        UPDATE confirmed_process_instances
        SET state = ?, operate_pending = ?, work_pending = ?
        WHERE process_instance_id = ?
        RETURNING *
      `).get(next, pending, pending, processInstanceId);
      return row === undefined ? null : requireOwnInstance(processInstanceId, decodeRow(row));
    });
  }

  async takeOver(
    judged: ConfirmedProcessInstanceRecord,
    held: ConfirmedProcessInstanceStart,
  ): Promise<ConfirmedProcessInstanceRecord | null> {
    const taking = takenOver(judged, held);
    const { processInstanceId } = judged.instance;
    return immediately(this.#database, () => {
      const current = this.#get(processInstanceId);
      if (current === null || !sameConfirmedRecord(current, judged)) return null;
      this.#database.prepare(`
        UPDATE confirmed_process_instances
        SET public_instance_json = ?, work_locator = ?, direct_intent_json = ?, direct_start_command = ?,
          state = 'confirmed', operate_pending = 1, work_pending = 1, starter_kind = ?, started_by = ?
        WHERE process_instance_id = ?
      `).run(encodePublicInstance(taking.instance), taking.locator, encodeDirectIntent(taking.intent), taking.startCommandBytes, ...storedStarter(taking.starter), processInstanceId);
      return this.#get(processInstanceId);
    });
  }

  async acknowledge(
    delivered: ConfirmedProcessInstanceRecord,
    subscriber: ConfirmedProcessInstanceSubscriber,
  ): Promise<ConfirmedProcessInstanceRecord | null> {
    const column = subscriber === "operate" ? "operate_pending" : "work_pending";
    const { processInstanceId } = delivered.instance;
    return immediately(this.#database, () => {
      const current = this.#get(processInstanceId);
      if (current?.state !== ConfirmedProcessInstanceState.Confirmed || !sameStart(current, delivered)) return null;
      this.#database.prepare(`UPDATE confirmed_process_instances SET ${column} = 0 WHERE process_instance_id = ?`)
        .run(processInstanceId);
      return this.#get(processInstanceId);
    });
  }

  close(): void {
    if (this.#database.isOpen) {
      this.#database.close();
    }
  }

  #insert(
    publication: ConfirmedProcessInstancePublication,
    intentJson: string | null,
    startCommandBytes: Uint8Array | null,
    state: ConfirmedProcessInstanceState,
    starter: InstanceStarter | undefined,
  ): ConfirmedProcessInstanceReservationResult {
    const exact = snapshotConfirmedPublication(publication);
    requireDirectEvidence(decodeDirectIntent(intentJson), startCommandBytes, state);
    this.#database.exec("BEGIN IMMEDIATE");
    try {
      const existingRow = this.#database.prepare(`
        SELECT * FROM confirmed_process_instances WHERE process_instance_id = ?
      `).get(exact.instance.processInstanceId);
      if (existingRow !== undefined) {
        const existing = decodeRow(existingRow);
        if (
          !samePublication(existing, exact) ||
          !sameIntent(existing.intent, decodeDirectIntent(intentJson)) ||
          !sameStartCommandBytes(existing.startCommandBytes, startCommandBytes)
        ) {
          throw new ConfirmedProcessInstanceIntegrityError(
            exact.instance.processInstanceId,
          );
        }
        this.#database.exec("COMMIT");
        return { inserted: false, record: existing };
      }
      this.#database.prepare(`
        INSERT INTO confirmed_process_instances (
          process_instance_id,
          public_instance_json,
          work_locator,
          direct_intent_json,
          direct_start_command,
          state,
          operate_pending,
          work_pending,
          starter_kind,
          started_by
        ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
      `).run(
        exact.instance.processInstanceId,
        encodePublicInstance(exact.instance),
        exact.locator,
        intentJson,
        startCommandBytes,
        state,
        state === ConfirmedProcessInstanceState.Confirmed ? 1 : 0,
        state === ConfirmedProcessInstanceState.Confirmed ? 1 : 0,
        ...storedStarter(starter),
      );
      const record = this.#get(exact.instance.processInstanceId);
      if (record === null) {
        throw new ConfirmedProcessInstanceIntegrityError(
          exact.instance.processInstanceId,
        );
      }
      this.#database.exec("COMMIT");
      return { inserted: true, record };
    } catch (error: unknown) {
      if (this.#database.isTransaction) {
        this.#database.exec("ROLLBACK");
      }
      throw error;
    }
  }
}

function initializeSchema(database: DatabaseSync): void {
  const table = database.prepare(`
    SELECT sql FROM sqlite_schema
    WHERE type = 'table' AND name = 'confirmed_process_instances'
  `).get();
  if (table === undefined) {
    database.exec(confirmedProcessInstancesTableSql);
    return;
  }
  if (
    typeof table.sql !== "string" ||
    normalizeSql(table.sql) !== normalizeSql(confirmedProcessInstancesTableSql)
  ) {
    throw new ConfirmedProcessInstanceStoredValueError(
      new TypeError("confirmed Process-instance schema is not exact"),
    );
  }
}

function decodeRow(
  row: Record<string, SQLOutputValue>,
): ConfirmedProcessInstanceRecord {
  try {
    const processInstanceId = requireStringField(row, "process_instance_id");
    const instance = decodePublicInstance(
      requireStringField(row, "public_instance_json"),
    );
    if (instance.processInstanceId !== processInstanceId) {
      throw new UndecodableValueError("stored public identity disagrees with its primary key");
    }
    const intent = decodeDirectIntent(
      requireNullableStringField(row, "direct_intent_json"),
    );
    const startCommandBytes = decodeStartCommandBytes(
      requireNullableBlobField(row, "direct_start_command"),
    );
    const state = requireState(requireStringField(row, "state"));
    requireDirectEvidence(intent, startCommandBytes, state);
    return {
      instance,
      locator: requireStringField(row, "work_locator"),
      intent,
      startCommandBytes,
      state,
      operatePending: requireBooleanIntegerField(row, "operate_pending"),
      workPending: requireBooleanIntegerField(row, "work_pending"),
      ...starterMember(decodeStarter(row.starter_kind, requireNullableStringField(row, "started_by"))),
    };
  } catch (error: unknown) {
    throw new ConfirmedProcessInstanceStoredValueError(error);
  }
}

function requireNullableBlobField(
  row: Record<string, SQLOutputValue>,
  label: string,
): Uint8Array | null {
  const value = row[label];
  if (value === null) return null;
  if (value instanceof Uint8Array) return Uint8Array.from(value);
  throw new UndecodableValueError(`${label} must be a blob or null`);
}

function requireBooleanIntegerField(
  row: Record<string, SQLOutputValue>,
  label: string,
): boolean {
  const value = row[label];
  if (value === 0) return false;
  if (value === 1) return true;
  throw new UndecodableValueError(`${label} must be zero or one`);
}

function requireStringField(
  row: Record<string, SQLOutputValue>,
  label: string,
): string {
  const value = row[label];
  if (typeof value !== "string" || value.length === 0 || !value.isWellFormed()) {
    throw new UndecodableValueError(`${label} must be nonempty well-formed Unicode`);
  }
  return value;
}

function requireNullableStringField(
  row: Record<string, SQLOutputValue>,
  label: string,
): string | null {
  const value = row[label];
  if (value === null || typeof value === "string") return value;
  throw new UndecodableValueError(`${label} must be text or null`);
}

function requirePositiveSafeInteger(value: unknown, label: string): void {
  if (typeof value !== "number" || !Number.isSafeInteger(value) || value <= 0) {
    throw new TypeError(`${label} must be a positive safe integer`);
  }
}

function normalizeSql(sql: string): string {
  return sql.replace(/\s+/gu, " ").trim();
}
