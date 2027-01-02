import { DatabaseSync } from "node:sqlite";
import type { SQLOutputValue } from "node:sqlite";
import { DamagedEntryKind, UndecodableValueError, decodeTimerStartWish } from "@bpmn-lean/platform-contracts";
import { exactRows } from "@bpmn-lean/platform-recovery-runtime";
import { storedTexts } from "./definition-values.js";

import { failTheList, passOverBefore, readableEntries, type PassOver } from "./damaged-entries.js";
import type { NewDefinitionMetadata } from "./contracts.js";
import { confirmedProcessInstancesTableSql, requireDefinitionDatabaseSchemaEpoch } from "./database-schema-epoch.js";
import { timerReadIntervals } from "./definition-timer-start-contracts.js";
import type {
  DefinitionTimerStartRepository, DueTimerProcesses, NewTimerStart, ProcessTimerStarts, StartByHand, StoredTimerStart, TimerStartChange, TimerStartChangeOutcome,
} from "./definition-timer-start-contracts.js";
import { changedTimers, heldTimerStart, newTimerStart } from "./definition-timer-start-rules.js";
import type { TimerWishBefore } from "./definition-timer-start-rules.js";
import { decodeTimerStart, timerStartSqlColumnNames, timerStartSqlColumns, timerStartSqlValues } from "./definition-timer-start-values.js";
import { definitionTimerStartNotesTablesSql, definitionTimerStartsTableSql, latestTimersSql, runningVersionsSql, timerStartNotesSql } from "./definition-timer-start-sqlite-table.js";
import { immediately } from "./sqlite-immediate-transaction.js";

const defaultBusyTimeoutMs = 5_000;

const sqlTruth = (value: boolean): number => value ? 1 : 0;

/** The timer of a version that the open transaction of `database` stores. What is wanted of the version before cannot change meanwhile. */
export function insertSqliteTimerStart(database: DatabaseSync, metadata: NewDefinitionMetadata, version: number, timerStart: NewTimerStart | undefined): void {
  const start = metadata.startCapabilities.timerStarts[0];
  if (start === undefined) return;
  const timer = newTimerStart({ processId: metadata.processId, version }, start.startEventId, timerStart ?? heldTimerStart(), timerBefore(database, metadata.processId, version));
  const values = timerStartSqlValues(timer, sqlTruth);
  database.prepare(`INSERT INTO definition_timer_starts (process_id, version, ${timerStartSqlColumns}) VALUES (?, ?${", ?".repeat(values.length)})`)
    .run(metadata.processId, version, ...values);
}

function timerBefore(database: DatabaseSync, processId: string, version: number): TimerWishBefore | null {
  const row = database.prepare(`
    SELECT timer.version, timer.wanted FROM definition_timer_starts AS timer
    LEFT JOIN definition_engine_registrations AS registration USING (process_id, version)
    WHERE timer.process_id = ? AND timer.version < ? AND registration.state IS NOT 'refused'
    ORDER BY timer.version DESC LIMIT 1
  `).get(processId, version);
  return row === undefined ? null : { version: Number(row.version), wanted: decodeTimerStartWish(row.wanted, "wanted") };
}

export class SqliteDefinitionTimerStartRepository implements DefinitionTimerStartRepository, DueTimerProcesses {
  readonly #database: DatabaseSync;

  constructor(databaseFile: string, busyTimeoutMs: number = defaultBusyTimeoutMs) {
    this.#database = new DatabaseSync(databaseFile);
    try {
      this.#database.exec(`PRAGMA busy_timeout = ${busyTimeoutMs}`);
      requireDefinitionDatabaseSchemaEpoch(this.#database);
      this.#database.exec(definitionTimerStartsTableSql);
      this.#database.exec(definitionTimerStartNotesTablesSql);
      this.#database.exec(confirmedProcessInstancesTableSql.replace("CREATE TABLE", "CREATE TABLE IF NOT EXISTS"));
    } catch (error: unknown) {
      this.#database.close();
      throw error;
    }
  }

  async ofProcess(processId: string, passOver?: PassOver): Promise<ProcessTimerStarts> {
    return this.#ofProcess(processId, passOver);
  }

  async change(change: TimerStartChange): Promise<TimerStartChangeOutcome> {
    return immediately(this.#database, () => {
      const { outcome, writes } = changedTimers(this.#ofProcess(change.reference.processId, passOverBefore(change.reference.version)), change);
      for (const { read, next } of writes) this.#replace(read, next);
      return outcome;
    });
  }

  async replace(read: StoredTimerStart, next: StoredTimerStart): Promise<boolean> {
    return immediately(this.#database, () => this.#replace(read, next));
  }

  async recordStartByHand({ reference, processInstanceId, actorId, atEpochMs }: StartByHand): Promise<void> {
    this.#database.prepare(`
      INSERT INTO definition_starts_by_hand (process_instance_id, process_id, version, actor_id, at_epoch_ms) VALUES (?, ?, ?, ?, ?)
      ON CONFLICT (process_instance_id) DO NOTHING
    `).run(processInstanceId, reference.processId, reference.version, actorId, atEpochMs);
  }

  async list(limit: number, passOver: PassOver = failTheList): Promise<readonly StoredTimerStart[]> {
    return readableEntries(DamagedEntryKind.TimerStart, exactRows(this.#database.prepare(`
      SELECT timer.*, CAST(timer.process_id AS BLOB) AS exact_process_id, ${timerStartNotesSql} FROM definition_timer_starts AS timer
      LEFT JOIN definition_engine_registrations AS registration USING (process_id, version)
      LEFT JOIN (${runningVersionsSql}) AS running USING (process_id)
      WHERE registration.state IS NOT 'refused' AND (timer.version >= COALESCE(running.version, 0) OR timer.engine_lacks = 'laterVersion')
      ORDER BY timer.confirmed AND timer.engine_lacks IS NULL, timer.needs_attention DESC, timer.process_id, timer.version LIMIT ?
    `), limit), (row) => decodeTimerStart(row, exactProcessId(row)), passOver);
  }

  async listDue(nowEpochMs: number, limit: number): Promise<readonly string[]> {
    const { afterDateMs, withoutDateMs, otherwiseMs } = timerReadIntervals;
    return this.#database.prepare(`
      SELECT CAST(timer.process_id AS BLOB) AS exact_process_id FROM definition_timer_starts AS timer
      JOIN definition_engine_registrations AS registration USING (process_id, version)
      JOIN (${runningVersionsSql}) AS running USING (process_id)
      JOIN (${latestTimersSql}) AS latest USING (process_id)
      WHERE registration.state = 'registered' AND (
        timer.version < running.version AND (timer.engine_state IS NULL OR timer.engine_state IN ('active', 'held'))
        OR timer.version = latest.version AND (NOT timer.confirmed OR timer.read_at_epoch_ms IS NULL OR timer.read_at_epoch_ms <= $now - CASE
          WHEN timer.engine_state = 'active' AND timer.next_due_epoch_ms IS NULL THEN $withoutDate
          WHEN timer.engine_state = 'active' AND timer.next_due_epoch_ms <= $now THEN $afterDate
          ELSE $otherwise END)
      )
      GROUP BY timer.process_id ORDER BY MIN(timer.confirmed), MIN(COALESCE(timer.read_at_epoch_ms, 0)), timer.process_id LIMIT $limit
    `).all({ $now: nowEpochMs, $withoutDate: withoutDateMs, $afterDate: afterDateMs, $otherwise: otherwiseMs, $limit: limit })
      .map(exactProcessId);
  }

  close(): void {
    if (this.#database.isOpen) this.#database.close();
  }

  #ofProcess(processId: string, passOver: PassOver = failTheList): ProcessTimerStarts {
    const versions = this.#database.prepare(`
      SELECT MAX(CASE WHEN registration.state = 'registered' THEN definition.version END) AS running, MAX(definition.version) AS newest
      FROM definition_versions AS definition LEFT JOIN definition_engine_registrations AS registration USING (process_id, version)
      WHERE definition.process_id = ? AND registration.state IS NOT 'refused'
    `).get(processId);
    const timers = readableEntries(DamagedEntryKind.TimerStart, exactRows(this.#database.prepare(`
      SELECT timer.*, ${timerStartNotesSql} FROM definition_timer_starts AS timer LEFT JOIN definition_engine_registrations AS registration USING (process_id, version)
      WHERE timer.process_id = ? AND registration.state IS NOT 'refused' ORDER BY timer.version
    `), processId), (row) => decodeTimerStart(row, processId), passOver);
    const replaced = this.#database.prepare(`
      SELECT version FROM definition_engine_registrations WHERE process_id = ? AND state = 'registered' ORDER BY version DESC LIMIT 1 OFFSET 1
    `).get(processId);
    return { running: versionOrNull(versions?.running), replaced: versionOrNull(replaced?.version), newest: versionOrNull(versions?.newest), timers };
  }

  #replace({ reference, writes, marks }: StoredTimerStart, next: StoredTimerStart): boolean {
    const assignments = timerStartSqlColumnNames.reduce((sql, name) => sql === "" ? `${name} = ?` : `${sql}, ${name} = ?`, "");
    const { changes } = this.#database.prepare(`UPDATE definition_timer_starts SET ${assignments} WHERE process_id = ? AND version = ? AND writes = ?`)
      .run(...timerStartSqlValues({ ...next, writes: writes + 1 }, sqlTruth), reference.processId, reference.version, writes);
    if (Number(changes) !== 1) return false;
    if (next.marks !== marks) this.#replaceMarks(next);
    return true;
  }

  #replaceMarks({ reference, marks }: StoredTimerStart): void {
    this.#database.prepare("DELETE FROM definition_timer_start_marks WHERE process_id = ? AND version = ?").run(reference.processId, reference.version);
    for (const { reason, refusal, count, actorId, atEpochMs } of marks) {
      this.#database.prepare(`
        INSERT INTO definition_timer_start_marks (process_id, version, reason, refusal, count, actor_id, at_epoch_ms) VALUES (?, ?, ?, ?, ?, ?, ?)
      `).run(reference.processId, reference.version, reason, refusal ?? "", count, actorId, atEpochMs);
    }
  }
}

function exactProcessId(row: Record<string, SQLOutputValue>): string {
  const { exact_process_id: processId } = storedTexts(row, "exact_process_id");
  if (typeof processId !== "string" || processId === "") throw new UndecodableValueError("a stored timer has invalid process_id");
  return processId;
}

function versionOrNull(value: unknown): number | null {
  return typeof value === "number" ? value : null;
}
