import { DatabaseSync } from "node:sqlite";
import { decodeTimerStartWish } from "@bpmn-lean/platform-contracts";
import type { TimerStartWish } from "@bpmn-lean/platform-contracts";

import type { NewDefinitionMetadata } from "./contracts.js";
import { requireDefinitionDatabaseSchemaEpoch } from "./database-schema-epoch.js";
import { timerReadIntervals } from "./definition-timer-start-contracts.js";
import type {
  DefinitionTimerStartRepository, NewTimerStart, ProcessTimerStarts, StoredTimerStart, TimerStartChange, TimerStartChangeOutcome,
} from "./definition-timer-start-contracts.js";
import { changedTimers, heldTimerStart, newTimerStart } from "./definition-timer-start-rules.js";
import { decodeTimerStart, timerStartSqlColumnNames, timerStartSqlColumns, timerStartSqlValues } from "./definition-timer-start-values.js";
import { definitionTimerStartsTableSql, runningVersionsSql } from "./definition-timer-start-sqlite-table.js";
import { immediately } from "./sqlite-immediate-transaction.js";

const defaultBusyTimeoutMs = 5_000;

const sqlTruth = (value: boolean): number => value ? 1 : 0;

/** The timer of a version that the open transaction of `database` stores. What is wanted of the version before cannot change meanwhile. */
export function insertSqliteTimerStart(database: DatabaseSync, metadata: NewDefinitionMetadata, version: number, timerStart: NewTimerStart | undefined): void {
  const start = metadata.startCapabilities.timerStarts[0];
  if (start === undefined) return;
  const timer = newTimerStart({ processId: metadata.processId, version }, start.startEventId, timerStart ?? heldTimerStart(), wantedBefore(database, metadata.processId, version));
  const values = timerStartSqlValues(timer, sqlTruth);
  database.prepare(`INSERT INTO definition_timer_starts (process_id, version, ${timerStartSqlColumns}) VALUES (?, ?${", ?".repeat(values.length)})`)
    .run(metadata.processId, version, ...values);
}

function wantedBefore(database: DatabaseSync, processId: string, version: number): TimerStartWish | null {
  const row = database.prepare(`
    SELECT timer.wanted FROM definition_timer_starts AS timer
    LEFT JOIN definition_engine_registrations AS registration USING (process_id, version)
    WHERE timer.process_id = ? AND timer.version < ? AND registration.state IS NOT 'refused'
    ORDER BY timer.version DESC LIMIT 1
  `).get(processId, version);
  return row === undefined ? null : decodeTimerStartWish(row.wanted, "wanted");
}

export class SqliteDefinitionTimerStartRepository implements DefinitionTimerStartRepository {
  readonly #database: DatabaseSync;

  constructor(databaseFile: string, busyTimeoutMs: number = defaultBusyTimeoutMs) {
    this.#database = new DatabaseSync(databaseFile);
    try {
      this.#database.exec(`PRAGMA busy_timeout = ${busyTimeoutMs}`);
      requireDefinitionDatabaseSchemaEpoch(this.#database);
      this.#database.exec(definitionTimerStartsTableSql);
    } catch (error: unknown) {
      this.#database.close();
      throw error;
    }
  }

  async ofProcess(processId: string): Promise<ProcessTimerStarts> {
    return this.#ofProcess(processId);
  }

  async change(change: TimerStartChange): Promise<TimerStartChangeOutcome> {
    return immediately(this.#database, () => {
      const { outcome, writes } = changedTimers(this.#ofProcess(change.reference.processId), change);
      for (const { read, next } of writes) this.#replace(read, next);
      return outcome;
    });
  }

  async replace(read: StoredTimerStart, next: StoredTimerStart): Promise<boolean> {
    return this.#replace(read, next);
  }

  async list(limit: number): Promise<readonly StoredTimerStart[]> {
    return this.#database.prepare(`
      SELECT timer.* FROM definition_timer_starts AS timer
      LEFT JOIN definition_engine_registrations AS registration USING (process_id, version)
      LEFT JOIN (${runningVersionsSql}) AS running USING (process_id)
      WHERE registration.state IS NOT 'refused' AND timer.version >= COALESCE(running.version, 0)
      ORDER BY timer.needs_attention DESC, timer.process_id, timer.version LIMIT ?
    `).all(limit).map((row) => decodeTimerStart(row, String(row.process_id)));
  }

  async listDue(nowEpochMs: number, limit: number, afterProcessId: string | null): Promise<readonly string[]> {
    const { afterDateMs, withoutDateMs, otherwiseMs } = timerReadIntervals;
    return this.#database.prepare(`
      SELECT DISTINCT timer.process_id FROM definition_timer_starts AS timer
      JOIN definition_engine_registrations AS registration USING (process_id, version)
      JOIN (${runningVersionsSql}) AS running USING (process_id)
      WHERE registration.state = 'registered' AND (timer.engine_state IS NULL OR timer.engine_state IN ('active', 'held'))
        AND (timer.version < running.version OR NOT timer.confirmed OR timer.read_at_epoch_ms IS NULL OR timer.read_at_epoch_ms <= $now - CASE
          WHEN timer.engine_state = 'active' AND timer.next_due_epoch_ms IS NULL THEN $withoutDate
          WHEN timer.engine_state = 'active' AND timer.next_due_epoch_ms <= $now THEN $afterDate
          ELSE $otherwise END)
        AND ($after IS NULL OR timer.process_id > $after)
      ORDER BY timer.process_id LIMIT $limit
    `).all({ $now: nowEpochMs, $withoutDate: withoutDateMs, $afterDate: afterDateMs, $otherwise: otherwiseMs, $after: afterProcessId, $limit: limit })
      .map((row) => String(row.process_id));
  }

  close(): void {
    if (this.#database.isOpen) this.#database.close();
  }

  #ofProcess(processId: string): ProcessTimerStarts {
    const versions = this.#database.prepare(`
      SELECT MAX(CASE WHEN registration.state = 'registered' THEN definition.version END) AS running, MAX(definition.version) AS newest
      FROM definition_versions AS definition LEFT JOIN definition_engine_registrations AS registration USING (process_id, version)
      WHERE definition.process_id = ? AND registration.state IS NOT 'refused'
    `).get(processId);
    const timers = this.#database.prepare(`
      SELECT timer.* FROM definition_timer_starts AS timer LEFT JOIN definition_engine_registrations AS registration USING (process_id, version)
      WHERE timer.process_id = ? AND registration.state IS NOT 'refused' ORDER BY timer.version
    `).all(processId).map((row) => decodeTimerStart(row, processId));
    return { running: versionOrNull(versions?.running), newest: versionOrNull(versions?.newest), timers };
  }

  #replace({ reference, writes }: StoredTimerStart, next: StoredTimerStart): boolean {
    const assignments = timerStartSqlColumnNames.reduce((sql, name) => sql === "" ? `${name} = ?` : `${sql}, ${name} = ?`, "");
    const { changes } = this.#database.prepare(`UPDATE definition_timer_starts SET ${assignments} WHERE process_id = ? AND version = ? AND writes = ?`)
      .run(...timerStartSqlValues({ ...next, writes: writes + 1 }, sqlTruth), reference.processId, reference.version, writes);
    return Number(changes) === 1;
  }
}

function versionOrNull(value: unknown): number | null {
  return typeof value === "number" ? value : null;
}
