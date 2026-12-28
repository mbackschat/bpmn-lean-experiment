import type { PostgresqlRow, PostgresqlRuntime, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { decodeTimerStartWish } from "@bpmn-lean/platform-contracts";
import type { TimerStartWish } from "@bpmn-lean/platform-contracts";

import type { NewDefinitionMetadata } from "./contracts.js";
import { timerReadIntervals } from "./definition-timer-start-contracts.js";
import type {
  DefinitionTimerStartRepository, NewTimerStart, ProcessTimerStarts, StoredTimerStart, TimerStartChange, TimerStartChangeOutcome,
} from "./definition-timer-start-contracts.js";
import { changedTimers, heldTimerStart, newTimerStart } from "./definition-timer-start-rules.js";
import { decodeTimerStart, timerStartSqlColumnNames, timerStartSqlColumns, timerStartSqlValues } from "./definition-timer-start-values.js";
import { encodePostgresqlText, requireNonemptyByteText } from "./postgresql-definition-values.js";
import { storedVersionNumber } from "./definition-values.js";

const sqlTruth = (value: boolean): boolean => value;

/** The newest version of each process that the engine registered. */
const runningVersionsSql =
  "SELECT process_id, MAX(version) AS version FROM bpmn_platform.definition_engine_registrations WHERE state = 'registered' GROUP BY process_id";

/** The timer of a version that the open transaction of `session` stores. The allocation of its number locked the process, so what is wanted of the version before cannot change meanwhile. */
export async function insertPostgresqlTimerStart(
  session: PostgresqlSession, metadata: NewDefinitionMetadata, version: number, timerStart: NewTimerStart | undefined,
): Promise<void> {
  const start = metadata.startCapabilities.timerStarts[0];
  if (start === undefined) return;
  const processId = encodePostgresqlText(metadata.processId);
  const { rows: [before] } = await session.query({
    text: `
      SELECT timer.wanted FROM bpmn_platform.definition_timer_starts AS timer
      LEFT JOIN bpmn_platform.definition_engine_registrations AS registration USING (process_id, version)
      WHERE timer.process_id = $1 AND timer.version < $2 AND registration.state IS DISTINCT FROM 'refused'
      ORDER BY timer.version DESC LIMIT 1
    `,
    values: [processId, version],
  });
  const wantedBefore: TimerStartWish | null = before === undefined ? null : decodeTimerStartWish(before.wanted, "wanted");
  const timer = newTimerStart({ processId: metadata.processId, version }, start.startEventId, timerStart ?? heldTimerStart(), wantedBefore);
  const values = timerStartSqlValues(timer, sqlTruth);
  await session.query({
    text: `INSERT INTO bpmn_platform.definition_timer_starts (process_id, version, ${timerStartSqlColumns}) VALUES ($1, $2${
      values.reduce<string>((sql, _value, index) => `${sql}, $${index + 3}`, "")})`,
    values: [processId, version, ...values],
  });
}

export class PostgresqlDefinitionTimerStartRepository implements DefinitionTimerStartRepository {
  constructor(private readonly runtime: PostgresqlRuntime) {}

  async ofProcess(processId: string): Promise<ProcessTimerStarts> {
    return await readProcess(this.runtime, processId);
  }

  async change(change: TimerStartChange): Promise<TimerStartChangeOutcome> {
    return await this.runtime.transaction(async (session) => {
      // The row that the allocation of a version changes (`allocateNext`).
      await session.query({
        text: "SELECT 1 FROM bpmn_platform.definition_version_heads WHERE process_id = $1 FOR UPDATE",
        values: [encodePostgresqlText(change.reference.processId)],
      });
      const { outcome, writes } = changedTimers(await readProcess(session, change.reference.processId, "FOR UPDATE OF timer"), change);
      for (const { read, next } of writes) await replaceTimer(session, read, next);
      return outcome;
    });
  }

  async replace(read: StoredTimerStart, next: StoredTimerStart): Promise<boolean> {
    return await replaceTimer(this.runtime, read, next);
  }

  async list(limit: number): Promise<readonly StoredTimerStart[]> {
    const { rows } = await this.runtime.query({
      text: `
        SELECT timer.* FROM bpmn_platform.definition_timer_starts AS timer
        LEFT JOIN bpmn_platform.definition_engine_registrations AS registration USING (process_id, version)
        LEFT JOIN (${runningVersionsSql}) AS running USING (process_id)
        WHERE registration.state IS DISTINCT FROM 'refused' AND timer.version >= COALESCE(running.version, 0)
        ORDER BY timer.needs_attention DESC, timer.process_id, timer.version LIMIT $1
      `,
      values: [limit],
    });
    return rows.map(decodeRow);
  }

  async listDue(nowEpochMs: number, limit: number, afterProcessId: string | null): Promise<readonly string[]> {
    const { rows } = await this.runtime.query({
      text: `${dueTimerProcessesSql("$1::bigint")} AND ($2::bytea IS NULL OR timer.process_id > $2) ORDER BY timer.process_id LIMIT $3`,
      values: [nowEpochMs, afterProcessId === null ? null : encodePostgresqlText(afterProcessId), limit],
    });
    return rows.map((row) => requireNonemptyByteText(row, "process_id"));
  }
}

/** The processes with a timer to order or to read at `nowSql`, an SQL expression for the epoch milliseconds. */
export function dueTimerProcessesSql(nowSql: string): string {
  const { afterDateMs, withoutDateMs, otherwiseMs } = timerReadIntervals;
  return `
    SELECT DISTINCT timer.process_id FROM bpmn_platform.definition_timer_starts AS timer
    JOIN bpmn_platform.definition_engine_registrations AS registration USING (process_id, version)
    JOIN (${runningVersionsSql}) AS running USING (process_id)
    WHERE registration.state = 'registered' AND (timer.engine_state IS NULL OR timer.engine_state IN ('active', 'held'))
      AND (timer.version < running.version OR NOT timer.confirmed OR timer.read_at_epoch_ms IS NULL OR timer.read_at_epoch_ms <= ${nowSql} - CASE
        WHEN timer.engine_state = 'active' AND timer.next_due_epoch_ms IS NULL THEN ${withoutDateMs}
        WHEN timer.engine_state = 'active' AND timer.next_due_epoch_ms <= ${nowSql} THEN ${afterDateMs}
        ELSE ${otherwiseMs} END)
  `;
}

async function readProcess(session: PostgresqlSession, processId: string, lock = ""): Promise<ProcessTimerStarts> {
  const values = [encodePostgresqlText(processId)];
  const { rows: [versions] } = await session.query({
    text: `
      SELECT MAX(definition.version) FILTER (WHERE registration.state = 'registered') AS running, MAX(definition.version) AS newest
      FROM bpmn_platform.definition_versions AS definition LEFT JOIN bpmn_platform.definition_engine_registrations AS registration USING (process_id, version)
      WHERE definition.process_id = $1 AND registration.state IS DISTINCT FROM 'refused'
    `,
    values,
  });
  const { rows } = await session.query({
    text: `
      SELECT timer.* FROM bpmn_platform.definition_timer_starts AS timer
      LEFT JOIN bpmn_platform.definition_engine_registrations AS registration USING (process_id, version)
      WHERE timer.process_id = $1 AND registration.state IS DISTINCT FROM 'refused' ORDER BY timer.version ${lock}
    `,
    values,
  });
  return { running: versionOrNull(versions?.running), newest: versionOrNull(versions?.newest), timers: rows.map(decodeRow) };
}

async function replaceTimer(session: PostgresqlSession, { reference, writes }: StoredTimerStart, next: StoredTimerStart): Promise<boolean> {
  const values = timerStartSqlValues({ ...next, writes: writes + 1 }, sqlTruth);
  const assignments = timerStartSqlColumnNames.reduce((sql, name, index) => `${sql}${sql === "" ? "" : ", "}${name} = $${index + 4}`, "");
  const { rowCount } = await session.query({
    text: `UPDATE bpmn_platform.definition_timer_starts SET ${assignments} WHERE process_id = $1 AND version = $2 AND writes = $3`,
    values: [encodePostgresqlText(reference.processId), reference.version, writes, ...values],
  });
  return rowCount === 1;
}

function decodeRow(row: PostgresqlRow): StoredTimerStart {
  return decodeTimerStart(row, requireNonemptyByteText(row, "process_id"));
}

function versionOrNull(value: unknown): number | null {
  return value === null || value === undefined ? null : storedVersionNumber(value);
}
