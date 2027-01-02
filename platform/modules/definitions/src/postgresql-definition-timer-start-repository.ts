import type { PostgresqlRow, PostgresqlRuntime, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { DamagedEntryKind, decodeTimerStartWish } from "@bpmn-lean/platform-contracts";

import { failTheList, passOverBefore, readableEntries, type PassOver } from "./damaged-entries.js";
import type { NewDefinitionMetadata } from "./contracts.js";
import { timerReadIntervals } from "./definition-timer-start-contracts.js";
import type {
  DefinitionTimerStartRepository, NewTimerStart, ProcessTimerStarts, StartByHand, StoredTimerStart, TimerStartChange, TimerStartChangeOutcome,
} from "./definition-timer-start-contracts.js";
import { changedTimers, heldTimerStart, newTimerStart } from "./definition-timer-start-rules.js";
import { decodeTimerStart, timerStartSqlColumnNames, timerStartSqlColumns, timerStartSqlValues } from "./definition-timer-start-values.js";
import { encodePostgresqlText, requireNonemptyByteText, requirePositiveSafeInteger } from "./postgresql-definition-values.js";
import { storedVersionNumber } from "./definition-values.js";

const sqlTruth = (value: boolean): boolean => value;

/** The newest version of each process that the engine registered. */
const runningVersionsSql =
  "SELECT process_id, MAX(version) AS version FROM bpmn_platform.definition_engine_registrations WHERE state = 'registered' GROUP BY process_id";

/** The newest registered version of each process that has a Timer start, which is the running one or was replaced by one without. */
const latestTimersSql = `
  SELECT process_id, MAX(version) AS version FROM bpmn_platform.definition_timer_starts
  JOIN bpmn_platform.definition_engine_registrations USING (process_id, version) WHERE state = 'registered' GROUP BY process_id
`;

/** Both notes of a selected row named timer (`definition-timer-start-sqlite-table.ts`). An instance's identifier is stored as its UTF-8 bytes. */
const timerStartNotesSql = `
  (SELECT json_agg(json_build_object('reason', mark.reason, 'refusal', nullif(mark.refusal, ''), 'count', mark.count, 'actorId', mark.actor_id, 'atEpochMs', mark.at_epoch_ms))::text
    FROM bpmn_platform.definition_timer_start_marks AS mark WHERE mark.process_id = timer.process_id AND mark.version = timer.version) AS marks_json,
  (SELECT json_build_object('state', instance.state, 'processInstanceId', convert_from(hand.process_instance_id, 'UTF8'), 'actorId', hand.actor_id, 'atEpochMs', hand.at_epoch_ms)::text
    FROM bpmn_platform.definition_starts_by_hand AS hand
    JOIN bpmn_platform.confirmed_process_instances AS instance ON instance.process_instance_id = hand.process_instance_id
    WHERE hand.process_id = timer.process_id AND hand.version = timer.version
      AND instance.state IN ('reserved', 'starting', 'indeterminate', 'confirmed')
    ORDER BY hand.at_epoch_ms DESC, hand.process_instance_id LIMIT 1) AS start_by_hand_json
`;

/** The timer of a version that the open transaction of `session` stores. The allocation of its number locked the process, so what is wanted of the version before cannot change meanwhile. */
export async function insertPostgresqlTimerStart(
  session: PostgresqlSession, metadata: NewDefinitionMetadata, version: number, timerStart: NewTimerStart | undefined,
): Promise<void> {
  const start = metadata.startCapabilities.timerStarts[0];
  if (start === undefined) return;
  const processId = encodePostgresqlText(metadata.processId);
  const { rows: [before] } = await session.query({
    text: `
      SELECT timer.version, timer.wanted FROM bpmn_platform.definition_timer_starts AS timer
      LEFT JOIN bpmn_platform.definition_engine_registrations AS registration USING (process_id, version)
      WHERE timer.process_id = $1 AND timer.version < $2 AND registration.state IS DISTINCT FROM 'refused'
      ORDER BY timer.version DESC LIMIT 1
    `,
    values: [processId, version],
  });
  const timerBefore = before === undefined ? null : { version: requirePositiveSafeInteger(before, "version"), wanted: decodeTimerStartWish(before.wanted, "wanted") };
  const timer = newTimerStart({ processId: metadata.processId, version }, start.startEventId, timerStart ?? heldTimerStart(), timerBefore);
  const values = timerStartSqlValues(timer, sqlTruth);
  await session.query({
    text: `INSERT INTO bpmn_platform.definition_timer_starts (process_id, version, ${timerStartSqlColumns}) VALUES ($1, $2${
      values.reduce<string>((sql, _value, index) => `${sql}, $${index + 3}`, "")})`,
    values: [processId, version, ...values],
  });
}

export class PostgresqlDefinitionTimerStartRepository implements DefinitionTimerStartRepository {
  constructor(private readonly runtime: PostgresqlRuntime) {}

  async ofProcess(processId: string, passOver?: PassOver): Promise<ProcessTimerStarts> {
    return await readProcess(this.runtime, processId, passOver);
  }

  async change(change: TimerStartChange): Promise<TimerStartChangeOutcome> {
    return await this.runtime.transaction(async (session) => {
      // The row that the allocation of a version changes (`allocateNext`).
      await session.query({
        text: "SELECT 1 FROM bpmn_platform.definition_version_heads WHERE process_id = $1 FOR UPDATE",
        values: [encodePostgresqlText(change.reference.processId)],
      });
      const { outcome, writes } = changedTimers(await readProcess(session, change.reference.processId, passOverBefore(change.reference.version), "FOR UPDATE OF timer"), change);
      for (const { read, next } of writes) await replaceTimer(session, read, next);
      return outcome;
    });
  }

  async replace(read: StoredTimerStart, next: StoredTimerStart): Promise<boolean> {
    return next.marks === read.marks
      ? await replaceTimer(this.runtime, read, next)
      : await this.runtime.transaction(async (session) => await replaceTimer(session, read, next));
  }

  async recordStartByHand({ reference, processInstanceId, actorId, atEpochMs }: StartByHand): Promise<void> {
    await this.runtime.query({
      text: `
        INSERT INTO bpmn_platform.definition_starts_by_hand (process_instance_id, process_id, version, actor_id, at_epoch_ms)
        SELECT $1::bytea, $2::bytea, $3::bigint, $4::text, $5::bigint
        -- A server that hung until the data of the instance was cleared would else name its starter again.
        WHERE NOT EXISTS (SELECT 1 FROM bpmn_platform.confirmed_process_instances AS start WHERE start.process_instance_id = $1::bytea AND start.state = 'deleted')
        ON CONFLICT (process_instance_id) DO NOTHING
      `,
      values: [encodePostgresqlText(processInstanceId), encodePostgresqlText(reference.processId), reference.version, actorId, atEpochMs],
    });
  }

  async list(limit: number, passOver: PassOver = failTheList): Promise<readonly StoredTimerStart[]> {
    const { rows } = await this.runtime.query({
      text: `
        SELECT timer.*, ${timerStartNotesSql} FROM bpmn_platform.definition_timer_starts AS timer
        LEFT JOIN bpmn_platform.definition_engine_registrations AS registration USING (process_id, version)
        LEFT JOIN (${runningVersionsSql}) AS running USING (process_id)
        WHERE registration.state IS DISTINCT FROM 'refused' AND (timer.version >= COALESCE(running.version, 0) OR timer.engine_lacks = 'laterVersion')
        ORDER BY (timer.confirmed AND timer.engine_lacks IS NULL), timer.needs_attention DESC, timer.process_id, timer.version LIMIT $1
      `,
      values: [limit],
    });
    return readableEntries(DamagedEntryKind.TimerStart, rows, decodeRow, passOver);
  }
}

/** The processes with a timer to order or to read at `nowSql`, an SQL expression for the epoch milliseconds. */
export function dueTimerProcessesSql(nowSql: string): string {
  const { afterDateMs, withoutDateMs, otherwiseMs } = timerReadIntervals;
  return `
    SELECT DISTINCT timer.process_id FROM bpmn_platform.definition_timer_starts AS timer
    JOIN bpmn_platform.definition_engine_registrations AS registration USING (process_id, version)
    JOIN (${runningVersionsSql}) AS running USING (process_id)
    JOIN (${latestTimersSql}) AS latest USING (process_id)
    WHERE registration.state = 'registered' AND (
      timer.version < running.version AND (timer.engine_state IS NULL OR timer.engine_state IN ('active', 'held'))
      OR timer.version = latest.version AND (NOT timer.confirmed OR timer.read_at_epoch_ms IS NULL OR timer.read_at_epoch_ms <= ${nowSql} - CASE
        WHEN timer.engine_state = 'active' AND timer.next_due_epoch_ms IS NULL THEN ${withoutDateMs}
        WHEN timer.engine_state = 'active' AND timer.next_due_epoch_ms <= ${nowSql} THEN ${afterDateMs}
        ELSE ${otherwiseMs} END)
    )
  `;
}

async function readProcess(session: PostgresqlSession, processId: string, passOver: PassOver = failTheList, lock = ""): Promise<ProcessTimerStarts> {
  const values = [encodePostgresqlText(processId)];
  const { rows: [versions] } = await session.query({
    text: `
      SELECT MAX(definition.version) FILTER (WHERE registration.state = 'registered') AS running, MAX(definition.version) AS newest,
        (SELECT version FROM bpmn_platform.definition_engine_registrations WHERE process_id = $1 AND state = 'registered'
          ORDER BY version DESC LIMIT 1 OFFSET 1) AS replaced
      FROM bpmn_platform.definition_versions AS definition LEFT JOIN bpmn_platform.definition_engine_registrations AS registration USING (process_id, version)
      WHERE definition.process_id = $1 AND registration.state IS DISTINCT FROM 'refused'
    `,
    values,
  });
  const { rows } = await session.query({
    text: `
      SELECT timer.*, ${timerStartNotesSql} FROM bpmn_platform.definition_timer_starts AS timer
      LEFT JOIN bpmn_platform.definition_engine_registrations AS registration USING (process_id, version)
      WHERE timer.process_id = $1 AND registration.state IS DISTINCT FROM 'refused' ORDER BY timer.version ${lock}
    `,
    values,
  });
  return {
    running: versionOrNull(versions?.running), replaced: versionOrNull(versions?.replaced), newest: versionOrNull(versions?.newest),
    timers: readableEntries(DamagedEntryKind.TimerStart, rows, decodeRow, passOver),
  };
}

async function replaceTimer(session: PostgresqlSession, { reference, writes, marks }: StoredTimerStart, next: StoredTimerStart): Promise<boolean> {
  const values = timerStartSqlValues({ ...next, writes: writes + 1 }, sqlTruth);
  const assignments = timerStartSqlColumnNames.reduce((sql, name, index) => `${sql}${sql === "" ? "" : ", "}${name} = $${index + 4}`, "");
  const { rowCount } = await session.query({
    text: `UPDATE bpmn_platform.definition_timer_starts SET ${assignments} WHERE process_id = $1 AND version = $2 AND writes = $3`,
    values: [encodePostgresqlText(reference.processId), reference.version, writes, ...values],
  });
  if (rowCount !== 1) return false;
  if (next.marks !== marks) await replaceMarks(session, next);
  return true;
}

async function replaceMarks(session: PostgresqlSession, { reference, marks }: StoredTimerStart): Promise<void> {
  const processId = encodePostgresqlText(reference.processId);
  await session.query({
    text: "DELETE FROM bpmn_platform.definition_timer_start_marks WHERE process_id = $1 AND version = $2", values: [processId, reference.version],
  });
  for (const { reason, refusal, count, actorId, atEpochMs } of marks) {
    await session.query({
      text: `
        INSERT INTO bpmn_platform.definition_timer_start_marks (process_id, version, reason, refusal, count, actor_id, at_epoch_ms)
        VALUES ($1, $2, $3, $4, $5, $6, $7)
      `,
      values: [processId, reference.version, reason, refusal ?? "", count, actorId, atEpochMs],
    });
  }
}

function decodeRow(row: PostgresqlRow): StoredTimerStart {
  return decodeTimerStart(row, requireNonemptyByteText(row, "process_id"));
}

function versionOrNull(value: unknown): number | null {
  return value === null || value === undefined ? null : storedVersionNumber(value);
}
