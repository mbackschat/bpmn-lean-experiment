import { HistoryCheckState } from "@bpmn-lean/platform-contracts";
import type { LastHistoryCheck } from "@bpmn-lean/platform-contracts";
import type { PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { maximumDifferingEntries } from "./history-entry.js";
import { decodeAuditInteger, requireAuditOrdinal } from "./postgresql-audit-values.js";

/** The two action histories, by what their actions are about: tasks, or steps and instances. */
export const HistoryName = { Work: "work", Incident: "incident" } as const;
export type HistoryName = typeof HistoryName[keyof typeof HistoryName];

/** How far the daily checks have come and what the last ones found, a row for each history. */
export const checksTable = "bpmn_platform.action_history_checks";
/** Which entries they found damaged or missing, of each history the first `maximumDifferingEntries` of a check, and which of them the database could not read. */
export const damageTable = "bpmn_platform.action_history_damage";

export const nowSql = "floor(extract(epoch FROM statement_timestamp()) * 1000)::bigint";

/** A check begins this long after the one before began. */
export const checkEveryMs = 86_400_000;

/** Whether a day went by without a check that ended, where the last one ended at `endedAt`. */
export const isLateSql = (endedAt: string) => `${endedAt} < ${nowSql} - ${String(2 * checkEveryMs)}`;

/**
 * How many entries the last check of the row `stored` counted that no look marks by itself: more than it names, or such that the database cannot
 * read. To read one of these would refuse the whole look.
 */
export const unmarkedSql = `least(stored.result_damaged + stored.result_missing, greatest(0, stored.result_damaged + stored.result_missing - ${String(maximumDifferingEntries)})
  + (SELECT count(*) FROM ${damageTable} AS unread WHERE unread.history = stored.history AND unread.is_unreadable))`;

/** The newest of the entries up to `through` that the daily check found damaged or missing, and what came of the last one. One that began and never ended is late as well, from its begin on. */
export async function readKnownDamage(
  database: Pick<PostgresqlRuntime, "query">, history: HistoryName, through: number,
): Promise<Readonly<{ ordinals: readonly number[]; lastCheck: LastHistoryCheck }>> {
  const { rows: [row] } = await database.query<PostgresqlRow>({
    text: `SELECT stored.result_entries::text AS entries, stored.result_began_at_epoch_ms::text AS began_at, stored.result_compared AS is_compared, ${isLateSql("COALESCE(stored.result_at_epoch_ms, stored.began_at_epoch_ms)")} AS is_late, ${unmarkedSql}::text AS unmarked,
        ARRAY(SELECT ordinal::text FROM ${damageTable} AS damage WHERE damage.history = $1 AND damage.ordinal <= $2::bigint AND NOT damage.is_unreadable ORDER BY damage.ordinal DESC LIMIT ${String(maximumDifferingEntries)}) AS known
      FROM (SELECT $1::text AS name) AS asked LEFT JOIN ${checksTable} AS stored ON stored.history = asked.name`,
    values: [history, through],
  });
  const known = row?.known;
  if (!Array.isArray(known)) throw new TypeError("the numbers of the damaged entries are no list");
  return {
    ordinals: known.map((ordinal: unknown) => requireAuditOrdinal(ordinal, "number of a damaged entry")),
    lastCheck: lastCheckOf(row!),
  };
}

function lastCheckOf(row: PostgresqlRow): LastHistoryCheck {
  const isLate = row.is_late === true;
  if (row.is_compared === null) return { state: HistoryCheckState.None, isLate };
  const beganAt = new Date(decodeAuditInteger(row.began_at, "begin of a check")).toISOString();
  return row.is_compared !== true ? { state: HistoryCheckState.NotComparable, beganAt, isLate } : {
    state: HistoryCheckState.Compared, through: decodeAuditInteger(row.entries, "entries checked"), beganAt, isLate, unmarked: decodeAuditInteger(row.unmarked, "entries without a mark"),
  };
}
