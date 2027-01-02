import { HistoryCheckState } from "@bpmn-lean/platform-contracts";
import type { ActionHistoryIndexLoss, LastHistoryCheck } from "@bpmn-lean/platform-contracts";
import type { PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { maximumDifferingEntries } from "./history-entry.js";
import { decodeAuditInteger, requireAuditOrdinal } from "./postgresql-audit-values.js";
import { isDeletedSql, marksTable } from "./postgresql-history-marks.js";

/** The two action histories, by what their actions are about: tasks, or steps and instances. */
export const HistoryName = { Work: "work", Incident: "incident" } as const;
export type HistoryName = typeof HistoryName[keyof typeof HistoryName];

/** How far the daily checks have come and what the last ones found, a row for each history. */
export const checksTable = "bpmn_platform.action_history_checks";
/** Which entries they found not whole, of each history the first `maximumDifferingEntries` of a check, and what they found of each. */
export const damageTable = "bpmn_platform.action_history_damage";

/** What a check found of an entry that is not whole. What the database cannot read in one of its records is damaged. */
export const KnownDamage = { Damaged: "damaged", Missing: "missing" } as const;
export type KnownDamage = typeof KnownDamage[keyof typeof KnownDamage];

export const nowSql = "floor(extract(epoch FROM statement_timestamp()) * 1000)::bigint";

/** A check begins this long after the one before began. */
export const checkEveryMs = 86_400_000;

/** Whether a day went by without a check that ended, by the row `stored`. Before the first one ended it counts from the begin, as which the migration stored the day before it. Without a row nobody knows of any check. */
export const isLateSql = `COALESCE(COALESCE(stored.result_at_epoch_ms, stored.began_at_epoch_ms) < ${nowSql} - ${String(2 * checkEveryMs)}, true)`;

/** How many entries the last check of the row `stored` counted beyond those that it names, which no look marks unless its page reaches them. */
export const unmarkedSql = `greatest(0, stored.result_damaged + stored.result_missing - ${String(maximumDifferingEntries)})`;

/** The entries up to `through` that the daily check found damaged or missing and that were not deleted since, whether any was ever deleted, what came of the last one, and the indexes that it found to lack entries. One that began and never ended is late as well, from its begin on. */
export async function readKnownDamage(
  database: Pick<PostgresqlRuntime, "query">, history: HistoryName, through: number,
): Promise<Readonly<{ damaged: readonly number[]; missing: readonly number[]; indexLosses: readonly ActionHistoryIndexLoss[]; hasDeleted: boolean; lastCheck: LastHistoryCheck }>> {
  const upTo = (kind: KnownDamage) => `ARRAY(SELECT ordinal::text FROM ${damageTable} AS damage WHERE damage.history = $1 AND damage.ordinal <= $2::bigint AND damage.kind = '${kind}' AND NOT ${isDeletedSql(history, "damage.ordinal")} ORDER BY damage.ordinal LIMIT ${String(maximumDifferingEntries)})`;
  const { rows: [row] } = await database.query<PostgresqlRow>({
    text: `SELECT stored.result_entries::text AS entries, stored.result_began_at_epoch_ms::text AS began_at, stored.result_compared AS is_compared, ${isLateSql} AS is_late, ${unmarkedSql}::text AS unmarked,
        ${upTo(KnownDamage.Damaged)} AS known_damaged, ${upTo(KnownDamage.Missing)} AS known_missing,
        stored.result_index_losses AS index_losses, EXISTS (SELECT 1 FROM ${marksTable} AS mark WHERE mark.history = $1) AS has_deleted
      FROM (SELECT $1::text AS name) AS asked LEFT JOIN ${checksTable} AS stored ON stored.history = asked.name`,
    values: [history, through],
  });
  const [damaged, missing] = [row?.known_damaged, row?.known_missing].map((known) => {
    if (!Array.isArray(known)) throw new TypeError("the numbers of the damaged entries are no list");
    return known.map((ordinal: unknown) => requireAuditOrdinal(ordinal, "number of a damaged entry"));
  }) as [number[], number[]];
  return { damaged, missing, indexLosses: (row!.index_losses ?? []) as readonly ActionHistoryIndexLoss[], hasDeleted: row!.has_deleted === true, lastCheck: lastCheckOf(row!) };
}

function lastCheckOf(row: PostgresqlRow): LastHistoryCheck {
  const isLate = row.is_late === true;
  if (row.is_compared === null) return { state: HistoryCheckState.None, isLate };
  const beganAt = new Date(decodeAuditInteger(row.began_at, "begin of a check")).toISOString();
  return row.is_compared !== true ? { state: HistoryCheckState.NotComparable, beganAt, isLate } : {
    state: HistoryCheckState.Compared, through: decodeAuditInteger(row.entries, "entries checked"), beganAt, isLate, unmarked: decodeAuditInteger(row.unmarked, "entries without a mark"),
  };
}
