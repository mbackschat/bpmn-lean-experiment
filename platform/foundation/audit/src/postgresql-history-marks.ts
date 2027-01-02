import type { PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { boundSql, requireAuditOrdinal } from "./postgresql-audit-values.js";
import type { HistoryName } from "./postgresql-history-damage.js";

/** Which entries were deleted with their instances: a row for each thousand numbers of a history, with a bit for each, the first at the left. */
export const marksTable = "bpmn_platform.action_history_marks";

/** How many numbers a row of marks is about. */
export const markedTogether = 1_000;
const length = String(markedTogether);

/** Whether the entry `ordinal` was deleted. */
export const isDeletedSql = (history: HistoryName, ordinal: string): string => `EXISTS (
  SELECT 1 FROM ${marksTable} AS mark WHERE mark.history = '${history}' AND mark.thousand = (${ordinal} - 1) / ${length} AND get_bit(mark.deleted, ((${ordinal} - 1) % ${length})::integer) = 1
)`;

/** How many of the entries from `first` to `last` were deleted. */
export function deletedBetweenSql(history: HistoryName, first: string, last: string): string {
  const [from, to] = [`greatest(${first}, mark.thousand * ${length} + 1)`, `least(${last}, (mark.thousand + 1) * ${length})`];
  return `(
    SELECT COALESCE(sum(bit_count(substring(mark.deleted FROM (${from} - mark.thousand * ${length})::integer FOR (${to} - ${from} + 1)::integer))), 0)
    FROM ${marksTable} AS mark WHERE mark.history = '${history}' AND mark.thousand BETWEEN (${first} - 1) / ${length} AND (${last} - 1) / ${length}
  )`;
}

/**
 * How many entries were deleted, and the sum of their numbers, as one row. The place of a bit in its row is the sum of the powers of two in it, so ten
 * counts tell the sum of all places of a row, and no bit is looked at alone.
 */
export function deletedTotalsSql(history: HistoryName): string {
  const places = Array.from({ length: 10 }, (_, power) => 2 ** power)
    .reduce((sum, step) => `${sum} + ${String(step)} * bit_count(mark.deleted & left(repeat(repeat('0', ${String(step)}) || repeat('1', ${String(step)}), ${String(Math.ceil(markedTogether / step / 2))}), ${length})::bit(${length}))`, "0");
  return `SELECT COALESCE(sum(bit_count(mark.deleted)), 0) AS entries, COALESCE(sum(bit_count(mark.deleted)::numeric * (mark.thousand * ${length} + 1) + ${places}), 0) AS sum
    FROM ${marksTable} AS mark WHERE mark.history = '${history}'`;
}

/**
 * Those of `ordinals` that were deleted and that none of `records` still has. Asked after the entries were read, and of each that one record lacked: one that is
 * deleted between two readings would look lost, or as if only the first record had it.
 */
export async function deletedAmong(database: Pick<PostgresqlRuntime, "query">, history: HistoryName, ordinals: readonly number[], records: readonly string[]): Promise<ReadonlySet<number>> {
  if (ordinals.length === 0) return new Set();
  const isGone = records.reduce((sql, table) => `${sql} AND NOT EXISTS (SELECT 1 FROM ${table} AS kept WHERE kept.ordinal = asked.ordinal)`, "");
  const { rows } = await database.query<PostgresqlRow>({
    text: `SELECT asked.ordinal::text AS deleted_entry FROM unnest($1::bigint[]) AS asked (ordinal) WHERE ${isDeletedSql(history, "asked.ordinal")}${isGone}`, values: [ordinals],
  });
  return new Set(rows.map((row) => requireAuditOrdinal(row.deleted_entry, "number of a deleted entry")));
}

/**
 * The first `limit` numbers from `first` to `last` whose entries were not deleted, or from `last` on down if `isDescending`. A thousand that was deleted
 * whole costs no more than its row of marks, and of those that were not, each has such a number, but for the two at the ends.
 */
export async function undeletedNumbers(
  database: Pick<PostgresqlRuntime, "query">, history: HistoryName, { first, last, isDescending, limit }: Readonly<{ first: number; last: number; isDescending: boolean; limit: number }>,
): Promise<readonly number[]> {
  if (last < first) return [];
  const thousandOf = (ordinal: number) => Math.floor((ordinal - 1) / markedTogether);
  const { rows } = await database.query<PostgresqlRow>({
    text: `
      SELECT place.thousand::text AS thousand, mark.deleted::text AS deleted_bits
      FROM generate_series(${boundSql("$1")}, ${boundSql("$2")}) AS place (thousand) LEFT JOIN ${marksTable} AS mark ON mark.history = '${history}' AND mark.thousand = place.thousand
      WHERE mark.deleted IS NULL OR bit_count(mark.deleted) < ${length}
      ORDER BY place.thousand ${isDescending ? "DESC" : "ASC"} LIMIT $3::bigint
    `,
    values: [thousandOf(first), thousandOf(last), limit + 2],
  });
  const found: number[] = [];
  for (const { thousand, deleted_bits: bits } of rows) {
    const begin = Number(thousand) * markedTogether + 1;
    const places = Array.from({ length: markedTogether }, (_, index) => index).filter((index) => typeof bits !== "string" || bits[index] !== "1");
    found.push(...(isDescending ? places.toReversed() : places).map((index) => begin + index).filter((ordinal) => ordinal >= first && ordinal <= last));
    if (found.length >= limit) break;
  }
  return found.slice(0, limit);
}
