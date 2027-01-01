import type { PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { contradictsFiltersSql } from "./audit-filter.js";
import type { AuditFilter } from "./audit-filter.js";
import { maximumDifferingEntries } from "./history-entry.js";
import { contentHashesSql } from "./postgresql-audit-stream.js";
import type { PostgresqlAuditTables } from "./postgresql-audit-stream.js";
import { numberedParameters, requireAuditOrdinal } from "./postgresql-audit-values.js";

const blockBits = 10;
const blockLength = 2 ** blockBits;
/** What one statement reads, about 0.3 s of a disk, so that none comes near the five seconds after which it would be ended. */
const portionBlocks = 64;
const namedBlocks = 8;

/**
 * The entries from `first` to `last` that the two records do not hold alike, or hold neither, those that stand in one of them twice, and those
 * whose columns contradict their event in one of `filters`, in their order. Null if there are more than `maximumDifferingEntries`, or if a part
 * of the two records differs and none of its entries tells how.
 *
 * `signal` ends the search between two statements.
 */
export async function differingOrdinals(
  database: Pick<PostgresqlRuntime, "query">, stream: PostgresqlAuditTables, filters: readonly AuditFilter[],
  first: number, last: number, signal: AbortSignal | undefined,
): Promise<readonly number[] | null> {
  const found: number[] = [];
  const named = async ({ text, values }: Statement): Promise<readonly number[]> => {
    signal?.throwIfAborted();
    const { rows } = await database.query<PostgresqlRow & Readonly<{ found: unknown }>>({ text, values });
    return rows.map((row) => requireAuditOrdinal(row.found, `place of the ${stream.name}`));
  };
  for (let [from, to] = [first, 0]; from <= last; from = to + 1) {
    // Counted from where the search begins, so that a look at the newest entries needs one statement wherever they stand.
    to = Math.min(last, (Math.floor(from / blockLength) + portionBlocks) * blockLength - 1);
    const blocks = await named(differingBlocksSql(stream, filters, from, to));
    for (let index = 0; index < blocks.length; index += namedBlocks) {
      const asked = blocks.slice(index, index + namedBlocks);
      const entries = await named(differingEntriesSql(stream, filters, asked, from, to));
      found.push(...entries);
      if (found.length > maximumDifferingEntries) return null;
      const explained = new Set(entries.map((ordinal) => Math.floor(ordinal / blockLength) + 1));
      if (!asked.every((block) => explained.has(block))) return null;
    }
  }
  return found;
}

type Statement = Readonly<{ text: string; values: readonly unknown[] }>;

/** A block is named by its number plus one, so that the first is no zero. */
function differingBlocksSql(stream: PostgresqlAuditTables, filters: readonly AuditFilter[], from: number, to: number): Statement {
  const values: unknown[] = [from, to];
  const contradicts = contradictsFiltersSql(filters, numberedParameters(values), "strpos");
  const inBlock = "ordinal BETWEEN listed.first_ordinal AND listed.last_ordinal";
  const totals = (outcomeColumn: string) => {
    const { events, identities } = contentHashesSql(outcomeColumn);
    return `count(*) AS entries, sum(${events}) AS events, sum(${identities}) AS identities`;
  };
  return { values, text: `
    SELECT (listed.block + 1)::text AS found
    FROM (
      SELECT block, greatest(block << ${String(blockBits)}, $1::bigint) AS first_ordinal, least(((block + 1) << ${String(blockBits)}) - 1, $2::bigint) AS last_ordinal
      FROM generate_series($1::bigint >> ${String(blockBits)}, $2::bigint >> ${String(blockBits)}) AS block
    ) AS listed
    CROSS JOIN LATERAL (SELECT ${totals("action_outcome")} FROM ${stream.source} WHERE ${inBlock}) AS first_record
    CROSS JOIN LATERAL (
      SELECT ${totals(stream.outcomeColumn)}, COALESCE(bool_or(${contradicts}), false) AS contradicted FROM ${stream.sink} WHERE ${inBlock}
    ) AS second_record
    WHERE second_record.contradicted OR first_record.entries <> listed.last_ordinal - listed.first_ordinal + 1
      OR (first_record.entries, first_record.events, first_record.identities) IS DISTINCT FROM (second_record.entries, second_record.events, second_record.identities)
    ORDER BY listed.block
  ` };
}

/** `blocks` are named as `differingBlocksSql` names them. */
function differingEntriesSql(stream: PostgresqlAuditTables, filters: readonly AuditFilter[], blocks: readonly number[], from: number, to: number): Statement {
  const values: unknown[] = [blocks, from, to];
  const contradicts = contradictsFiltersSql(filters, numberedParameters(values), "strpos");
  const ofBlock = `ordinal >= ((listed.named - 1) << ${String(blockBits)}) AND ordinal < (listed.named << ${String(blockBits)}) AND ordinal BETWEEN $2::bigint AND $3::bigint`;
  const record = (table: string, outcomeColumn: string, also: string) => `
      SELECT stored.* FROM unnest($1::bigint[]) AS listed (named) CROSS JOIN LATERAL (
        SELECT ordinal, event_id, action_id, ${outcomeColumn} AS action_outcome, event_json${also} FROM ${table} WHERE ${ofBlock}
      ) AS stored`;
  // Both rows of an entry that stands twice can be whole, and then each agrees with the other record.
  const standsTwice = (record: string) => `places.ordinal IN (SELECT ordinal FROM ${record} GROUP BY ordinal HAVING count(*) > 1)`;
  return { values, text: `
    WITH places AS (
      SELECT ordinal FROM unnest($1::bigint[]) AS listed (named)
      CROSS JOIN LATERAL generate_series((listed.named - 1) << ${String(blockBits)}, (listed.named << ${String(blockBits)}) - 1) AS ordinal
      WHERE ordinal BETWEEN $2::bigint AND $3::bigint
    ), first_record AS MATERIALIZED (${record(stream.source, "action_outcome", "")}
    ), second_record AS MATERIALIZED (${record(stream.sink, stream.outcomeColumn, `, ${contradicts} AS contradicted`)}
    )
    SELECT places.ordinal::text AS found
    FROM places LEFT JOIN first_record USING (ordinal) LEFT JOIN second_record USING (ordinal)
    WHERE first_record.event_json IS NULL OR second_record.event_json IS NULL OR second_record.contradicted
      OR ${standsTwice("first_record")} OR ${standsTwice("second_record")}
      OR (first_record.event_id, first_record.action_id, first_record.action_outcome, first_record.event_json)
        IS DISTINCT FROM (second_record.event_id, second_record.action_id, second_record.action_outcome, second_record.event_json)
    GROUP BY places.ordinal
    ORDER BY places.ordinal
    LIMIT ${String(maximumDifferingEntries + 1)}
  ` };
}
