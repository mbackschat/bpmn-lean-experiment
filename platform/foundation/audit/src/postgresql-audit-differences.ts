import type { PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { contradictsFiltersSql } from "./audit-filter.js";
import type { AuditFilter } from "./audit-filter.js";
import { maximumDifferingEntries } from "./history-entry.js";
import { contentHashesSql } from "./postgresql-audit-stream.js";
import type { PostgresqlAuditTables } from "./postgresql-audit-stream.js";
import { boundSql, numberedParameters, requireAuditOrdinal } from "./postgresql-audit-values.js";
import { deletedBetweenSql, isDeletedSql } from "./postgresql-history-marks.js";
import { isRefusedThroughout, readableParts, refusedNumbers, upToRefusals } from "./postgresql-history-parts.js";
import type { LookEnd } from "./postgresql-history-parts.js";

const blockBits = 10;
const blockLength = 2 ** blockBits;
/** What one statement reads, about 0.3 s of a disk, so that none comes near the five seconds after which it would be ended. */
const portionBlocks = 64;
const namedBlocks = 8;
/** What the database refuses to read is narrowed down to so many entries, since a look then reads each of them from both records anyway. */
const refusedLength = 64;
/** Where more entries than these stand in refused parts, some 40 lost pages of a table, the record counts as lost. */
const mostRefused = 4_000;
/** How many refusals that may take. One damaged page of a table takes about 10 to 15. */
const narrowingRefusals = 500;

/**
 * The entries from `first` to `last` that the two records do not hold alike, or hold neither, those that stand in one of them twice, and those
 * whose columns contradict their event in one of `filters`. A deleted entry is not among them, unless one of the records still has it. Among them stand those that the database cannot read, with a few of their neighbours
 * that need not differ. Null if more than `maximumDifferingEntries` differ, or if a part of the two records differs and none of its entries tells
 * how. Throws the refusal of the database where one record is lost, or so damaged that it takes too long to find out what can be read.
 *
 * `end` ends the search between two statements.
 */
export async function differingOrdinals(
  database: Pick<PostgresqlRuntime, "query">, stream: PostgresqlAuditTables, filters: readonly AuditFilter[],
  first: number, last: number, end: LookEnd,
): Promise<readonly number[] | null> {
  const found: number[] = [];
  const refused: number[] = [];
  const named = async ({ text, values }: Statement): Promise<readonly number[]> => {
    end.goesOn();
    const { rows } = await database.query<PostgresqlRow & Readonly<{ found: unknown }>>({ text, values });
    return rows.map((row) => requireAuditOrdinal(row.found, `place of the ${stream.name}`));
  };
  const differing = async (from: number, to: number): Promise<readonly number[] | null> => {
    const blocks = await named(differingBlocksSql(stream, filters, from, to));
    const ofBlocks: number[] = [];
    for (let index = 0; index < blocks.length && ofBlocks.length <= maximumDifferingEntries; index += namedBlocks) {
      const asked = blocks.slice(index, index + namedBlocks);
      const entries = await named(differingEntriesSql(stream, filters, asked, from, to));
      ofBlocks.push(...entries);
      const explained = new Set(entries.map((ordinal) => Math.floor(ordinal / blockLength) + 1));
      if (ofBlocks.length <= maximumDifferingEntries && !asked.every((block) => explained.has(block))) return null;
    }
    return ofBlocks;
  };
  const mayNarrow = upToRefusals(narrowingRefusals, end.narrowsOn);
  let isLost: boolean | null = null;
  for (let [from, to] = [first, 0]; from <= last; from = to + 1) {
    // Counted from where the search begins, so that a look at the newest entries needs one statement wherever they stand.
    to = Math.min(last, (Math.floor(from / blockLength) + portionBlocks) * blockLength - 1);
    for await (const part of readableParts(from, to, { mayNarrow, enough: refusedLength }, differing)) {
      if (!part.isRead) {
        // A record that is lost, for which the other one is needed, and not one with damaged pages.
        isLost ??= await isRefusedThroughout(first, last, differing);
        refused.push(...refusedNumbers(part, refusedLength));
        if (isLost || refused.length > mostRefused) throw part.refusal;
      } else if (part.found === null) return null;
      else found.push(...part.found);
      if (found.length > maximumDifferingEntries) return null;
    }
  }
  return [...found, ...refused];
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
    WHERE second_record.contradicted OR first_record.entries + ${deletedBetweenSql(stream.history, "listed.first_ordinal", "listed.last_ordinal")} <> listed.last_ordinal - listed.first_ordinal + 1
      OR (first_record.entries, first_record.events, first_record.identities) IS DISTINCT FROM (second_record.entries, second_record.events, second_record.identities)
    ORDER BY listed.block
  ` };
}

/** `blocks` are named as `differingBlocksSql` names them. */
function differingEntriesSql(stream: PostgresqlAuditTables, filters: readonly AuditFilter[], blocks: readonly number[], from: number, to: number): Statement {
  const values: unknown[] = [blocks, from, to];
  const contradicts = contradictsFiltersSql(filters, numberedParameters(values), "strpos");
  const ofBlock = `ordinal >= ((listed.named - 1) << ${String(blockBits)}) AND ordinal < (listed.named << ${String(blockBits)}) AND ordinal BETWEEN ${boundSql("$2")} AND ${boundSql("$3")}`;
  const record = (table: string, outcomeColumn: string, also: string) => `
      SELECT stored.* FROM unnest($1::bigint[]) AS listed (named) CROSS JOIN LATERAL (
        SELECT ordinal, event_id, action_id, ${outcomeColumn} AS action_outcome, event_json${also} FROM ${table} WHERE ${ofBlock}
      ) AS stored`;
  const isDeleted = isDeletedSql(stream.history, "places.ordinal");
  // Both rows of an entry that stands twice can be whole, and then each agrees with the other record.
  const standsTwice = (record: string) => `places.ordinal IN (SELECT ordinal FROM ${record} GROUP BY ordinal HAVING count(*) > 1)`;
  return { values, text: `
    WITH places AS (
      SELECT ordinal FROM unnest($1::bigint[]) AS listed (named)
      CROSS JOIN LATERAL generate_series((listed.named - 1) << ${String(blockBits)}, (listed.named << ${String(blockBits)}) - 1) AS ordinal
      WHERE ordinal BETWEEN ${boundSql("$2")} AND ${boundSql("$3")}
    ), first_record AS MATERIALIZED (${record(stream.source, "action_outcome", "")}
    ), second_record AS MATERIALIZED (${record(stream.sink, stream.outcomeColumn, `, ${contradicts} AS contradicted`)}
    )
    SELECT places.ordinal::text AS found
    FROM places LEFT JOIN first_record USING (ordinal) LEFT JOIN second_record USING (ordinal)
    WHERE (first_record.event_json IS NULL AND second_record.event_json IS NULL AND NOT ${isDeleted}) OR (first_record.event_json IS NULL) <> (second_record.event_json IS NULL)
      OR (first_record.event_json IS NOT NULL AND ${isDeleted}) OR second_record.event_json IS NULL OR second_record.contradicted
      OR ${standsTwice("first_record")} OR ${standsTwice("second_record")}
      OR (first_record.event_id, first_record.action_id, first_record.action_outcome, first_record.event_json)
        IS DISTINCT FROM (second_record.event_id, second_record.action_id, second_record.action_outcome, second_record.event_json)
    GROUP BY places.ordinal
    ORDER BY places.ordinal
    LIMIT ${String(maximumDifferingEntries + 1)}
  ` };
}
