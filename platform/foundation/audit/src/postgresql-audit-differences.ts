import type { PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { contradictsFiltersSql } from "./audit-filter.js";
import type { AuditFilter } from "./audit-filter.js";
import { maximumDifferingEntries } from "./history-entry.js";
import { contentHashesSql, numberedParameters } from "./postgresql-audit-stream.js";
import type { PostgresqlAuditStream } from "./postgresql-audit-stream.js";
import { requireAuditOrdinal } from "./postgresql-audit-values.js";

const blockBits = 10;
const blockLength = 2 ** blockBits;
/** What one statement reads, about 0.3 s of a disk, so that none comes near the five seconds after which it would be ended. */
const portionLength = 64 * blockLength;
const namedBlocks = 8;

/**
 * The entries from `first` to `last` that the two records do not hold alike, or hold neither, and those whose columns contradict their
 * event in one of `filters`, in their order. Null if there are more than `maximumDifferingEntries`.
 *
 * It is asked only after the totals of the records differed. Totals of blocks cost 2.0 to 3.7 times as much from memory as those of the
 * whole records, because PostgreSQL shares that reading among several processes and the reading by the key not (hosted, PostgreSQL 18,
 * 2027-01-01), so a look forms them only where it has to. `signal` ends the search between two statements.
 */
export async function differingOrdinals(
  database: Pick<PostgresqlRuntime, "query">, stream: PostgresqlAuditStream, filters: readonly AuditFilter[],
  first: number, last: number, signal: AbortSignal | undefined,
): Promise<readonly number[] | null> {
  const found: number[] = [];
  const named = async ({ text, values }: Statement): Promise<readonly number[]> => {
    signal?.throwIfAborted();
    const { rows } = await database.query<PostgresqlRow & Readonly<{ found: unknown }>>({ text, values });
    return rows.map((row) => requireAuditOrdinal(row.found, `place of the ${stream.name}`));
  };
  for (let from = first; from <= last; from = (Math.floor(from / portionLength) + 1) * portionLength) {
    const to = Math.min(last, (Math.floor(from / portionLength) + 1) * portionLength - 1);
    const blocks = await named(differingBlocksSql(stream, filters, from, to));
    for (let index = 0; index < blocks.length; index += namedBlocks) {
      found.push(...await named(differingEntriesSql(stream, filters, blocks.slice(index, index + namedBlocks), from, to)));
      if (found.length > maximumDifferingEntries) return null;
    }
  }
  return found;
}

type Statement = Readonly<{ text: string; values: readonly unknown[] }>;

/** A block is named by its number plus one, so that the first is no zero. */
function differingBlocksSql(stream: PostgresqlAuditStream, filters: readonly AuditFilter[], from: number, to: number): Statement {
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
function differingEntriesSql(stream: PostgresqlAuditStream, filters: readonly AuditFilter[], blocks: readonly number[], from: number, to: number): Statement {
  const values: unknown[] = [blocks, from, to];
  const contradicts = contradictsFiltersSql(filters, numberedParameters(values), "strpos");
  const ofBlock = `ordinal >= ((listed.named - 1) << ${String(blockBits)}) AND ordinal < (listed.named << ${String(blockBits)}) AND ordinal BETWEEN $2::bigint AND $3::bigint`;
  const record = (table: string, outcomeColumn: string, also: string) => `
      SELECT stored.* FROM unnest($1::bigint[]) AS listed (named) CROSS JOIN LATERAL (
        SELECT ordinal, event_id, action_id, ${outcomeColumn} AS action_outcome, event_json${also} FROM ${table} WHERE ${ofBlock}
      ) AS stored`;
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
      OR (first_record.event_id, first_record.action_id, first_record.action_outcome, first_record.event_json)
        IS DISTINCT FROM (second_record.event_id, second_record.action_id, second_record.action_outcome, second_record.event_json)
    ORDER BY places.ordinal
    LIMIT ${String(maximumDifferingEntries + 1)}
  ` };
}
