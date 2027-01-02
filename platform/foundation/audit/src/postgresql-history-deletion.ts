import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";

import { workStream } from "./postgresql-audit-repository.js";
import type { PostgresqlAuditTables } from "./postgresql-audit-stream.js";
import { damageTable, nowSql } from "./postgresql-history-damage.js";
import { incidentStream } from "./postgresql-incident-audit-repository.js";

/** Which entries were deleted with their instances: a row for each thousand numbers of a history, with a bit for each, the first at the left. */
export const marksTable = "bpmn_platform.action_history_marks";

/**
 * Removes the entries of ended instances from both records of a history, the earliest of each instance first, and leaves the mark of each in the same
 * statement, so that no number is ever without its entry and its mark. `share` is how many rows and bytes may go of each instance, and the first
 * entry goes whatever its size is. `keys` have the bytes of the identities in hexadecimal. An entry that names another instance stays. One that is not
 * copied yet keeps its instance unfinished until it is: the copy goes by the numbers, and would stand still for everybody at one that is missing.
 */
function deletedEntriesOf({ history, source, sink }: PostgresqlAuditTables) {
  const entriesOf = (table: string) => `(
    SELECT entry.ordinal, pg_column_size(entry.event_json)::bigint AS size, ${table === source ? "entry.delivered" : "true"} AS is_copied FROM ${table} AS entry
    WHERE entry.hosting_process_instance_id = given.process_instance_id ORDER BY entry.hosting_process_instance_id, entry.ordinal LIMIT $2::bigint + 1
  )`;
  const isTheirs = "(hosting_process_instance_id IS NULL OR hosting_process_instance_id = ANY ($1::bytea[]))";
  const text = `
    WITH found AS MATERIALIZED (
      SELECT given.process_instance_id, own.ordinal, own.size,
        own.is_copied AND row_number() OVER own_entries <= $2::bigint AND sum(own.size) OVER own_entries - own.size < $3::bigint AS goes
      FROM unnest($1::bytea[]) AS given (process_instance_id) CROSS JOIN LATERAL (
        SELECT recorded.ordinal, sum(recorded.size)::bigint AS size, bool_and(recorded.is_copied) AS is_copied FROM (${entriesOf(source)} UNION ALL ${entriesOf(sink)}) AS recorded GROUP BY recorded.ordinal
      ) AS own
      WINDOW own_entries AS (PARTITION BY given.process_instance_id ORDER BY own.ordinal)
    ), gone_from_source AS (
      DELETE FROM ${source} WHERE ordinal = ANY (ARRAY(SELECT ordinal FROM found WHERE goes)) AND ${isTheirs} RETURNING 1
    ), gone_from_sink AS (
      DELETE FROM ${sink} WHERE ordinal = ANY (ARRAY(SELECT ordinal FROM found WHERE goes)) AND ${isTheirs} RETURNING 1
    ), no_longer_damaged AS (
      DELETE FROM ${damageTable} WHERE history = '${history}' AND ordinal = ANY (ARRAY(SELECT ordinal FROM found WHERE goes))
    ), marked AS (
      INSERT INTO ${marksTable} AS stored (history, thousand, deleted, last_deleted_at_epoch_ms)
      SELECT '${history}', (ordinal - 1) / 1000, bit_or(set_bit(repeat('0', 1000)::bit(1000), ((ordinal - 1) % 1000)::integer, 1)), ${nowSql}
      FROM found WHERE goes GROUP BY (ordinal - 1) / 1000
      ON CONFLICT (history, thousand) DO UPDATE SET deleted = stored.deleted | excluded.deleted, last_deleted_at_epoch_ms = excluded.last_deleted_at_epoch_ms
    )
    SELECT encode(process_instance_id, 'hex') AS key, COALESCE(sum(size) FILTER (WHERE goes), 0)::text AS bytes, bool_or(NOT goes) AS is_more,
      ((SELECT count(*) FROM gone_from_source) + (SELECT count(*) FROM gone_from_sink))::integer AS gone
    FROM found GROUP BY process_instance_id
  `;
  return {
    tables: [source, sink].map((name) => name.slice("bpmn_platform.".length)),
    clear: async (session: Pick<PostgresqlSession, "query">, keys: readonly string[], share: Readonly<{ rows: number; bytes: number }>) => {
      // Each entry is a row in both records.
      const { rows } = await session.query({ text, values: [keys.map((key) => Buffer.from(key, "hex")), Math.max(1, Math.floor(share.rows / 2)), share.bytes] });
      return {
        rows: Number(rows[0]?.gone ?? 0), bytes: rows.reduce((all, row) => all + Number(row.bytes), 0),
        unfinished: new Set(rows.filter((row) => row.is_more === true).map(({ key }) => key as string)),
      };
    },
  };
}

/**
 * Whether an entry waits to be copied that does not name its instance, as none did that was written before entries had a column for it. It may be about
 * any instance. All later ones name theirs, so only the first that waits has to be looked at, and once none waits none comes again.
 */
export async function isUnnamedEntryWaiting(session: Pick<PostgresqlSession, "query">): Promise<boolean> {
  const first = ({ source }: PostgresqlAuditTables) => `COALESCE((SELECT entry.hosting_process_instance_id IS NULL FROM ${source} AS entry WHERE NOT entry.delivered ORDER BY entry.ordinal LIMIT 1), false)`;
  const { rows: [row] } = await session.query({ text: `SELECT ${first(workStream)} OR ${first(incidentStream)} AS waits` });
  return row?.waits === true;
}

/**
 * Those of `keys` of which one record has an entry under whose number the other names another instance, as after damage or a restore of a part. An
 * entry goes by its number from both records, so nobody can say which of the two is right, and neither may go.
 *
 * The numbers that the instance has in only one of the records are found from the indexes alone, and only those are looked up, of which there are none mostly. To look up
 * the copy of each entry would read a page of the disk for each: of an instance with 50,000 entries more than a statement has time for.
 */
export async function instancesWithForeignEntries(session: Pick<PostgresqlSession, "query">, keys: readonly string[]): Promise<ReadonlySet<string>> {
  if (keys.length === 0) return new Set();
  const numbersIn = (table: string) => `SELECT entry.ordinal FROM ${table} AS entry WHERE entry.hosting_process_instance_id = given.process_instance_id`;
  const isForeign = (own: string, other: string) => `EXISTS (
    SELECT 1 FROM (${numbersIn(own)} EXCEPT ${numbersIn(other)} OFFSET 0) AS alone
    CROSS JOIN LATERAL (SELECT copy.hosting_process_instance_id FROM ${other} AS copy WHERE copy.ordinal = alone.ordinal OFFSET 0) AS copy
    WHERE copy.hosting_process_instance_id <> given.process_instance_id
  )`;
  const { rows } = await session.query({
    text: `
      SELECT encode(given.process_instance_id, 'hex') AS key FROM unnest($1::bytea[]) AS given (process_instance_id)
      WHERE ${[workStream, incidentStream].flatMap(({ source, sink }) => [isForeign(source, sink), isForeign(sink, source)]).reduce((all, one) => `${all} OR ${one}`)}
    `,
    values: [keys.map((key) => Buffer.from(key, "hex"))],
  });
  return new Set(rows.map(({ key }) => key as string));
}

/** The entries of ended instances in both histories. Those about operators' actions refer to the actions, which go after them. */
export const historyRows = [deletedEntriesOf(workStream), deletedEntriesOf(incidentStream)] as const;
