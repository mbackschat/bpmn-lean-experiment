/** How the rows that a module stores of an ended instance are removed, a share at a time, so that one with very many holds up no other. */
import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";

/** How many rows of each instance one statement may take, and how many bytes. The first row of each goes whatever its size is. */
export type ClearingShare = Readonly<{ rows: number; bytes: number }>;

/** What went, and the instances of which something may be left in the tables. */
export type ClearedRows = Readonly<{ rows: number; bytes: number; unfinished: ReadonlySet<string> }>;

/** The rows of ended instances in `tables`. `keys` have the bytes of their identities in hexadecimal. */
export type InstanceRows = Readonly<{
  tables: readonly string[];
  clear: (session: Pick<PostgresqlSession, "query">, keys: readonly string[], share: ClearingShare) => Promise<ClearedRows>;
}>;

export type InstanceTable = Readonly<{
  name: string;
  /** The column with the instance, which an index of the table has to lead with. */
  instance: string;
  /** The columns that can be long. PostgreSQL tells how much of the disk each takes without reading it. */
  long?: readonly string[];
  /** The family whose recovery has the rows of the table as its items, and the column with the key of an item. What a lease says of one goes with it. */
  leases?: Readonly<{ family: string; itemKey: string }>;
  /** Which of the rows may go, by the row `stored`. Those that may not do not count as left. */
  only?: string;
}>;

/** The rows of one table. Every table that refers to it has to be cleared before, as a foreign key would refuse otherwise. */
export function rowsOfInstances({ name, instance, long = [], leases, only }: InstanceTable): InstanceRows {
  const size = long.map((column) => `COALESCE(pg_column_size(stored.${column}), 0)`);
  const text = `
    WITH found AS MATERIALIZED (
      SELECT given.process_instance_id, own.place, own.size, own.item_key,
        row_number() OVER own_rows <= $2::bigint AND sum(own.size) OVER own_rows - own.size < $3::bigint AS goes
      FROM unnest($1::bytea[]) AS given (process_instance_id) CROSS JOIN LATERAL (
        SELECT stored.ctid AS place, (${["0", ...size].reduce((all, one) => `${all} + ${one}`)})::bigint AS size, ${leases === undefined ? "NULL::bytea" : `stored.${leases.itemKey}`} AS item_key
        FROM bpmn_platform.${name} AS stored WHERE stored.${instance} = given.process_instance_id ${only === undefined ? "" : `AND ${only}`}
        LIMIT $2::bigint + 1
      ) AS own
      WINDOW own_rows AS (PARTITION BY given.process_instance_id ORDER BY own.place)
    )${leases === undefined ? "" : `, released AS (
      DELETE FROM bpmn_platform.recovery_leases WHERE family = '${leases.family}' AND item_key = ANY (ARRAY(SELECT item_key FROM found WHERE goes))
    )`}, gone AS (
      DELETE FROM bpmn_platform.${name} WHERE ctid = ANY (ARRAY(SELECT place FROM found WHERE goes)) RETURNING 1
    )
    SELECT encode(process_instance_id, 'hex') AS key, count(*) FILTER (WHERE goes)::integer AS rows, COALESCE(sum(size) FILTER (WHERE goes), 0)::text AS bytes,
      bool_or(NOT goes) AS is_more, (SELECT count(*) FROM gone)::integer AS gone
    FROM found GROUP BY process_instance_id
  `;
  return {
    tables: [name],
    clear: async (session, keys, share) => {
      const { rows: found } = await session.query({ text, values: [keys.map((key) => Buffer.from(key, "hex")), share.rows, share.bytes] });
      const picked = found.reduce((all, row) => all + Number(row.rows), 0);
      const gone = Number(found[0]?.gone ?? 0);
      // A row that somebody wrote anew meanwhile stands in another place, and is found there the next time.
      const isWhole = gone === picked;
      return {
        rows: gone, bytes: found.reduce((all, row) => all + Number(row.bytes), 0),
        unfinished: new Set(found.filter((row) => !isWhole || row.is_more === true).map(({ key }) => key as string)),
      };
    },
  };
}

/**
 * Whether an entry of the action history about `instance` waits to be copied from its first record, `outbox`. They are copied in the order of their numbers, so the last one
 * tells it for all, and no other of an instance with very many is read.
 */
export function lastEntryWaitsSql(outbox: string, instance: string): string {
  return `COALESCE((
    SELECT NOT entry.delivered FROM ${outbox} AS entry WHERE entry.hosting_process_instance_id = ${instance} ORDER BY entry.hosting_process_instance_id DESC, entry.ordinal DESC LIMIT 1
  ), false)`;
}

/** Removes what leases say of items that go, under the keys that their families have. */
export async function dropLeases(session: Pick<PostgresqlSession, "query">, items: readonly Readonly<{ family: string; itemKey: Uint8Array }>[]): Promise<void> {
  if (items.length === 0) return;
  await session.query({
    text: `
      DELETE FROM bpmn_platform.recovery_leases AS lease USING unnest($1::text[], $2::bytea[]) AS given (family, item_key)
      WHERE lease.family = given.family AND lease.item_key = given.item_key
    `,
    values: [items.map(({ family }) => family), items.map(({ itemKey }) => Buffer.from(itemKey))],
  });
}

/**
 * Whether the start of an instance says that the instance was deleted, in the transaction of `session`, until whose end nobody can decide that. Whoever
 * registers an instance asks this first: a server that hung until the data was cleared would else write it anew as one that runs. The deletion takes
 * this row before the two that count the registrations, so asking later could make both wait for each other.
 */
export async function isInstanceDeleted(session: Pick<PostgresqlSession, "query">, processInstanceId: string): Promise<boolean> {
  const { rows: [start] } = await session.query({
    text: "SELECT state FROM bpmn_platform.confirmed_process_instances WHERE process_instance_id = $1 FOR SHARE",
    values: [Buffer.from(processInstanceId, "utf8")],
  });
  return start?.state === "deleted";
}

/** What is stored of the readings of an instance, whose parts go with their row. */
export const readingRows: InstanceRows = { ...rowsOfInstances({ name: "instance_readings", instance: "process_instance_id" }), tables: [
  "instance_readings", "operate_instance_readings", "operate_open_incidents", "work_instance_readings", "work_open_tasks",
] };
