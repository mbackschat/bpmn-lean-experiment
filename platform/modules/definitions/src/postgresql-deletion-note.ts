import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";

const starts = "bpmn_platform.confirmed_process_instances";

/**
 * Leaves the note of each instance in the row of its start, with how many days its version keeps an ended one, and answers the keys of those that
 * have it now. `key` has the bytes of an identity in hexadecimal. A start that is not confirmed and told to both lists, or that another
 * transaction holds, gets none, and its instance must not be deleted: a repeat of that start would begin a second one.
 */
export async function noteDeletions(session: Pick<PostgresqlSession, "query">, instances: readonly Readonly<{ key: string; days: number }>[]): Promise<ReadonlySet<string>> {
  const { rows } = await session.query({
    text: `
      WITH given AS MATERIALIZED (
        SELECT * FROM unnest($1::bytea[], $2::integer[]) AS listed (process_instance_id, days)
      ), ready AS MATERIALIZED (
        SELECT process_instance_id FROM ${starts}
        WHERE process_instance_id = ANY($1::bytea[]) AND state = 'confirmed' AND NOT operate_pending AND NOT work_pending
        FOR UPDATE SKIP LOCKED
      )
      UPDATE ${starts} AS start
      SET state = 'deleted', deleted_at_epoch_ms = floor(extract(epoch FROM statement_timestamp()) * 1000)::bigint, deleted_after_days = given.days
      FROM given JOIN ready USING (process_instance_id)
      WHERE start.process_instance_id = given.process_instance_id
      RETURNING encode(start.process_instance_id, 'hex') AS key
    `,
    values: [instances.map(({ key }) => Buffer.from(key, "hex")), instances.map(({ days }) => days)],
  });
  return new Set(rows.map(({ key }) => key as string));
}
