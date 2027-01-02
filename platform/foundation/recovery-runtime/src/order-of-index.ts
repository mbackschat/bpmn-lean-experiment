import type { PostgresqlQuery, PostgresqlQueryResult, PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

/**
 * Runs `query` while PostgreSQL may not sort, so that rows that it wants in the order of an index come from that index and end at the limit. It weighs a
 * plan with a step that is switched off only where there is none without (`disabled_nodes`, PostgreSQL 18), whatever it believes of the tables. Left to
 * choose, it compares costs, and where it expects one row all ways cost about the same: it read and sorted all readings by two other indexes, for
 * the first one of them (run 53308675347). So the order has to name all columns of the index, or another index gives the beginning of it, too.
 * Where a connection keeps its plans, the one of `query` is made here as well, as long as nobody sends the same text in another way.
 */
export async function inOrderOfIndex(runtime: Pick<PostgresqlRuntime, "transaction">, query: PostgresqlQuery): Promise<PostgresqlQueryResult<PostgresqlRow>> {
  return await runtime.transaction(async (session) => {
    // For this transaction alone: the connection serves others afterwards.
    await session.query({ text: "SELECT set_config('enable_sort', 'off', true), set_config('enable_incremental_sort', 'off', true)" });
    return await session.query(query);
  });
}
