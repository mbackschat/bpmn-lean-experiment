/** A runtime that tells of each statement before it sends it, also of those in transactions. */
import type { PostgresqlQuery, PostgresqlRow, PostgresqlRuntime, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";

/** `runtime` that waits for `before` ahead of each statement. `settings` are the ones that its transaction made before, as statements, and `within` is the session of that transaction, `null` for a statement alone. */
export function runtimeAfter(runtime: PostgresqlRuntime, before: (query: PostgresqlQuery, settings: readonly string[], within: PostgresqlSession | null) => Promise<void> | void): PostgresqlRuntime {
  const over = (session: PostgresqlSession, settings: string[], isWithin = true): PostgresqlSession => ({
    query: async <Row extends PostgresqlRow>(query: PostgresqlQuery) => {
      if (query.text.startsWith("SELECT set_config(")) settings.push(query.text);
      else await before(query, settings, isWithin ? session : null);
      return await session.query<Row>(query);
    },
  });
  return {
    ...over(runtime, [], false),
    transaction: async (run) => await runtime.transaction(async (session) => await run(over(session, []))),
    withDedicatedSession: async (run) => await runtime.withDedicatedSession(async (session) => await run(over(session, []))),
    databaseClockEpochMs: async () => await runtime.databaseClockEpochMs(),
    close: async () => { await runtime.close(); },
  };
}

/** `runtime` with the statements that were sent through it. */
export function listened(runtime: PostgresqlRuntime): Readonly<{ over: PostgresqlRuntime; sent: PostgresqlQuery[] }> {
  const sent: PostgresqlQuery[] = [];
  return { sent, over: runtimeAfter(runtime, (query) => { sent.push(query); }) };
}
