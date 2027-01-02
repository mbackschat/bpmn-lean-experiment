import type {
  PostgresqlRuntime,
  PostgresqlSession,
} from "@bpmn-lean/platform-postgresql-runtime";

import { LeaseMutationResult } from "./recovery-contracts.js";
import type { RecoveryHandlerContext } from "./recovery-contracts.js";

/** The part of a runtime that a repository needs to read and to write. */
export type RecoveryDatabase = Pick<PostgresqlRuntime, "query" | "transaction">;

/** Another worker owns the item now, so nothing of this attempt was written. */
export class RecoveryLeaseLostError extends Error {
  constructor() {
    super("the recovery lease was lost before this write");
    this.name = "RecoveryLeaseLostError";
  }
}

/**
 * The database a repository uses inside one recovery attempt: every transaction first proves the attempt's lease and
 * holds it to the commit, so a module's ordinary transitions serve its recovery too. `query` stays unfenced and is for
 * reads alone.
 */
export function leaseFencedDatabase(
  database: Pick<PostgresqlSession, "query">,
  context: Pick<RecoveryHandlerContext, "applyWhileOwned">,
): RecoveryDatabase {
  return {
    query: database.query.bind(database),
    transaction: async <Result>(run: (session: PostgresqlSession) => Promise<Result>): Promise<Result> => {
      let written: Readonly<{ result: Result }> | undefined;
      const mutation = await context.applyWhileOwned(async (session) => {
        written = { result: await run(session) };
      });
      if (mutation !== LeaseMutationResult.Applied || written === undefined) throw new RecoveryLeaseLostError();
      return written.result;
    },
  };
}
