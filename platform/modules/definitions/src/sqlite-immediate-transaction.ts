import type { DatabaseSync } from "node:sqlite";

/** Runs `write` holding the database's only write lock from the start, so that no other process changes what it reads first. */
export function immediately<Result>(database: DatabaseSync, write: () => Result): Result {
  database.exec("BEGIN IMMEDIATE");
  try {
    const result = write();
    database.exec("COMMIT");
    return result;
  } catch (error: unknown) {
    if (database.isTransaction) database.exec("ROLLBACK");
    throw error;
  }
}
