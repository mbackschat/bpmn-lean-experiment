/**
 * Of the trial alone: a statement as PostgreSQL carries it out with the one plan for all values, which it may take from the sixth call on where a connection keeps the
 * plan. `PREPARE` and `EXECUTE` take no values beside their text, so these are written into it.
 */
import type { PostgresqlQuery, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";

const inQuotes = (text: string): string => `${text.includes("\\") ? " E" : ""}'${text.replaceAll("\\", "\\\\").replaceAll("'", "''")}'`;
const textOf = (value: unknown): string => value instanceof Uint8Array ? `\\x${Buffer.from(value).toString("hex")}` : String(value);
const elementOf = (value: unknown): string => value === null || value === undefined ? "NULL" : `"${textOf(value).replaceAll("\\", "\\\\").replaceAll("\"", "\\\"")}"`;

/** A value as PostgreSQL reads it where it knows the type. */
export function literalOf(value: unknown): string {
  if (value === null || value === undefined) return "NULL";
  return inQuotes(Array.isArray(value) ? `{${value.map(elementOf).join()}}` : textOf(value));
}

/** Explains `query` with the plan for all values, and returns what `EXPLAIN` tells. The caller's transaction keeps nothing of it. */
export async function explainGenerally(session: Pick<PostgresqlSession, "query">, options: string, { text, values = [] }: PostgresqlQuery): Promise<unknown> {
  await session.query({ text: "SAVEPOINT generally" });
  try {
    await session.query({ text: "SET LOCAL plan_cache_mode = force_generic_plan" });
    await session.query({ text: `PREPARE trial_general_plan AS ${text}` });
    const { rows: [row] } = await session.query({ text: `EXPLAIN (${options}, FORMAT JSON) EXECUTE trial_general_plan${values.length === 0 ? "" : `(${values.map(literalOf).join()})`}` });
    return (row as { "QUERY PLAN": [unknown] })["QUERY PLAN"][0];
  } finally {
    await session.query({ text: "ROLLBACK TO SAVEPOINT generally" });
    // What is prepared stays beyond the transaction that prepared it.
    await session.query({ text: "DEALLOCATE ALL" });
  }
}
