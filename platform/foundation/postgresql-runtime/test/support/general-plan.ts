/**
 * A statement as PostgreSQL carries it out with the one plan for all values, which it may take from the sixth call on where a connection keeps its
 * plans (`keepsPlans`). `PREPARE` and `EXECUTE` take no values beside their text, so these are written into it.
 */
import type { PostgresqlQuery, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";

/** For which values PostgreSQL plans a statement: each time for its own, or once for all there may be. */
export const plannedFor = { ownValues: "a plan for its values", allValues: "the one plan for all values" } as const;
export type PlannedFor = typeof plannedFor[keyof typeof plannedFor];
/** The plans that a connection which keeps its plans may take for `query`. */
export const waysToPlan = ({ plannedAnew }: Pick<PostgresqlQuery, "plannedAnew"> = {}): readonly PlannedFor[] => plannedAnew === true ? [plannedFor.ownValues] : [plannedFor.ownValues, plannedFor.allValues];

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
    await session.query({ text: `PREPARE general_plan AS ${text}` });
    const { rows: [row] } = await session.query({ text: `EXPLAIN (${options}, FORMAT JSON) EXECUTE general_plan${values.length === 0 ? "" : `(${values.map(literalOf).join()})`}` });
    return (row as { "QUERY PLAN": [unknown] })["QUERY PLAN"][0];
  } finally {
    await session.query({ text: "ROLLBACK TO SAVEPOINT generally" });
    // What is prepared stays beyond the transaction that prepared it.
    await session.query({ text: "DEALLOCATE ALL" });
  }
}

/** Explains `query` in the caller's transaction with the plan of this kind, and returns what `EXPLAIN` tells. */
export async function explainFor(way: PlannedFor, session: Pick<PostgresqlSession, "query">, options: string, query: PostgresqlQuery): Promise<unknown> {
  if (way === plannedFor.allValues) return await explainGenerally(session, options, query);
  const { rows: [row] } = await session.query({ text: `EXPLAIN (${options}, FORMAT JSON) ${query.text}`, values: query.values ?? [] });
  return (row as { "QUERY PLAN": [unknown] })["QUERY PLAN"][0];
}
