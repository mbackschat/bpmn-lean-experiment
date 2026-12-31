import type { SQLInputValue, SQLOutputValue, StatementSync } from "node:sqlite";

/**
 * The rows of `statement` with each integer as a number, or as a `bigint` where no number holds it: SQLite's driver fails the reading of
 * every row for one such integer, and a decoder refuses its own row alone.
 */
export function exactRows(statement: StatementSync, ...values: readonly SQLInputValue[]): readonly Record<string, SQLOutputValue>[] {
  return [...iterateExactRows(statement, ...values)];
}

/** `exactRows` for a reader that may stop before the last row. */
export function* iterateExactRows(statement: StatementSync, ...values: readonly SQLInputValue[]): Generator<Record<string, SQLOutputValue>, void, undefined> {
  statement.setReadBigInts(true);
  for (const row of statement.iterate(...values)) {
    yield Object.fromEntries(Object.entries(row).map(([name, value]) => [name, typeof value === "bigint" && Number.isSafeInteger(Number(value)) ? Number(value) : value]));
  }
}
