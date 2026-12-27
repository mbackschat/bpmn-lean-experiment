import { decodeExactText } from "@bpmn-lean/platform-postgresql-runtime/exact-text";

/**
 * `row` with the texts of `columns` decoded exactly; its SQLite query selects each of them as `CAST(column AS BLOB)`, and
 * a NULL stays one. Read as text, SQLite answers a replacement character for each byte that is no UTF-8, so that a damaged
 * identity would name no row, or another one, and nobody would be told. Here such a text throws a `TypeError`.
 */
export function withExactTexts<Row extends Readonly<Record<string, unknown>>>(row: Row, ...columns: readonly (keyof Row & string)[]): Row {
  return { ...row, ...Object.fromEntries(columns.map((column) => [column, exactText(row[column], column)])) };
}

function exactText(bytes: unknown, column: string): string | null {
  if (bytes === null) return null;
  if (!(bytes instanceof Uint8Array)) throw new TypeError(`stored ${column} was not read as bytes`);
  return decodeExactText(bytes);
}
