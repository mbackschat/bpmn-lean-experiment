/** What a failing disk does to a file of the local mode, which no statement of SQLite's can: it keeps a table and its indexes alike. */
import assert from "node:assert/strict";
import { readFileSync, writeFileSync } from "node:fs";
import { DatabaseSync } from "node:sqlite";

/** The places of `file` that keep the value: the row, or each index of the table that has the column. */
export type ChangedPlace = "index" | "table";

const integerSizes = [0, 1, 2, 3, 4, 6, 8, 8, 0, 0];

/** Changes the first byte that `column` has in the one row of `table` that `where` finds. With the `byte` that stands here a text is then none of any text, and a small number is -1. */
export function changeFirstByte(file: string, { table, column, where }: Readonly<{ table: string; column: string; where: string }>, places: readonly ChangedPlace[], byte = 0xff): void {
  const database = new DatabaseSync(file);
  const [found, ...others] = database.prepare(`SELECT rowid FROM ${table} WHERE ${where}`).all();
  assert.ok(found !== undefined && others.length === 0, `one row of ${table} where ${where}`);
  const size = database.prepare("PRAGMA page_size").get()!.page_size as number;
  const pages = places.flatMap((place) => database.prepare("SELECT name, rootpage FROM sqlite_schema WHERE tbl_name = ? AND type = ?").all(table, place).flatMap(({ name, rootpage }) => {
    const at = database.prepare(place === "table" ? "SELECT cid AS at FROM pragma_table_info(?) WHERE name = ?" : "SELECT seqno AS at FROM pragma_index_info(?) WHERE name = ?")
      .get(name!, column)?.at;
    return at === undefined ? [] : [{ place, page: rootpage as number, at: at as number }];
  }));
  database.close();
  assert.deepEqual([...new Set(pages.map(({ place }) => place))], places, `${column} stands there`);

  const wanted = found.rowid;
  const bytes = readFileSync(file);
  for (const { place, page, at } of pages) {
    const start = (page - 1) * size;
    assert.deepEqual([bytes[18], bytes[start]], [1, place === "table" ? 0x0d : 0x0a], "no log beside the file, and all entries on the one page");
    const [value, ...more] = Array.from({ length: bytes.readUInt16BE(start + 3) }, (_, cell) => valuesOf(bytes, start + bytes.readUInt16BE(start + 8 + 2 * cell), place))
      .filter(({ rowid }) => rowid === wanted).map(({ values }) => values[at]!);
    assert.ok(value !== undefined && more.length === 0 && value.length > 0, `${column} has a byte of its own in the ${place}`);
    bytes[value.from] = byte;
  }
  // Tells the connections that are open that the file is another one.
  bytes.writeUInt32BE(bytes.readUInt32BE(24) + 1, 24);
  writeFileSync(file, bytes);
}

/** Where the values of one entry stand, as https://www.sqlite.org/fileformat2.html#record_format says. An index has the number of its row as the last one. */
function valuesOf(bytes: Buffer, cell: number, place: ChangedPlace): Readonly<{ rowid: number; values: readonly Readonly<{ from: number; length: number }>[] }> {
  let next = cell;
  const number = (): number => {
    for (let value = 0; ; ) {
      const byte = bytes[next++]!;
      value = value * 128 + (byte & 0x7f);
      if (byte < 0x80) return value;
    }
  };
  number();
  const ownRowid = place === "table" ? number() : null;
  const header = next;
  const end = header + number();
  let from = end;
  const values: { from: number; length: number; type: number }[] = [];
  while (next < end) {
    const type = number();
    const length = type < 12 ? integerSizes[type]! : Math.floor((type - 12) / 2);
    values.push({ from, length, type });
    from += length;
  }
  const last = values.at(-1)!;
  return { values, rowid: ownRowid ?? (last.length === 0 ? last.type - 8 : bytes.readIntBE(last.from, last.length)) };
}
