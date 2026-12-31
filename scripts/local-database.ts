/**
 * What `psql` is for the shared database, for a file of the local mode: runs the statements of its input one after the other. It needs
 * nothing but the Node of the quick start, since not every computer has `sqlite3`.
 *
 * Usage, from the backup guide: `node scripts/local-database.ts <file> < <statements>`, or without `<` with the statements pasted.
 */
import { existsSync } from "node:fs";
import { DatabaseSync } from "node:sqlite";
import type { StatementSync } from "node:sqlite";
import { text } from "node:stream/consumers";

/**
 * Runs `statements` on the database in `file`, writes what each one answers, and returns whether none failed. As `psql`, it goes on
 * after one that the database refuses. It stops at one that is no statement, since nothing tells for sure where the next one begins.
 */
function runStatements(file: string, statements: string, write: (line: string) => void): boolean {
  // Opening it would make an empty database under a mistyped name.
  if (!existsSync(file)) throw new Error(`there is no file ${file}`);
  const database = new DatabaseSync(file);
  let isWhole = true;
  try {
    for (let rest = statements; ;) {
      const statement = nextOf(database, rest);
      if (statement === null) break;
      rest = rest.slice(statement.sourceSQL.length);
      try {
        write(answer(statement));
      } catch (error: unknown) {
        isWhole = false;
        write(`error: ${error instanceof Error ? error.message : String(error)}\n${statement.sourceSQL.trim()}`);
      }
    }
    if (database.isTransaction) throw new Error("a transaction was begun and not ended, so nothing of it is kept");
  } finally {
    database.close();
  }
  return isWhole;
}

/** The statement at the beginning of `rest`, or `null` where only spaces and comments are left. */
function nextOf(database: DatabaseSync, rest: string): StatementSync | null {
  try {
    return database.prepare(rest);
  } catch (error: unknown) {
    if (error instanceof Error && "code" in error && error.code === "ERR_INVALID_ARG_VALUE") return null;
    throw error;
  }
}

/** The rows one below the other, each value on a line of its own as with `psql --expanded`, or the word of the statement and how many rows it changed. */
function answer(statement: StatementSync): string {
  const columns = statement.columns().map(({ name }) => name);
  if (columns.length === 0) {
    const word = /^\w+/u.exec(statement.sourceSQL.trim())?.[0].toUpperCase() ?? "";
    const { changes } = statement.run();
    return ["INSERT", "UPDATE", "DELETE"].includes(word) ? `${word} ${String(changes)}` : word;
  }
  statement.setReadBigInts(true);
  const width = Math.max(...columns.map((name) => name.length));
  const rows = statement.all().map((row, index) =>
    [`-[ RECORD ${String(index + 1)} ]-`, ...columns.map((name) => `${name.padEnd(width)} | ${shown(row[name])}`)].join("\n"));
  return rows.length === 0 ? "(0 rows)" : rows.join("\n");
}

function shown(value: unknown): string {
  return value === null || value === undefined ? "" : value instanceof Uint8Array ? Buffer.from(value).toString("hex") : String(value);
}

try {
  const [file, ...others] = process.argv.slice(2);
  if (file === undefined || others.length > 0) throw new Error("usage: node scripts/local-database.ts <file> < <statements>");
  if (process.stdin.isTTY) process.stderr.write("Paste the statements, then press Enter and Ctrl-D.\n");
  process.exitCode = runStatements(file, await text(process.stdin), (line) => { process.stdout.write(`${line}\n`); }) ? 0 : 1;
} catch (error: unknown) {
  process.stderr.write(`error: ${error instanceof Error ? error.message : String(error)}\n`);
  process.exitCode = 1;
}
