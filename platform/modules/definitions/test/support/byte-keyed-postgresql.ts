/**
 * The three lifecycles PostgreSQL stores for Definitions and the leases of their recovery, in memory: rows are keyed by the exact bytes of their
 * identities, as `bytea` compares them, so the real repositories and recovery steps run over their own SQL and codecs.
 */
import type { PostgresqlQuery, PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

const primaryKeys: Readonly<Record<string, readonly string[]>> = {
  message_start_publications: ["publication_id"],
  definition_schedules: ["process_id", "version", "schedule_id"],
  confirmed_process_instances: ["process_instance_id"],
  recovery_leases: ["family", "item_key"],
};

const literals: Readonly<Record<string, unknown>> = {
  NULL: null, false: false, true: true, "'reserved'": "reserved", "'creating'": "creating", "'confirmed'": "confirmed",
};

export class ByteKeyedPostgresql {
  readonly #tables = new Map<string, Map<string, Record<string, unknown>>>();
  /** What a query about one row answers instead, as a store that confuses two identities does. */
  misdirect: ((row: PostgresqlRow) => PostgresqlRow) | null = null;
  /** The statements that wrote. */
  readonly writes: string[] = [];

  readonly runtime = {
    query: async (query: PostgresqlQuery) => this.#answer(query),
    transaction: async (run: (session: unknown) => Promise<unknown>) => await run(this.runtime),
  } as unknown as PostgresqlRuntime;

  rows(table: string): ReadonlyArray<Record<string, unknown>> {
    return [...this.#table(table).values()];
  }

  /** Takes all rows out of a table, as a module does whose statements are not asked here. */
  empty(table: string): void {
    this.#table(table).clear();
  }

  #table(name: string): Map<string, Record<string, unknown>> {
    if (primaryKeys[name] === undefined) throw new Error(`unexpected table ${name}`);
    const table = this.#tables.get(name) ?? new Map<string, Record<string, unknown>>();
    this.#tables.set(name, table);
    return table;
  }

  #answer({ text, values = [] }: PostgresqlQuery) {
    const [, name = ""] = /(?:INTO|UPDATE|FROM) bpmn_platform\.(\w+)/u.exec(text) ?? [];
    const table = this.#table(name);
    const value = (term: string) => {
      const parameter = /^\$(\d+)$/u.exec(term);
      if (parameter !== null) return values[Number(parameter[1]) - 1];
      const compared = /^\(\$(\d+) = '(\w+)'\)$/u.exec(term);
      if (compared !== null) return values[Number(compared[1]) - 1] === compared[2];
      if (!(term in literals)) throw new Error(`unexpected SQL term ${term}`);
      return literals[term];
    };
    const insert = /INSERT INTO \S+ \(([^)]*)\) VALUES \(([^)]*)\)/u.exec(text);
    if (insert !== null) {
      const terms = split(insert[2]);
      const row = Object.fromEntries(split(insert[1]).map((column, index) => [column, value(terms[index] ?? "")]));
      const key = JSON.stringify(primaryKeys[name]!.map((column) => comparable(row[column])));
      if (table.has(key)) return { rowCount: 0, rows: [] };
      this.writes.push(text);
      table.set(key, row);
      return this.#returned([row]);
    }
    const [, where = ""] = /WHERE ([\s\S]*?)(?:RETURNING|FOR UPDATE|ORDER BY|$)/u.exec(text) ?? [];
    const conditions = [...where.matchAll(/(\w+) = \$(\d+)/gu)];
    const found = [...table.values()].filter((row) => conditions.every(([, column = "", index]) =>
      comparable(row[column]) === comparable(values[Number(index) - 1])));
    const set = /UPDATE \S+\s+SET ([\s\S]*?)\s+WHERE/u.exec(text);
    if (set !== null) {
      this.writes.push(text);
      for (const row of found) {
        for (const [, column = "", term = ""] of (set[1] ?? "").matchAll(/(\w+) = (\$\d+|\(\$\d+ = '\w+'\)|'\w+'|true|false)/gu)) row[column] = value(term);
      }
    }
    if (text.startsWith("DELETE")) {
      this.writes.push(text);
      for (const [key, row] of table) if (found.includes(row)) table.delete(key);
    }
    return this.#returned(found);
  }

  #returned(rows: ReadonlyArray<PostgresqlRow>) {
    const answered = rows.map((row) => ({ ...this.misdirect?.(row) ?? row }));
    return { rowCount: answered.length, rows: answered };
  }
}

const split = (list = "") => list.split(",").map((term) => term.trim());

const comparable = (value: unknown) =>
  value instanceof Uint8Array ? Buffer.from(value).toString("hex") : `${typeof value}:${String(value)}`;
