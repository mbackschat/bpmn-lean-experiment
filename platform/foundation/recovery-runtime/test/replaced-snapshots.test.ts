import assert from "node:assert/strict";
import { DatabaseSync } from "node:sqlite";
import type { SQLInputValue } from "node:sqlite";
import { test } from "node:test";

import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { deleteReplacedSnapshots, replacedSnapshotsPending } from "@bpmn-lean/platform-recovery-runtime";

const tables = { control: "control", generations: "generations", items: "items", contents: "contents" };

test("portion by portion everything older than the complete snapshot goes, and nothing else", async () => {
  const { database, session, counts, pending } = open();
  for (const generation of [1, 2, 3, 4]) insertSnapshot(database, generation);
  complete(database, 3);
  const used = () => counts().filter(({ generation }) => generation >= 3);
  const whole = used();

  const portions = [];
  while (pending()) {
    const before = total(counts());
    portions.push(await deleteReplacedSnapshots(session, tables, 4));
    assert.equal(before - total(counts()), portions.at(-1), "the number told is what went");
    assert.deepEqual(used(), whole, "the complete snapshot and the one being built stay whole");
  }
  // Six contents, six items and two snapshots: no portion goes on to a second table, so that it stays one large delete.
  assert.deepEqual(portions, [4, 2, 4, 2, 2]);
  assert.deepEqual(counts().map(({ generation }) => generation), [3, 4]);
  assert.equal(await deleteReplacedSnapshots(session, tables, 4), 0);
});

test("without a complete snapshot nothing is replaced", async () => {
  const { database, session, counts, pending } = open();
  insertSnapshot(database, 1);
  assert.equal(pending(), false);
  assert.equal(await deleteReplacedSnapshots(session, tables), 0);
  assert.equal(counts().length, 1);
});

/** SQLite runs the module's own statements over tables with the same foreign keys. Its row address has another name, and it has neither arrays nor row locks. */
function open() {
  const database = new DatabaseSync(":memory:");
  database.exec(`
    CREATE TABLE generations (generation INTEGER PRIMARY KEY);
    CREATE TABLE control (singleton INTEGER PRIMARY KEY, completed_generation INTEGER REFERENCES generations (generation));
    CREATE TABLE items (generation INTEGER REFERENCES generations (generation), item INTEGER, PRIMARY KEY (generation, item));
    CREATE TABLE contents (
      generation INTEGER, item INTEGER, content INTEGER, FOREIGN KEY (generation, item) REFERENCES items (generation, item)
    );
    INSERT INTO control VALUES (1, NULL);
  `);
  const session = {
    query: async ({ text, values = [] }: { text: string; values?: readonly SQLInputValue[] }) => {
      const statement = database.prepare(text.replaceAll("ctid", "rowid").replace("FOR UPDATE", "").replace(/= ANY \(ARRAY\(([^)]*)\)\)/u, "IN ($1)"));
      const parameters = Object.fromEntries(values.map((value, index) => [`$${String(index + 1)}`, value]));
      if (text.trimStart().startsWith("SELECT")) return { rows: statement.all(parameters), rowCount: null };
      return { rows: [], rowCount: Number(statement.run(parameters).changes) };
    },
  } as unknown as PostgresqlSession;
  return {
    database,
    session,
    counts: () => database.prepare(`
      SELECT generation, (SELECT count(*) FROM items WHERE items.generation = generations.generation) AS items,
        (SELECT count(*) FROM contents WHERE contents.generation = generations.generation) AS contents
      FROM generations ORDER BY generation
    `).all().map((row) => ({ generation: Number(row.generation), items: Number(row.items), contents: Number(row.contents) })),
    pending: () => database.prepare(replacedSnapshotsPending(tables)).get() !== undefined,
  };
}

/** One snapshot of three items, of which the last has two contents and the others one or none: seven rows with its own. */
function insertSnapshot(database: DatabaseSync, generation: number): void {
  database.prepare("INSERT INTO generations VALUES (?)").run(generation);
  for (const item of [0, 1, 2]) {
    database.prepare("INSERT INTO items VALUES (?, ?)").run(generation, item);
    for (let content = 0; content < item; content += 1) database.prepare("INSERT INTO contents VALUES (?, ?, ?)").run(generation, item, content);
  }
}

function complete(database: DatabaseSync, generation: number): void {
  database.prepare("UPDATE control SET completed_generation = ?").run(generation);
}

function total(counts: readonly Readonly<{ items: number; contents: number }>[]): number {
  return counts.reduce((sum, { items, contents }) => sum + 1 + items + contents, 0);
}
