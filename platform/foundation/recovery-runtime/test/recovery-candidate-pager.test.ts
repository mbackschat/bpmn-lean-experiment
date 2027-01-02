import assert from "node:assert/strict";
import { DatabaseSync } from "node:sqlite";
import type { SQLInputValue } from "node:sqlite";
import { test } from "node:test";

import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { columnKey, isUnrecoverableKey, recoveryBounds, RecoveryCandidatePager } from "@bpmn-lean/platform-recovery-runtime";
import type {
  RecoveryCandidatePage,
  RecoveryCandidatePopulation,
  RecoveryLoopOptions,
} from "@bpmn-lean/platform-recovery-runtime";

const items: RecoveryCandidatePopulation = {
  family: "test.items",
  text: "SELECT id FROM items WHERE state = 'open'",
  key: columnKey("id"),
};

test("a page smaller than the population reaches every member in turn", async () => {
  const { database, session } = open();
  for (const id of ["a", "b", "c", "d", "e"]) insertItem(database, id);
  const pager = new RecoveryCandidatePager();

  const pages = [];
  for (let round = 0; round < 5; round += 1) pages.push(texts(await pager.page(session, items, 2)));
  assert.deepEqual(pages, [["a", "b"], ["c", "d"], ["a", "e"], ["b", "c"], ["d", "e"]]);
});

test("a page holds each member once and follows a population that changes", async () => {
  const { database, session } = open();
  for (const id of ["b", "c", "d"]) insertItem(database, id);
  const pager = new RecoveryCandidatePager();

  assert.deepEqual(texts(await pager.page(session, items, 2)), ["b", "c"]);
  database.exec("UPDATE items SET state = 'closed' WHERE id IN (CAST('c' AS BLOB), CAST('d' AS BLOB))");
  insertItem(database, "a");
  assert.deepEqual(texts(await pager.page(session, items, 10)), ["a", "b"]);
  database.exec("UPDATE items SET state = 'closed'");
  assert.deepEqual(await pager.page(session, items, 10), []);
  insertItem(database, "e");
  assert.deepEqual(texts(await pager.page(session, items, 10)), ["e"]);
});

test("a page says that its population holds members back while one of its own members stands for them", async () => {
  const { database, session } = open();
  for (const id of ["a", "b", "c", "d"]) insertItem(database, id);
  const pager = new RecoveryCandidatePager();
  const held = { ...items, text: "SELECT id, id = CAST('d' AS BLOB) AS holds_back FROM items WHERE state = 'open'", holdsBack: "holds_back" };

  const pages = [];
  for (let round = 0; round < 4; round += 1) pages.push(await pager.page(session, held, 2));
  assert.deepEqual(pages.map((page) => [texts(page), page.holdsBack === true]), [[["a", "b"], false], [["c", "d"], true], [["a", "b"], false], [["c", "d"], true]]);
  assert.equal((await pager.page(session, items, 2)).holdsBack, undefined, "a population that does not say so holds none back");
});

test("a key of several columns is walked in the order of the columns", async () => {
  const { database, session } = open();
  database.exec("CREATE TABLE schedules (process BLOB, version INTEGER, id BLOB)");
  const insert = database.prepare("INSERT INTO schedules VALUES (?, ?, ?)");
  for (const [process, version, id] of [["p", 1, "b"], ["p", 2, "a"], ["p", 10, "a"], ["q", 1, "a"]] as const) {
    insert.run(Buffer.from(process), version, Buffer.from(id));
  }
  const pager = new RecoveryCandidatePager();
  const population: RecoveryCandidatePopulation = {
    family: "test.schedules",
    text: "SELECT process, version, id FROM schedules",
    key: { columns: "process, version, id", place: "$2, $3, $4", of: (row) => [row.process, row.version, row.id] },
    itemKey: (row) => Buffer.from(`${text(row.process)}/${row.version}/${text(row.id)}`),
  };

  const pages = [];
  for (let round = 0; round < 3; round += 1) pages.push(texts(await pager.page(session, population, 3)));
  assert.deepEqual(pages, [
    ["p/1/b", "p/2/a", "p/10/a"],
    ["p/1/b", "p/2/a", "q/1/a"],
    ["p/1/b", "p/10/a", "q/1/a"],
  ]);
});

test("where hardly a member is wanted, each call sees so many of them alone, and the wanted ones come with the turn through all", async () => {
  const { database, session } = open();
  for (const id of ["a", "b", "c", "d", "e"]) insertItem(database, id);
  const seen: string[] = [];
  database.function("is_wanted", (id) => { seen.push(text(id)); return ["b", "e"].includes(text(id)) ? 1 : null; });
  const pager = new RecoveryCandidatePager();
  const call = async () => {
    seen.length = 0;
    return [texts(await pager.walk(session, items, "is_wanted(member.id)", 2)), seen.toSorted()];
  };

  const turn = [[["b"], ["a", "b"]], [[], ["c", "d"]], [["e"], ["e"]]];
  for (const expected of [...turn, ...turn]) assert.deepEqual(await call(), expected);
  insertItem(database, "aa");
  assert.deepEqual(await call(), [[], ["a", "aa"]]);
  database.exec("DELETE FROM items WHERE id > CAST('aa' AS BLOB)");
  assert.deepEqual(await call(), [[], []], "nothing is left behind the last one");
  assert.deepEqual(await call(), [[], ["a", "aa"]], "it begins again");
});

test("each family keeps its own place, and a singleton has none", async () => {
  const { database, session } = open();
  for (const id of ["a", "b"]) insertItem(database, id);
  const pager = new RecoveryCandidatePager();
  const key = Buffer.from("stream");

  assert.deepEqual(texts(await pager.page(session, items, 1)), ["a"]);
  assert.deepEqual(texts(await pager.page(session, { ...items, family: "test.other" }, 1)), ["a"]);
  assert.deepEqual(texts(await pager.page(session, items, 1)), ["b"]);
  assert.deepEqual(texts(await pager.singleton(session, key, items.text)), ["stream"]);
  assert.deepEqual(texts(await pager.singleton(session, key, items.text)), ["stream"]);
  const none = "SELECT id FROM items WHERE state = 'lost'";
  assert.deepEqual(await pager.singleton(session, key, none), []);
  const other = Buffer.from("other");
  for (const [first, second, due] of [[items.text, items.text, ["stream", "other"]], [items.text, none, ["stream"]], [none, items.text, ["other"]], [none, none, []]] as const) {
    assert.deepEqual(texts(await pager.two(session, [[key, first], [other, second]])), due);
  }
});

test("the members never read are listed from their beginning in the order of their statement, and move no place", async () => {
  const { database, session } = open();
  for (const id of ["a", "b", "c", "d"]) insertItem(database, id);
  const pager = new RecoveryCandidatePager();
  const unread = { text: `${items.text} ORDER BY id DESC LIMIT $1`, key: items.key };

  assert.deepEqual(texts(await pager.page(session, items, 2)), ["a", "b"]);
  assert.deepEqual(texts(await pager.inOrder(session, unread, 3)), ["d", "c", "b"]);
  assert.deepEqual(texts(await pager.inOrder(session, unread, 1)), ["d"]);
  assert.deepEqual(texts(await pager.page(session, items, 2)), ["c", "d"]);
  const [stand] = await pager.inOrder(session, { ...unread, itemKey: () => { throw new TypeError("the key does not decode"); } }, 1);
  assert(stand !== undefined && isUnrecoverableKey(stand));
  await assert.rejects(pager.inOrder(session, unread, 0));
});

test("a member whose key cannot name a lease takes its turn under a key of its own and holds up no other", async () => {
  const { database, session } = open();
  for (const id of ["a", "b", "c"]) insertItem(database, id);
  const population: RecoveryCandidatePopulation = {
    ...items,
    itemKey: ({ id }) => {
      if (text(id) === "a") throw new TypeError("the key does not decode");
      return text(id) === "b" ? new Uint8Array(recoveryBounds.itemKeyBytes + 1) : id as Uint8Array;
    },
  };
  const pager = new RecoveryCandidatePager();
  const first = await pager.page(session, population, 2);
  const second = await pager.page(session, population, 1);
  assert.deepEqual([...first, ...second].map(isUnrecoverableKey), [true, true, false]);
  assert.deepEqual(texts(second), ["c"]);
  assert.notDeepEqual(first[0], first[1]);
  assert.deepEqual(await pager.page(session, population, 2), first, "it keeps its key");
  for (const key of first) assert.ok(key.byteLength <= recoveryBounds.itemKeyBytes);
});

test("a stored key that looks like the key of a row without one takes its turn under a key of its own", async () => {
  const { database, session } = open();
  const long = new Uint8Array(recoveryBounds.itemKeyBytes + 1).fill(0x61);
  const insert = database.prepare("INSERT INTO items VALUES (?, 'open')");
  insert.run(long);
  const [stand] = await new RecoveryCandidatePager().page(session, items, 1);
  assert(stand !== undefined && isUnrecoverableKey(stand));
  insertItem(database, "ok");
  insert.run(stand);

  const page = await new RecoveryCandidatePager().page(session, items, 3);
  assert.deepEqual(page.map(isUnrecoverableKey), [true, false, true]);
  assert.deepEqual(page[0], stand, "the long key keeps the stand-in it had before");
  assert.equal(new Set(page.map((key) => Buffer.from(key).toString("hex"))).size, 3);
});

test("a recovery loop takes its candidates from the shared pager alone", () => {
  const list: RecoveryLoopOptions["listCandidateKeys"] = async (): Promise<RecoveryCandidatePage> =>
    await new RecoveryCandidatePager().singleton(open().session, Buffer.from("k"), "SELECT 1");
  // @ts-expect-error A family's own array of keys is no page, so it cannot always begin at the lowest key.
  const own: RecoveryLoopOptions["listCandidateKeys"] = async () => [Uint8Array.of(1)];
  assert.notEqual(list, own);
});

/** SQLite runs the pager's own statement; it writes a truth value as a number, which PostgreSQL does not. */
function open(): Readonly<{ database: DatabaseSync; session: PostgresqlSession }> {
  const database = new DatabaseSync(":memory:");
  database.exec("CREATE TABLE items (id BLOB PRIMARY KEY, state TEXT NOT NULL)");
  const session = {
    query: async ({ text: statement, values = [] }: { text: string; values?: readonly unknown[] }) => {
      const parameters = Object.fromEntries(values.map((value, index) => [`$${index + 1}`, value as SQLInputValue]));
      const rows = database.prepare(statement).all(parameters).map((row) => ({
        ...row,
        ...("wrapped" in row ? { wrapped: row.wrapped === 1 } : {}),
      }));
      return { rowCount: rows.length, rows };
    },
  };
  return { database, session: session as unknown as PostgresqlSession };
}

function insertItem(database: DatabaseSync, id: string): void {
  database.prepare("INSERT INTO items VALUES (?, 'open')").run(Buffer.from(id));
}

function text(value: unknown): string {
  return Buffer.from(value as Uint8Array).toString("utf8");
}

function texts(keys: readonly Uint8Array[]): readonly string[] {
  return keys.map(text);
}
