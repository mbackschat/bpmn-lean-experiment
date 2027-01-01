import assert from "node:assert/strict";
import { readdir, readFile } from "node:fs/promises";
import { DatabaseSync } from "node:sqlite";
import type { SQLInputValue } from "node:sqlite";
import { test } from "node:test";

import { platformSchemaEpoch } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlQuery, PostgresqlRuntime, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { dueReadingsSql, longestUnreadSql, PostgresqlInstanceLookRepository, recordPage, recordReading } from "@bpmn-lean/platform-recovery-runtime";

import { instanceReadingsContract } from "./support/instance-readings-contract.ts";
import type { InstanceReadingsStore } from "./support/instance-readings-contract.ts";
import { recordLook } from "./support/record-look.ts";

const migrations = new URL("../migrations/", import.meta.url);
const migrationOf = async (number: string): Promise<string> =>
  await readFile(new URL((await readdir(migrations)).find((name) => name.startsWith(`${number}_`))!, migrations), "utf8");
const inSqlite = (text: string) => text
  .replaceAll("floor(extract(epoch FROM statement_timestamp()) * 1000)::bigint", "now_ms()")
  .replaceAll("statement_timestamp()", "now_ms()")
  .replaceAll("strpos(", "instr(")
  .replaceAll("''::bytea", "x''").replaceAll(/(\$\d+)::bytea(?!\[)/gu, "$1").replaceAll("decode(repeat('ff', 3000), 'hex')", `x'${"ff".repeat(3_000)}'`)
  .replaceAll(/= ANY \(ARRAY\(([\s\S]*?) FOR UPDATE\)\)/gu, "IN ($1)")
  // SQLite knows no such subquery and needs none: it finds the rows by their key.
  .replaceAll(/LEFT JOIN LATERAL \(SELECT \* FROM (\S+) AS (\w+) WHERE ([^()]*) OFFSET 0\) AS \2 ON true/gu, "LEFT JOIN $1 AS $2 ON $3")
  .replaceAll(" OFFSET 0)", ")")
  .replace(/unnest\([^)]*\)/u, "temp.given")
  .replace(/= ANY \(\$\d+::\w+\[\]\)/u, "IN (SELECT c0 FROM temp.given)");
const created = (await migrationOf("0052")).match(/^CREATE (?:TABLE|VIEW) [\s\S]*?;$/gmu)!
  // SQLite looks for the table of a foreign key in the database of the one that has it, and allows no other name.
  .map((statement) => inSqlite(statement).replaceAll("REFERENCES bpmn_platform.", "REFERENCES "));
/** SQLite stores no calculated column that is added later, but it calculates one. */
const calculated = (await migrationOf("0056")).match(/^ALTER TABLE bpmn_platform\.instance_(?:readings|look)\n[\s\S]*?;$/gmu)!.join("\n").replace("STORED;", "VIRTUAL;");

for (const [name, exercise] of Object.entries(instanceReadingsContract)) {
  test(name, async () => { await exercise(sqliteStore()); });
}

/** What one reading stores of an instance at rest. */
const atRest = { lookAgainAtEpochMs: null, incomplete: false, actionHeads: { work: 0, operate: 0 } } as const;
const counted = (to: number) => `WITH RECURSIVE numbers (number) AS (SELECT 1 UNION ALL SELECT number + 1 FROM numbers WHERE number < ${String(to)})`;

/** So many instances that ended and whose readings still stand. The list showed them last before they ended. */
async function storeEnded(session: InstanceReadingsStore["session"], count: number): Promise<void> {
  await session.query({
    text: `${counted(count)}
      INSERT INTO bpmn_platform.instance_readings (process_instance_id, read_at_epoch_ms, read_mark, listed_mark, readings_in_vain, work_action_head, operate_action_head, schema_epoch)
      SELECT CAST('ended-' || number AS BLOB), 1000, 'missing', 'run:1', 0, 0, 0, ${String(platformSchemaEpoch)} FROM numbers`,
  });
}

/** The store, of which `before` sees each statement and may refuse it. */
function watched(session: InstanceReadingsStore["session"], before: (query: PostgresqlQuery) => Promise<void> | void): InstanceReadingsStore["session"] {
  const query = async (each: PostgresqlQuery) => {
    await before(each);
    return await session.query(each);
  };
  return { query, transaction: async (run: (session: PostgresqlSession) => Promise<unknown>) => await run({ query } as unknown as PostgresqlSession) } as unknown as InstanceReadingsStore["session"];
}

const lookAt = (at: number, marks: Readonly<Record<string, string>> = {}) => ({
  beganAtEpochMs: at, endedAtEpochMs: at, restsUntilEpochMs: at, listed: Object.entries(marks).map(([processInstanceId, mark]) => ({ processInstanceId, mark, listedAtEpochMs: at })),
});
const lookRow = async (session: InstanceReadingsStore["session"]) => {
  const { rows: [row] } = await session.query({ text: `SELECT began_at_epoch_ms AS began, unshown_since_epoch_ms AS unshown, noted_since_epoch_ms AS noted, deleted_readings AS deleted,
    (SELECT count(*) FROM bpmn_platform.instance_readings) AS readings FROM bpmn_platform.instance_look` });
  return { ...row };
};

test("a look goes through any number of readings in slices, and no statement and no transaction sees more than one of them", async () => {
  const { session: store } = sqliteStore();
  // Of the open ones 1,920 have moved on, and of 480 the list still lacks a step. Only of one that is in no list is asked whether it is open, and
  // that each such question goes through the whole view here is a matter of SQLite, so none is registered.
  await store.query({
    text: `${counted(12_000)}
      INSERT INTO bpmn_platform.instance_readings (process_instance_id, read_at_epoch_ms, read_mark, answered_mark, listed_mark, listed_at_epoch_ms, behind_since_epoch_ms,
        told_since_epoch_ms, unshown_since_epoch_ms, readings_in_vain, read_again_at_epoch_ms, work_action_head, operate_action_head, schema_epoch)
      SELECT CAST('open-' || number AS BLOB), 1000, CASE number % 25 WHEN 0 THEN 'run:9' ELSE 'run:1' END, 'run:1', 'run:1', 500, CASE number % 25 WHEN 0 THEN 1000 END,
        1000, 1000 + number, number % 25 = 0, CASE number % 25 WHEN 0 THEN 6000 END, 0, 0, ${String(platformSchemaEpoch)} FROM numbers`,
  });
  await storeEnded(store, 13_000);
  const atMost = 5_000;
  const tooMuch: string[] = [];
  const sessionOf = (seen: { rows: number }) => ({ query: async (query: PostgresqlQuery) => {
    const result = await store.query(query);
    const sizes = [result.rows.length, result.rowCount ?? 0, ...(query.values ?? []).map((value) => Array.isArray(value) ? value.length : 0)];
    seen.rows += Math.max(...sizes);
    if (Math.max(...sizes) > atMost) tooMuch.push(`${sizes.toString()}: ${query.text.trim().slice(0, 80)}`);
    return result;
  } });
  const over = { ...sessionOf({ rows: 0 }), transaction: async (run: (session: PostgresqlSession) => Promise<unknown>) => {
    const seen = { rows: 0 };
    const result = await run(sessionOf(seen) as unknown as PostgresqlSession);
    // Beside the slice it writes the one row of the look twice at most.
    if (seen.rows > atMost + 2) tooMuch.push(`a transaction: ${String(seen.rows)}`);
    return result;
  } } as unknown as PostgresqlRuntime;
  // All have moved on once, so that every reading is behind, and then only some.
  const listed = (mark: (number: number) => string, at: number) => Array.from({ length: 12_000 }, (_, index) => ({ processInstanceId: `open-${String(index + 1)}`, mark: mark(index + 1), listedAtEpochMs: at }));
  assert.equal(await recordLook(over, null, { ...lookAt(20_000), listed: listed(() => "run:3", 20_000) }), true);
  assert.equal(await recordLook(over, 20_000, { ...lookAt(30_000), listed: listed((number) => number % 5 === 0 && number % 25 !== 0 ? "run:2" : "run:1", 30_000) }), true);
  assert.deepEqual(tooMuch, []);
  const { rows } = await store.query({ text: "SELECT sum(listed_mark = 'run:2') AS moved, sum(behind_since_epoch_ms IS NOT NULL) AS behind FROM bpmn_platform.instance_readings" });
  assert.deepEqual([{ ...rows[0] }, (await lookRow(store)).deleted, (await lookRow(store)).readings], [{ moved: 1_920, behind: 2_400 }, 13_000, 12_000]);
});

test("a part of a look that fails is stored by the next call, and none before it again", async () => {
  const { session: store } = sqliteStore();
  await storeEnded(store, 12_000);
  const begun: string[] = [];
  let fails = true;
  const over = watched(store, ({ text, values = [] }) => {
    if (!text.includes("stored.listed_mark, stored.listed_at_epoch_ms")) return;
    begun.push(Buffer.from(values[0] as Uint8Array).toString());
    if (begun.length === 2 && fails) { fails = false; throw new Error("connection lost"); }
  });
  const look = new PostgresqlInstanceLookRepository(over).store(null, lookAt(10_000), () => 0);
  assert.equal(await look.next(), false);
  await assert.rejects(look.next(), /connection lost/u);
  while (!await look.next());
  assert.equal(look.isStored, true);
  assert.deepEqual([begun.length, begun[0], begun[1] === begun[2], begun[2] === begun[3]], [4, "", true, false]);
  assert.deepEqual(await lookRow(store), { began: 10_000, unshown: null, noted: null, deleted: 12_000, readings: 0 });
});

test("a look ends without a word where another one is stored between two of its slices", async () => {
  const { session: store } = sqliteStore();
  await storeEnded(store, 7_000);
  const look = new PostgresqlInstanceLookRepository(store).store(null, lookAt(10_000), () => 0);
  assert.equal(await look.next(), false);
  assert.equal(await recordLook(store, null, lookAt(11_000)), true);
  const before = await lookRow(store);
  while (!await look.next());
  assert.deepEqual([look.isStored, before, await lookRow(store)], [false, before, { began: 11_000, unshown: null, noted: null, deleted: 7_000, readings: 0 }]);
});

test("whoever holds a copy of the readings sees them deleted once for each look, however many slices they were in", async () => {
  const { session: store } = sqliteStore();
  await storeEnded(store, 12_000);
  // Nothing has still to be read of every thousandth.
  await store.query({ text: "UPDATE bpmn_platform.instance_readings SET history_whole_until_epoch_ms = 1, history_again_at_epoch_ms = 1 WHERE CAST(substr(process_instance_id, 7) AS INTEGER) % 1000 <> 0" });
  let raised = 0;
  assert.equal(await recordLook(watched(store, ({ text }) => { if (text.includes("SET deleted_readings")) raised += 1; }), null, lookAt(10_000)), true);
  assert.deepEqual([raised, (await lookRow(store)).deleted], [1, 12]);
});

test("of more events that nobody will read after than one look settles, the next one settles the rest", async () => {
  const { session: store } = sqliteStore();
  await store.query({ text: `${counted(30_000)} INSERT INTO bpmn_platform.work_audit_outbox (ordinal, hosting_process_instance_id, action_outcome) SELECT number, CAST('ended-' || number AS BLOB), 'committed' FROM numbers` });
  const owed: unknown[] = [];
  for (const at of [10_000, 20_000, 30_000]) {
    assert.equal(await recordLook(store, at === 10_000 ? null : at - 10_000, lookAt(at)), true);
    owed.push((await store.query({ text: "SELECT count(*) AS owed FROM bpmn_platform.work_audit_outbox WHERE reading_owed" })).rows[0]?.owed);
  }
  assert.deepEqual(owed, [10_000, 0, 0]);
});

test("a look counts a step that the list lacks also where another Worker learned of it while this one was being stored", async () => {
  for (const learnedBy of ["reading", "page"] as const) {
    const { session: store } = sqliteStore();
    // Of one instance the list lacks a step for longer than of the other, and only this look shows that step.
    for (const id of ["a", "b"]) await recordReading(store, { ...atRest, processInstanceId: id, readAtEpochMs: 1_000, mark: "run:1", listedMark: "run:1" });
    assert.equal(await recordLook(store, null, lookAt(2_000, { a: "run:1", b: "run:1" })), true);
    await recordReading(store, { ...atRest, processInstanceId: "a", readAtEpochMs: 2_500, mark: "run:2", listedMark: "run:1" });
    await recordPage(store, 2_000, lookAt(2_600, { a: "run:1" }));
    assert.equal((await lookRow(store)).unshown, 2_500);
    const learn = async () => {
      await recordReading(store, { ...atRest, processInstanceId: "b", readAtEpochMs: 3_000, mark: "run:2", listedMark: "run:1" });
      if (learnedBy === "page") await recordPage(store, 2_000, lookAt(9_000, { b: "run:1" }));
    };
    let learned = false;
    // The reading comes before the last question about such steps, and the page after it.
    const over = watched(store, async ({ text }) => {
      if (learned || !text.includes(learnedBy === "page" ? "rests_until_epoch_ms =" : "INSERT INTO bpmn_platform.instance_look AS stored (noted_since_epoch_ms)")) return;
      learned = true;
      await learn();
    });
    assert.equal(await recordLook(over, 2_000, lookAt(10_000, { a: "run:2", b: "run:1" })), true);
    assert.deepEqual([learnedBy, learned, await lookRow(store)], [learnedBy, true, { began: 10_000, unshown: 3_000, noted: null, deleted: 0, readings: 2 }]);
    assert.equal(await recordLook(store, 10_000, lookAt(20_000, { a: "run:2", b: "run:2" })), true);
    assert.equal((await lookRow(store)).unshown, null);
  }
});

/** SQLite runs the migration's own tables and view and the module's own statements. It has no arrays, so their values go through a table. */
function sqliteStore(): InstanceReadingsStore {
  const database = new DatabaseSync(":memory:");
  database.function("now_ms", () => Date.now());
  // PostgreSQL's pass over what is NULL, unlike min and max of SQLite.
  for (const [name, choose] of [["greatest", Math.max], ["least", Math.min]] as const) {
    database.function(name, { varargs: true, deterministic: true }, (...values) => {
      const known = values.filter((value) => value !== null);
      return known.length === 0 ? null : choose(...known.map(Number));
    });
  }
  database.exec(`
    ATTACH ':memory:' AS bpmn_platform;
    CREATE TABLE bpmn_platform.operate_process_instances (process_instance_id BLOB, observation TEXT, has_part BOOLEAN DEFAULT false);
    CREATE TABLE bpmn_platform.work_processes (process_instance_id BLOB, observation TEXT, has_part BOOLEAN DEFAULT false);
    CREATE TABLE bpmn_platform.operate_engine_population (older_since_epoch_ms INTEGER);
    CREATE TABLE bpmn_platform.work_audit_outbox (ordinal INTEGER, hosting_process_instance_id BLOB, action_outcome TEXT, reading_owed BOOLEAN DEFAULT true);
    CREATE TABLE bpmn_platform.operate_incident_action_audit_outbox (ordinal INTEGER, hosting_process_instance_id BLOB, action_outcome TEXT, reading_owed BOOLEAN DEFAULT true);
    CREATE TABLE bpmn_platform.instance_action_heads (work_action_head INTEGER, operate_action_head INTEGER);
    INSERT INTO bpmn_platform.instance_action_heads VALUES (0, 0);
    CREATE TABLE bpmn_platform.recovery_leases (family TEXT, item_key BLOB, next_attempt_at INTEGER, lease_expires_at INTEGER);
    ${created.reduce((all, statement) => all + statement, "")}
    ${calculated}
  `);
  const session = {
    query: async ({ text, values = [] }: { text: string; values?: readonly unknown[] }) => {
      const parameters: Record<string, SQLInputValue> = {};
      const arrays: (readonly SQLInputValue[])[] = [];
      for (const [index, value] of values.entries()) {
        if (Array.isArray(value)) arrays.push(value);
        else parameters[`$${String(index + 1)}`] = value as SQLInputValue;
      }
      if (arrays.length > 0) database.exec(`DROP TABLE IF EXISTS temp.given; CREATE TEMP TABLE given (${arrays.map((_, index) => `c${String(index)}`).toString()})`);
      for (const index of (arrays[0] ?? []).keys()) database.prepare(`INSERT INTO temp.given VALUES (${arrays.map(() => "?").toString()})`).run(...arrays.map((column) => column[index]!));
      const statement = database.prepare(inSqlite(text));
      for (const [name, value] of Object.entries(parameters)) if (typeof value === "boolean") parameters[name] = Number(value);
      if (statement.columns().length > 0) return { rows: statement.all(parameters), rowCount: null };
      return { rows: [], rowCount: Number(statement.run(parameters).changes) };
    },
    transaction: async (run: (session: PostgresqlSession) => Promise<unknown>) => await run(session as unknown as PostgresqlSession),
  } as unknown as PostgresqlRuntime;
  const register = database.prepare("INSERT INTO bpmn_platform.operate_process_instances (process_instance_id, observation) VALUES (?, 'active')");
  const act = (table: string) => database.prepare(`INSERT INTO bpmn_platform.${table} (ordinal, hosting_process_instance_id, action_outcome) VALUES (?, ?, ?)`);
  const acts = { work: act("work_audit_outbox"), operate: act("operate_incident_action_audit_outbox") };
  const close = database.prepare("UPDATE bpmn_platform.operate_process_instances SET observation = 'closed' WHERE process_instance_id = ?");
  const putOff = database.prepare("INSERT INTO bpmn_platform.recovery_leases VALUES ('net', ?, ?, NULL)");
  const forget = database.prepare("DELETE FROM bpmn_platform.recovery_leases WHERE item_key = ?");
  return {
    session,
    close: async (id) => { close.run(Buffer.from(id)); },
    putOff: async (id, forMs) => {
      forget.run(Buffer.from(id));
      putOff.run(Buffer.from(id), Date.now() + forMs);
    },
    unread: async (nowEpochMs) => {
      const row = database.prepare(inSqlite(longestUnreadSql("net", String(nowEpochMs)))).get({ $1: 1 });
      return row === undefined ? null : Buffer.from(row.candidate_key as Uint8Array).toString();
    },
    register: async (id) => { register.run(Buffer.from(id)); },
    due: async (nowEpochMs) => database.prepare(inSqlite(`${dueReadingsSql(String(nowEpochMs))} ORDER BY candidate_key`)).all()
      .map(({ candidate_key: key }) => Buffer.from(key as Uint8Array).toString()),
    act: async (source, id, ordinal, outcome = "committed") => { acts[source].run(ordinal, Buffer.from(id), outcome); },
    putBack: async (since) => {
      database.exec("DELETE FROM bpmn_platform.operate_engine_population");
      database.prepare("INSERT INTO bpmn_platform.operate_engine_population VALUES (?)").run(since);
    },
  };
}
