import assert from "node:assert/strict";
import { readdir, readFile } from "node:fs/promises";
import { DatabaseSync } from "node:sqlite";
import type { SQLInputValue } from "node:sqlite";
import { test } from "node:test";

import { platformSchemaEpoch } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlQuery, PostgresqlRuntime, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { dueReadingsSql, longestUnreadSql, recordLook, recordReading } from "@bpmn-lean/platform-recovery-runtime";

import { instanceReadingsContract } from "./support/instance-readings-contract.ts";
import type { InstanceReadingsStore } from "./support/instance-readings-contract.ts";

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
const calculated = /^ALTER TABLE bpmn_platform\.instance_readings\n[\s\S]*?;$/mu.exec(await migrationOf("0056"))![0].replace("STORED;", "VIRTUAL;");

for (const [name, exercise] of Object.entries(instanceReadingsContract)) {
  test(name, async () => { await exercise(sqliteStore()); });
}

test("a look goes through any number of readings in slices, and no statement sees more than one of them", async () => {
  const { session: store } = sqliteStore();
  const counted = (to: number) => `WITH RECURSIVE numbers (number) AS (SELECT 1 UNION ALL SELECT number + 1 FROM numbers WHERE number < ${String(to)})`;
  // Of the open ones 1,920 have moved on, and of 480 the list still lacks a step. Only of one that is in no list is asked whether it is open, and
  // that each such question goes through the whole view here is a matter of SQLite, so none is registered.
  await store.query({
    text: `${counted(12_000)}
      INSERT INTO bpmn_platform.instance_readings (process_instance_id, read_at_epoch_ms, read_mark, answered_mark, listed_mark, listed_at_epoch_ms, behind_since_epoch_ms,
        told_since_epoch_ms, unshown_since_epoch_ms, readings_in_vain, read_again_at_epoch_ms, work_action_head, operate_action_head, schema_epoch)
      SELECT CAST('open-' || number AS BLOB), 1000, CASE number % 25 WHEN 0 THEN 'run:9' ELSE 'run:1' END, 'run:1', 'run:1', 500, CASE number % 25 WHEN 0 THEN 1000 END,
        1000, 1000 + number, number % 25 = 0, CASE number % 25 WHEN 0 THEN 6000 END, 0, 0, ${String(platformSchemaEpoch)} FROM numbers`,
  });
  await store.query({
    text: `${counted(13_000)}
      INSERT INTO bpmn_platform.instance_readings (process_instance_id, read_at_epoch_ms, read_mark, listed_mark, readings_in_vain, work_action_head, operate_action_head, schema_epoch)
      SELECT CAST('ended-' || number AS BLOB), 1000, 'missing', 'run:1', 0, 0, 0, ${String(platformSchemaEpoch)} FROM numbers`,
  });
  const atMost = 5_000;
  const tooMuch: string[] = [];
  const session = { query: async (query: PostgresqlQuery) => {
    const result = await store.query(query);
    const sizes = [result.rows.length, result.rowCount ?? 0, ...(query.values ?? []).map((value) => Array.isArray(value) ? value.length : 0)];
    if (Math.max(...sizes) > atMost) tooMuch.push(`${sizes.toString()}: ${query.text.trim().slice(0, 80)}`);
    return result;
  } } as unknown as PostgresqlSession;
  const over = { ...session, transaction: async (run: (session: PostgresqlSession) => Promise<unknown>) => await run(session) } as unknown as PostgresqlRuntime;
  const listed = Array.from({ length: 12_000 }, (_, index) => ({ processInstanceId: `open-${String(index + 1)}`, mark: (index + 1) % 5 === 0 && (index + 1) % 25 !== 0 ? "run:2" : "run:1", listedAtEpochMs: 20_000 }));
  assert.equal(await recordLook(over, null, { beganAtEpochMs: 20_000, endedAtEpochMs: 21_000, restsUntilEpochMs: 22_000, listed }), true);
  assert.deepEqual(tooMuch, []);
  const { rows } = await store.query({
    text: `SELECT count(*) AS readings, sum(listed_mark = 'run:2') AS moved, sum(behind_since_epoch_ms IS NOT NULL) AS behind,
      (SELECT deleted_readings FROM bpmn_platform.instance_look) AS deleted, (SELECT unshown_since_epoch_ms FROM bpmn_platform.instance_look) AS unshown FROM bpmn_platform.instance_readings`,
  });
  assert.deepEqual(rows.map((row) => ({ ...row })), [{ readings: 12_000, moved: 1_920, behind: 2_400, deleted: 13_000, unshown: 1_025 }]);
});

test("a look counts a step that the list lacks also where another Worker learned of it while this one was being stored", async () => {
  const { session } = sqliteStore();
  for (const id of ["a", "b"]) {
    await recordReading(session, { processInstanceId: id, readAtEpochMs: 1_000, mark: "run:1", listedMark: "run:1", lookAgainAtEpochMs: null, incomplete: false, actionHeads: { work: 0, operate: 0 } });
  }
  const look = (at: number, mark: string) => ({ beganAtEpochMs: at, endedAtEpochMs: at, restsUntilEpochMs: at, listed: ["a", "b"].map((processInstanceId) => ({ processInstanceId, mark, listedAtEpochMs: at })) });
  assert.equal(await recordLook(session, null, look(2_000, "run:1")), true);
  let isFirst = true;
  const over = {
    query: async (query: PostgresqlQuery) => await session.query(query),
    transaction: async (run: (session: PostgresqlSession) => Promise<unknown>) => {
      if (isFirst) await recordReading(session, { processInstanceId: "b", readAtEpochMs: 3_000, mark: "run:2", listedMark: "run:1", lookAgainAtEpochMs: null, incomplete: false, actionHeads: { work: 0, operate: 0 } });
      isFirst = false;
      return await run(session);
    },
  } as unknown as PostgresqlRuntime;
  assert.equal(await recordLook(over, 2_000, look(10_000, "run:1")), true);
  assert.deepEqual((await session.query({ text: "SELECT unshown_since_epoch_ms AS since FROM bpmn_platform.instance_look" })).rows.map((row) => ({ ...row })), [{ since: 3_000 }]);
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
