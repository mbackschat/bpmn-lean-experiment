import { readdir, readFile } from "node:fs/promises";
import { DatabaseSync } from "node:sqlite";
import type { SQLInputValue } from "node:sqlite";
import { test } from "node:test";

import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { dueReadingsSql } from "@bpmn-lean/platform-recovery-runtime";

import { instanceReadingsContract } from "./support/instance-readings-contract.ts";
import type { InstanceReadingsStore } from "./support/instance-readings-contract.ts";

const migrations = new URL("../migrations/", import.meta.url);
const migration = (await readdir(migrations)).find((name) => name.startsWith("0052_"))!;
const created = (await readFile(new URL(migration, migrations), "utf8")).match(/^CREATE (?:TABLE|VIEW) [\s\S]*?;$/gmu)!;

for (const [name, exercise] of Object.entries(instanceReadingsContract)) {
  test(name, async () => { await exercise(sqliteStore()); });
}

/** SQLite runs the migration's own tables and view and the module's own statements. It has no arrays, so their values go through a table. */
function sqliteStore(): InstanceReadingsStore {
  const database = new DatabaseSync(":memory:");
  database.exec(`
    ATTACH ':memory:' AS bpmn_platform;
    CREATE TABLE bpmn_platform.operate_process_instances (process_instance_id BLOB, observation TEXT);
    CREATE TABLE bpmn_platform.work_processes (process_instance_id BLOB, observation TEXT);
    CREATE TABLE bpmn_platform.operate_engine_population (older_since_epoch_ms INTEGER);
    CREATE TABLE bpmn_platform.committed_instance_actions (source TEXT, ordinal INTEGER, hosting_process_instance_id BLOB);
    CREATE TEMP TABLE given (process_instance_id BLOB, mark TEXT, listed_at_epoch_ms INTEGER);
    ${created.reduce((all, statement) => all + statement, "")}
  `);
  const session = {
    query: async ({ text, values = [] }: { text: string; values?: readonly unknown[] }) => {
      const parameters: Record<string, SQLInputValue> = {};
      const arrays: (readonly SQLInputValue[])[] = [];
      for (const [index, value] of values.entries()) {
        if (Array.isArray(value)) arrays.push(value);
        else parameters[`$${String(index + 1)}`] = value as SQLInputValue;
      }
      database.exec("DELETE FROM temp.given");
      for (const index of (arrays[0] ?? []).keys()) database.prepare("INSERT INTO temp.given VALUES (?, ?, ?)").run(...arrays.map((column) => column[index]!));
      const statement = database.prepare(text.replace(/unnest\([^)]*\)/u, "temp.given"));
      if (text.trimStart().startsWith("SELECT")) return { rows: statement.all(parameters), rowCount: null };
      return { rows: [], rowCount: Number(statement.run(parameters).changes) };
    },
  } as unknown as PostgresqlSession;
  const register = database.prepare("INSERT INTO bpmn_platform.operate_process_instances VALUES (?, 'active')");
  const act = database.prepare("INSERT INTO bpmn_platform.committed_instance_actions VALUES (?, ?, ?)");
  return {
    session,
    register: async (id) => { register.run(Buffer.from(id)); },
    due: async (nowEpochMs) => database.prepare(`${dueReadingsSql(String(nowEpochMs))} ORDER BY candidate_key`).all()
      .map(({ candidate_key: key }) => Buffer.from(key as Uint8Array).toString()),
    act: async (source, id, ordinal) => { act.run(source, ordinal, Buffer.from(id)); },
    putBack: async (since) => {
      database.exec("DELETE FROM bpmn_platform.operate_engine_population");
      database.prepare("INSERT INTO bpmn_platform.operate_engine_population VALUES (?)").run(since);
    },
  };
}
