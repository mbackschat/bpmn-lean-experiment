/** The tables of the open lists over SQLite, so that the statements of the shared database run without one. The real database runs the same tests. */
import { readdir, readFile } from "node:fs/promises";
import { DatabaseSync } from "node:sqlite";
import type { SQLInputValue } from "node:sqlite";

import type { PostgresqlQuery, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

const migrations = new URL("../../../../foundation/recovery-runtime/migrations/", import.meta.url);

/** The tables from before the readings, with the columns alone: their conditions are for the real database. */
const earlier = `
  CREATE TABLE bpmn_platform.work_processes (process_instance_id BLOB PRIMARY KEY, public_instance_json, work_locator, observation, population_ordinal);
  CREATE TABLE bpmn_platform.work_claims (
    hosting_process_instance_id, task_process_instance_id, element_id, activation, claim_generation, actor_id,
    PRIMARY KEY (hosting_process_instance_id, task_process_instance_id, element_id, activation)
  );
  CREATE TABLE bpmn_platform.work_actions (
    action_id PRIMARY KEY, action_kind, actor_id, hosting_process_instance_id, task_process_instance_id, element_id, activation, input_generation, result_json
  );
  CREATE TABLE bpmn_platform.work_completions (
    action_id PRIMARY KEY, actor_id, hosting_process_instance_id, task_process_instance_id, element_id, activation, claim_generation, binding_json, state, result_json,
    submission_started_at
  );
  CREATE TABLE bpmn_platform.work_audit_outbox (ordinal INTEGER PRIMARY KEY, event_id UNIQUE, action_id, action_outcome, event_json, delivered, hosting_process_instance_id);
  CREATE TABLE bpmn_platform.work_audit_source_head (singleton PRIMARY KEY, head);
  CREATE TABLE bpmn_platform.work_snapshot_control (singleton PRIMARY KEY, population_head, settled_losses DEFAULT 0);
  CREATE TABLE bpmn_platform.operate_process_instances (
    ordinal INTEGER PRIMARY KEY, process_instance_id BLOB UNIQUE, process_id, definition_version, source_sha256, public_identity_json, process_locator, observation,
    population_ordinal, counted DEFAULT false, registered_at_epoch_ms, history_read_at_epoch_ms, unknown_to_engine_since_epoch_ms
  );
  CREATE TABLE bpmn_platform.operate_incident_actions (
    action_id PRIMARY KEY, actor_id, hosting_process_instance_id, incident_process_instance_id, incident_element_id, incident_activation, incident_generation, action_kind,
    binding_json, state, result_json, held_step_life, held_step_number
  );
  CREATE TABLE bpmn_platform.operate_incident_action_audit_outbox (
    ordinal INTEGER PRIMARY KEY, event_id UNIQUE, action_id, action_outcome, event_json, delivered, hosting_process_instance_id
  );
  CREATE TABLE bpmn_platform.operate_incident_action_audit_source_head (singleton PRIMARY KEY, head);
  CREATE TABLE bpmn_platform.operate_incident_snapshot_control (singleton PRIMARY KEY, population_head, settled_losses DEFAULT 0);
  CREATE TABLE bpmn_platform.operate_engine_population (older_since_epoch_ms);
  CREATE TABLE bpmn_platform.recovery_leases (family, item_key, state, next_attempt_at, lease_expires_at);
  INSERT INTO bpmn_platform.work_audit_source_head VALUES (true, 0);
  INSERT INTO bpmn_platform.operate_incident_action_audit_source_head VALUES (true, 0);
  INSERT INTO bpmn_platform.work_snapshot_control VALUES (true, 0, 0);
  INSERT INTO bpmn_platform.operate_incident_snapshot_control VALUES (true, 0, 0);
`;

const booleans: ReadonlySet<string> = new Set(["has_begun", "fresh", "known_absent", "outage", "delivered"]);

export async function sqlitePlatform(): Promise<PostgresqlRuntime> {
  const database = new DatabaseSync(":memory:");
  database.function("now_ms", () => Date.now());
  database.function("greatest", { varargs: true }, (...values) => {
    const known = values.filter((value) => value !== null).map(Number);
    return known.length === 0 ? null : Math.max(...known);
  });
  database.exec(`ATTACH ':memory:' AS bpmn_platform; ${earlier}`);
  const files = await readdir(migrations);
  for (const [number, wanted] of [["0047", /instance_action_heads|lost_instance_records/u], ["0052", /./u]] as const) {
    const text = await readFile(new URL(files.find((name) => name.startsWith(`${number}_`))!, migrations), "utf8");
    for (const [statement, named] of text.matchAll(/^CREATE (?:OR REPLACE )?(?:TABLE|VIEW) bpmn_platform\.([a-z_]+)[\s\S]*?;$/gmu)) {
      // SQLite looks for the table of a foreign key in the database of the one that has it, and allows no other name.
      if (wanted.test(named!)) database.exec(inSqlite(statement).replaceAll("REFERENCES bpmn_platform.", "REFERENCES ").replace("OR REPLACE ", ""));
    }
  }

  const query = async ({ text, values = [] }: PostgresqlQuery) => {
    const parameters: Record<string, SQLInputValue> = {};
    const columns: string[] = [];
    let statement = inSqlite(text);
    for (const [index, value] of values.entries()) {
      const name = `$${String(index + 1)}`;
      if (Array.isArray(value)) columns.push(name);
      else if (new RegExp(`\\${name}(?![0-9])`, "u").test(statement)) parameters[name] = typeof value === "boolean" ? Number(value) : value as SQLInputValue;
    }
    if (columns.length > 0) {
      // SQLite has no arrays, so theirs are the columns of a table.
      const arrays = columns.map((name) => values[Number(name.slice(1)) - 1] as readonly SQLInputValue[]);
      database.exec(`DROP TABLE IF EXISTS temp.given; CREATE TEMP TABLE given (${columns.map((_, index) => `c${String(index)}`).toString()})`);
      for (const row of arrays[0]!.keys()) {
        database.prepare(`INSERT INTO temp.given VALUES (${columns.map(() => "?").toString()})`).run(...arrays.map((column) => column[row]!));
      }
      statement = statement.replace(/unnest\([^)]*\)/u, "temp.given");
    }
    const prepared = database.prepare(statement);
    if (!/^\s*(?:SELECT|WITH)|RETURNING/u.test(statement) || /^\s*WITH[\s\S]*\bUPDATE bpmn/u.test(statement)) return { rows: [], rowCount: Number(prepared.run(parameters).changes) };
    const rows = prepared.all(parameters).map((row) => Object.fromEntries(Object.entries(row).map(([name, value]) => [name, asPostgresql(name, value)])));
    return { rows, rowCount: rows.length };
  };
  const session = { query: query as PostgresqlRuntime["query"] };
  // One connection has one transaction at a time.
  let last: Promise<unknown> = Promise.resolve();
  const transaction: PostgresqlRuntime["transaction"] = async (run) => {
    const own = last.then(async () => {
      database.exec("BEGIN");
      try {
        const result = await run(session);
        database.exec("COMMIT");
        return result;
      } catch (error: unknown) {
        database.exec("ROLLBACK");
        throw error;
      }
    });
    last = own.catch(() => undefined);
    return await own;
  };
  return {
    ...session, transaction,
    withDedicatedSession: async (run) => await run(session),
    databaseClockEpochMs: async () => Date.now(),
    close: async () => { database.close(); },
  };
}

function inSqlite(text: string): string {
  return text
    .replaceAll(/::[a-z]+(?:\[\])?/gu, "")
    .replaceAll(/floor\(extract\(epoch FROM (?:statement|clock)_timestamp\(\)\) \* 1000\)/gu, "now_ms()")
    .replaceAll(/(?:statement|clock)_timestamp\(\)/gu, "now_ms()")
    .replaceAll("GREATEST(", "greatest(").replaceAll("strpos(", "instr(").replaceAll("jsonb_agg(", "json_group_array(").replaceAll("jsonb_build_object(", "json_object(")
    .replaceAll(/\bFOR (?:UPDATE|(?:KEY )?SHARE)\b(?: OF [a-z_]+)?(?: SKIP LOCKED)?/gu, "");
}

function asPostgresql(name: string, value: unknown): unknown {
  if (value instanceof Uint8Array) return Buffer.from(value);
  if (value !== null && booleans.has(name)) return value === 1;
  return name === "later_actions" ? JSON.parse(String(value)) as unknown : value;
}
