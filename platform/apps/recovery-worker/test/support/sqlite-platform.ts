/** The tables of the open lists over SQLite, so that the statements of the shared database run without one. The real database runs the same tests. */
import { createHash } from "node:crypto";
import { readdir, readFile } from "node:fs/promises";
import { DatabaseSync } from "node:sqlite";
import type { SQLInputValue } from "node:sqlite";

import type { PostgresqlQuery, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

const migrations = new URL("../../../../foundation/recovery-runtime/migrations/", import.meta.url);

/** The tables from before the readings, with the columns alone: their conditions are for the real database. */
const earlier = `
  CREATE TABLE bpmn_platform.work_processes (process_instance_id BLOB PRIMARY KEY, public_instance_json, work_locator, observation, population_ordinal, has_part DEFAULT false);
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
  CREATE TABLE bpmn_platform.work_audit_outbox (ordinal INTEGER PRIMARY KEY, event_id UNIQUE, action_id, action_outcome, event_json, delivered, hosting_process_instance_id, reading_owed DEFAULT true);
  CREATE TABLE bpmn_platform.work_audit_source_head (singleton PRIMARY KEY, head);
  CREATE TABLE bpmn_platform.work_snapshot_control (singleton PRIMARY KEY, population_head, settled_losses DEFAULT 0);
  CREATE TABLE bpmn_platform.operate_process_instances (
    ordinal INTEGER PRIMARY KEY, process_instance_id BLOB UNIQUE, process_id, definition_version, source_sha256, public_identity_json, process_locator, observation,
    population_ordinal, counted DEFAULT false, registered_at_epoch_ms, history_read_at_epoch_ms, unknown_to_engine_since_epoch_ms, has_part DEFAULT false, ended_at_epoch_ms, deletion_held DEFAULT false
  );
  CREATE TABLE bpmn_platform.operate_incident_actions (
    action_id PRIMARY KEY, actor_id, hosting_process_instance_id, incident_process_instance_id, incident_element_id, incident_activation, incident_generation, action_kind,
    binding_json, state, result_json, held_step_life, held_step_number
  );
  CREATE TABLE bpmn_platform.operate_incident_action_audit_outbox (
    ordinal INTEGER PRIMARY KEY, event_id UNIQUE, action_id, action_outcome, event_json, delivered, hosting_process_instance_id, reading_owed DEFAULT true
  );
  CREATE TABLE bpmn_platform.operate_incident_action_audit_source_head (singleton PRIMARY KEY, head);
  CREATE TABLE bpmn_platform.operate_incident_snapshot_control (singleton PRIMARY KEY, population_head, settled_losses DEFAULT 0);
  CREATE TABLE bpmn_platform.operate_engine_population (older_since_epoch_ms);
  CREATE TABLE bpmn_platform.operate_execution_publications (
    process_instance_id BLOB PRIMARY KEY, identity_json, status, head_revision, producer_head_revision, current_json, current_process_status, current_stopped, stop_noticed_at_epoch_ms
  );
  CREATE TABLE bpmn_platform.operate_execution_publication_batches (process_instance_id, from_revision, through_revision, command_id, batch_json, PRIMARY KEY (process_instance_id, from_revision));
  CREATE TABLE bpmn_platform.operate_execution_publication_records (process_instance_id, revision, batch_from_revision, record_json, PRIMARY KEY (process_instance_id, revision));
  CREATE TABLE bpmn_platform.operate_execution_history_gaps (process_instance_id, after_revision, through_revision, noticed_at_epoch_ms, early, PRIMARY KEY (process_instance_id, after_revision));
  CREATE TABLE bpmn_platform.operate_flow_node_occurrence_publications (process_instance_id BLOB PRIMARY KEY, identity_json, status, head_revision, producer_head_revision);
  CREATE TABLE bpmn_platform.operate_flow_node_occurrence_batches (process_instance_id, from_revision, through_revision, command_id, batch_json, PRIMARY KEY (process_instance_id, from_revision));
  CREATE TABLE bpmn_platform.operate_flow_node_occurrences (
    hosting_process_instance_id, start_revision, start_index, occurrence_json, PRIMARY KEY (hosting_process_instance_id, start_revision, start_index)
  );
  CREATE TABLE bpmn_platform.operate_step_contributions (process_instance_id PRIMARY KEY, contribution_json);
  CREATE TABLE bpmn_platform.operate_step_population_totals (
    process_id, definition_version, source_sha256, instances, stopped_by_engine, ended_outside_engine, stopped_unknown, without_steps, with_gap, released,
    PRIMARY KEY (process_id, definition_version, source_sha256)
  );
  CREATE TABLE bpmn_platform.operate_step_totals (
    process_id, definition_version, source_sha256, element_id, open_count, completed_count, cancelled_count, PRIMARY KEY (process_id, definition_version, source_sha256, element_id)
  );
  CREATE TABLE bpmn_platform.operate_business_keys (hosting_process_instance_id BLOB REFERENCES operate_process_instances (process_instance_id), process_instance_id, process_id, business_key, PRIMARY KEY (hosting_process_instance_id, process_instance_id));
  CREATE TABLE bpmn_platform.operate_reading_wishes (process_instance_id PRIMARY KEY, asked_at_epoch_ms);
  CREATE TABLE bpmn_platform.recovery_leases (family, item_key, state, next_attempt_at, lease_expires_at, attempt_count, lease_token, worker_id, failure_code, failure_evidence);
  INSERT INTO bpmn_platform.work_audit_source_head VALUES (true, 0);
  INSERT INTO bpmn_platform.operate_incident_action_audit_source_head VALUES (true, 0);
  INSERT INTO bpmn_platform.work_snapshot_control VALUES (true, 0, 0);
  INSERT INTO bpmn_platform.operate_incident_snapshot_control VALUES (true, 0, 0);
`;

const booleans: ReadonlySet<string> = new Set([
  "has_begun", "fresh", "known_absent", "outage", "delivered", "is_closed", "is_unknown", "is_note_due", "is_over", "is_lost", "is_execution_whole", "are_steps_whole", "is_step_open_after_end",
  "is_execution_given_up", "are_steps_given_up", "is_unknown_to_engine", "lies_around", "has_part", "reading_owed", "stands_back", "lacks_keys", "is_read", "is_named", "has_earlier_part",
]);
const documents: ReadonlySet<string> = new Set(["later_actions", "execution_batches", "execution_records", "open_occurrence_rows", "execution_gaps", "export_size"]);

export async function sqlitePlatform(): Promise<PostgresqlRuntime> {
  const database = new DatabaseSync(":memory:");
  database.function("now_ms", () => BigInt(Date.now()));
  // The bytes of a text in UTF-8, whose number the export is told. SQLite holds its texts in that encoding.
  // It chooses its plans itself.
  database.function("set_config", (_name, value, _isLocal) => value);
  database.function("getdatabaseencoding", () => "UTF8");
  database.function("convert_to", (value, _encoding) => value === null ? null : Buffer.from(String(value)));
  database.function("encode", (value, _form) => Buffer.from(value as Uint8Array).toString("hex"));
  database.function("starts_with", (value, start) => value === null || start === null ? null : Number(String(value).startsWith(String(start))));
  for (const [name, choose] of [["greatest", Math.max], ["least", Math.min]] as const) {
    database.function(name, { varargs: true, deterministic: true }, (...values) => {
      const known = values.filter((value) => value !== null).map(Number);
      // Of whole numbers PostgreSQL answers a whole one, and SQLite would take a number of the program for a fraction.
      return known.length === 0 ? null : asSqlite(choose(...known));
    });
  }
  database.function("bounded", { deterministic: true }, (name) => {
    const bytes = name as Uint8Array | null;
    return bytes === null || bytes.length <= 232 ? bytes : Buffer.concat([bytes.subarray(0, 200), createHash("sha256").update(bytes).digest()]);
  });
  database.exec(`ATTACH ':memory:' AS bpmn_platform; ${earlier}`);
  const files = await readdir(migrations);
  for (const [number, wanted] of [["0047", /instance_action_heads/u], ["0052", /./u], ["0065", /lost_instance_records/u]] as const) {
    const text = await readFile(new URL(files.find((name) => name.startsWith(`${number}_`))!, migrations), "utf8");
    for (const [statement, named] of text.matchAll(/^CREATE (?:OR REPLACE )?(?:TABLE|VIEW) bpmn_platform\.([a-z_]+)[\s\S]*?;$/gmu)) {
      // SQLite looks for the table of a foreign key in the database of the one that has it, and allows no other name.
      if (wanted.test(named!)) database.exec(inSqlite(statement).replaceAll("REFERENCES bpmn_platform.", "REFERENCES ").replace("OR REPLACE ", ""));
    }
  }

  // SQLite stores no calculated column that is added later, but it calculates one.
  const due = await readFile(new URL(files.find((name) => name.startsWith("0056_"))!, migrations), "utf8");
  database.exec(inSqlite(due.match(/^ALTER TABLE bpmn_platform\.instance_(?:readings|look)\n[\s\S]*?;$/gmu)!.join("\n")).replace("STORED;", "VIRTUAL;"));

  // The column that a later migration added; SQLite takes no constraint after that, so its rule on unread instances is not repeated.
  const operateMigrations = new URL("../../../../modules/operate/migrations/", import.meta.url);
  const added = (await readdir(operateMigrations)).find((name) => name.startsWith("0053_"))!;
  database.exec(inSqlite(/^ALTER TABLE bpmn_platform\.operate_instance_readings\n  ADD COLUMN [\s\S]*?;$/mu.exec(await readFile(new URL(added, operateMigrations), "utf8"))![0]));

  // Of the columns beside the tasks the names and their conditions. SQLite adds none that must have a value.
  const pages = await readFile(new URL(files.find((name) => name.startsWith("0067_"))!, migrations), "utf8");
  const ends = await readFile(new URL(files.find((name) => name.startsWith("0068_"))!, migrations), "utf8");
  for (const text of [pages, ends]) database.exec(inSqlite(/^ALTER TABLE bpmn_platform\.instance_look ADD COLUMN .*;$/mu.exec(text)![0]));
  for (const [, column, generated, condition] of pages.matchAll(/^  ADD COLUMN ([a-z_]+) [^\n]*?(?:GENERATED ALWAYS AS \((.*)\) STORED|(CHECK \(.*\)))?[,;]$/gmu)) {
    // SQLite joins bytes to a text, so the long names are for a function here.
    const as = generated?.replace(/^CASE WHEN octet_length\((\w+)\) <= 232 THEN \1 ELSE substr\(\1, 1, 200\) \|\| sha256\(\1\) END$/u, "bounded($1)");
    database.exec(`ALTER TABLE bpmn_platform.work_open_tasks ADD COLUMN ${column!}${as === undefined ? ` ${condition ?? ""}` : ` GENERATED ALWAYS AS (${as}) VIRTUAL`}`);
  }

  const query = async ({ text, values = [] }: PostgresqlQuery) => {
    const parameters: Record<string, SQLInputValue> = {};
    const columns: string[] = [];
    let statement = inSqlite(text);
    for (const [index, value] of values.entries()) {
      const name = `$${String(index + 1)}`;
      if (Array.isArray(value)) columns.push(name);
      else if (new RegExp(`\\${name}(?![0-9])`, "u").test(statement)) parameters[name] = asSqlite(value);
    }
    if (columns.length > 0) {
      // SQLite has no arrays, so theirs are the columns of a table, the shorter ones with nothing in their last rows.
      const given = columns.map((name) => values[Number(name.slice(1)) - 1] as readonly SQLInputValue[]);
      const longest = Math.max(...given.map(({ length }) => length));
      const arrays = given.map((array) => Array.from({ length: longest }, (_, row) => array[row] ?? null));
      database.exec(`DROP TABLE IF EXISTS temp.given; CREATE TEMP TABLE given (${columns.map((_, index) => `c${String(index)}`).toString()})`);
      for (const row of arrays[0]!.keys()) {
        database.prepare(`INSERT INTO temp.given VALUES (${columns.map(() => "?").toString()})`).run(...arrays.map((column) => asSqlite(column[row]!)));
      }
      // Nor does it know a subquery that looks at the rows before it, so each key is looked for among the pairs.
      statement = statement.replace(/SELECT of_group\.\* FROM (?:unnest\([^)]*\)|(\w+)) AS mine \(id\)\s+CROSS JOIN LATERAL \(([\s\S]*?) ORDER BY [^()]*? LIMIT \$[12]\) AS of_group/gu,
        (_, named: string | undefined, ofOne: string) => ofOne.replace("= mine.id", `IN (SELECT ${named === undefined ? "c0 FROM temp.given" : `id FROM ${named}`})`));
      statement = statement.replace(/SELECT kept\.\* FROM (unnest\([^)]*\)) AS asked \(hosting, own\)\s+CROSS JOIN LATERAL \(\s*(SELECT[\s\S]*?)\s+WHERE[\s\S]*?\) AS kept/u,
        "$2 WHERE (hosting_process_instance_id, process_instance_id) IN (SELECT asked.* FROM $1 AS asked)")
        .replace(/unnest\([^)]*\)/u, "temp.given").replaceAll(/= ANY \((\$\d+)[^)]*\)/gu, (_, name: string) => {
          const column = `c${String(columns.indexOf(name))}`;
          return `IN (SELECT ${column} FROM temp.given WHERE ${column} IS NOT NULL)`;
        });
    }
    // SQLite changes no table inside WITH, so the number is taken first and given to the statement that wants it.
    const numbered = /^\s*WITH (\w+) AS \((\s*UPDATE [^$]*?RETURNING (\w+)\s*)\)\s*(INSERT [\s\S]*)$/u.exec(statement);
    if (numbered !== null) {
      const [, name, update, column, insert] = numbered as unknown as readonly [string, string, string, string, string];
      const taken = database.prepare(update).get();
      if (taken === undefined) return { rows: [], rowCount: 0 };
      statement = insert.replace(`FROM ${name}`, `FROM (SELECT ${String(taken[column])} AS ${column}) AS ${name}`);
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
  const runtime: PostgresqlRuntime = {
    ...session, transaction,
    withDedicatedSession: async (run) => await run(session),
    databaseClockEpochMs: async () => Date.now(),
    close: async () => { database.close(); },
  };
  // The methods of the real runtime belong to its class, so a copy made with `...` has none of them; nor has one of this.
  return Object.create(runtime) as PostgresqlRuntime;
}

/** A number of the program would be stored as a fraction, `1.0`, also where it is none. */
function asSqlite(value: unknown): SQLInputValue {
  return typeof value === "boolean" || Number.isSafeInteger(value) ? BigInt(value as boolean | number) : value as SQLInputValue;
}

function inSqlite(text: string): string {
  return text
    // PostgreSQL gives 64 bits as text, and a cast column keeps its name.
    .replaceAll(/^(\s*(?:[a-z_]+\.)?([a-z_]+)::text)(?=,?$)/gmu, "$1 AS $2")
    .replaceAll(/\b((?:[a-z_]+\.)?[a-z_]+)::text\b/gu, "CAST($1 AS TEXT)")
    // SQLite takes no NULL as a limit, and reads a negative one as none.
    .replaceAll(/\bLIMIT CASE WHEN (\S+) THEN NULL::bigint ELSE\b/gu, "LIMIT CASE WHEN $1 THEN -1 ELSE")
    .replaceAll(/::[a-z]+(?:\[\])?/gu, "").replaceAll(/\bposition\(('[^']*') in ([a-z_.]+)\)/gu, "instr($2, $1)")
    .replaceAll(/floor\(extract\(epoch FROM (?:statement|clock)_timestamp\(\)\) \* 1000\)/gu, "now_ms()")
    .replaceAll(/(?:statement|clock)_timestamp\(\)/gu, "now_ms()").replaceAll(/\binterval '(\d+) milliseconds'/gu, "$1").replaceAll("to_timestamp(0)", "0")
    // SQLite knows no such subquery and needs none: it finds the rows by their key.
    .replaceAll(/LEFT JOIN LATERAL \(SELECT \* FROM (\S+) AS (\w+) WHERE ([^()]*) OFFSET 0\) AS \2 ON true/gu, "LEFT JOIN $1 AS $2 ON $3")
    .replaceAll(" OFFSET 0)", ")")
    // It goes from no row of a recursion on to the next one of a table by its order, so it takes all holders at once.
    .replace(/WITH RECURSIVE named AS \([\s\S]*\)\s+(SELECT holder_key, holder) FROM named/u, "$1 FROM bpmn_platform.work_open_tasks WHERE holder_key IS NOT NULL GROUP BY holder_key")
    .replaceAll("''::bytea", "x''").replaceAll("decode(repeat('ff', 3000), 'hex')", `x'${"ff".repeat(3_000)}'`)
    .replaceAll(/= ANY \(ARRAY\(([\s\S]*?) FOR UPDATE\)\)/gu, "IN ($1)")
    .replaceAll(/= ANY \(\(SELECT ARRAY\[('[^']*')\]\)\)/gu, "= $1")
    .replaceAll("strpos(", "instr(").replaceAll("jsonb_agg(", "json_group_array(").replaceAll("jsonb_build_object(", "json_object(").replaceAll("jsonb_build_array(", "json_array(")
    .replaceAll(/\bFOR (?:UPDATE|(?:KEY )?SHARE)\b(?: OF [a-z_]+)?(?: SKIP LOCKED)?/gu, "");
}

function asPostgresql(name: string, value: unknown): unknown {
  if (value instanceof Uint8Array) return Buffer.from(value);
  if (value !== null && booleans.has(name)) return value === 1;
  if (value === null || !documents.has(name)) return value;
  const document = JSON.parse(String(value)) as unknown;
  // A truth value of a table is a number here, also within a document.
  return name === "execution_gaps" ? (document as { early: unknown }[]).map((gap) => ({ ...gap, early: gap.early === 1 })) : document;
}
