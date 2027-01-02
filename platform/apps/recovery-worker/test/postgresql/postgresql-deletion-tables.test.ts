/** That every table which has something of an ended instance is cleared, over the schema as the migrations leave it. A new table fails here until somebody decides. */
import assert from "node:assert/strict";
import { after, before, test } from "node:test";

import { DefinitionsRecoveryFamily, encodeDefinitionsRecoveryCandidateKey } from "@bpmn-lean/platform-definitions";

import { migratedDatabase } from "../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { deletionStore, letItBeTurnedOn } from "../support/deletion-store.ts";

const { clearDeletions, clearedTables } = await import(new URL("../../dist/deletion-clearing.js", import.meta.url).href) as typeof import("../../src/deletion-clearing.ts");

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;

/** What stays of the start of an instance, and what is taken out of it. */
const note = {
  kept: ["process_instance_id", "public_instance_json", "work_locator", "state", "operate_pending", "work_pending", "deleted_at_epoch_ms", "deleted_after_days"],
  emptied: ["direct_intent_json", "direct_start_command", "starter_kind", "started_by"],
};

/** The tables that keep their rows, each with its columns that name an instance, an action or a person, and why these stay. */
const staying: Readonly<Record<string, readonly [columns: readonly string[], why: string]>> = {
  action_history_checks: [[], "the daily check of a whole history"],
  action_history_marks: [[], "the numbers of the deleted entries"],
  audit_incident_sink_head: [[], "the last number"],
  audit_work_sink_head: [[], "the last number"],
  definition_decision_files: [[], "a file of a version"],
  definition_diagram_presentations: [[], "a file of a version"],
  definition_engine_deployments: [[], "a version in the engine"],
  definition_engine_registrations: [[], "a version in the engine"],
  definition_history_days: [[], "the days of a version"],
  definition_newest_processes: [[], "a version"],
  definition_processes: [[], "a version"],
  definition_reached_processes: [[], "a version"],
  definition_schedules: [["process_instance_id", "process_locator"], "a planned start belongs to its version, and names the instance that it began"],
  definition_timer_start_marks: [["actor_id"], "who marked a missed start of a version as done"],
  definition_timer_starts: [["set_by_actor"], "who set the timer of a version"],
  definition_version_heads: [[], "the last number"],
  definition_versions: [[], "a version"],
  engine_silence: [[], "one row for the installation"],
  exact_artifacts: [[], "the files of versions"],
  instance_look: [[], "one row for the installation"],
  operate_deleted_instances: [[], "how many of a version were deleted"],
  operate_engine_population: [[], "one row for the installation"],
  operate_history_deletion_changes: [["actor_id"], "who set the deletion"],
  operate_history_deletion_count: [[], "one row for the installation"],
  operate_history_deletion_rest: [[], "one row for the installation"],
  operate_incident_action_audit_source_head: [[], "the last number"],
  operate_incident_snapshot_control: [[], "one row for the installation"],
  operate_instance_releases: [["actor_id"], "who released how many instances at once, without their names"],
  operate_instance_search: [[], "one row for the installation"],
  operate_short_instance_search: [[], "one row for the installation"],
  operate_step_population_totals: [[], "the sums of a version"],
  operate_step_totals: [[], "the sums of a version"],
  operate_unrecorded_deployments: [[], "a version in the engine"],
  work_audit_source_head: [[], "the last number"],
  work_snapshot_control: [[], "one row for the installation"],
};
/** What a name of a column tells of an instance, an action on it or a person. */
const tellsOfSomebody = /(?:instance_id|locator|action_id|command_id|publication_id|event_id|workflow_id|business_key|actor|started_by|_by_actor)/u;
/** An event of the model, which is no entry of a history. */
const ofTheModel = /^(?:timer_)?start_event_id$/u;

if (baseUrl === undefined) {
  test("the tables of an ended instance require the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const database = migratedDatabase(baseUrl, "deletion-tables");
  const { runtime } = database;
  const { ask, unchecked, set, keep } = deletionStore(runtime);
  let columns: ReadonlyMap<string, readonly Readonly<{ name: string; type: string }>[]>;
  before(async () => {
    await database.createMigrated();
    await ask(letItBeTurnedOn);
    const rows = await ask(`
      SELECT held.table_name::text AS table, held.column_name::text AS name, held.data_type::text AS type
      FROM information_schema.columns AS held JOIN information_schema.tables AS stored USING (table_schema, table_name)
      WHERE held.table_schema = 'bpmn_platform' AND stored.table_type = 'BASE TABLE' AND held.is_identity = 'NO' AND held.is_generated = 'NEVER' ORDER BY held.table_name, held.ordinal_position
    `);
    columns = new Map([...Map.groupBy(rows, ({ table }) => String(table))].map(([table, own]) => [table, own.map(({ name, type }) => ({ name: String(name), type: String(type) }))]));
  });
  after(async () => { await database.drop(); });

  test("every table is cleared with its instance, or it is named here why it is not", () => {
    const unnamed = [...columns.keys()].filter((table) => !clearedTables.includes(table) && table !== "confirmed_process_instances" && !Object.hasOwn(staying, table));
    assert.deepEqual(unnamed, [], "tables of which nobody decided what becomes of them when an instance is deleted");
    assert.deepEqual([...clearedTables, ...Object.keys(staying)].filter((table) => !columns.has(table)), [], "tables that are no more");
    assert.deepEqual([clearedTables.filter((table) => Object.hasOwn(staying, table)), new Set(clearedTables).size], [[], clearedTables.length]);
    for (const [table, [named]] of Object.entries(staying)) {
      assert.deepEqual(columns.get(table)!.map(({ name }) => name).filter((name) => tellsOfSomebody.test(name) && !ofTheModel.test(name)), named, table);
    }
    assert.deepEqual(columns.get("confirmed_process_instances")!.map(({ name }) => name).toSorted(), [...note.kept, ...note.emptied].toSorted());
  });

  test("each cleared table is found by its instance without reading the others, and is cleaned up soon", async () => {
    const indexed = await ask(`
      SELECT of.relname::text AS table, held.attname::text AS column FROM pg_index AS own JOIN pg_class AS of ON of.oid = own.indrelid
      JOIN pg_attribute AS held ON held.attrelid = own.indrelid AND held.attnum = own.indkey[0]
      WHERE of.relnamespace = 'bpmn_platform'::regnamespace AND own.indisvalid AND (own.indpred IS NULL OR pg_get_expr(own.indpred, own.indrelid) = '(' || held.attname || ' IS NOT NULL)')
    `);
    // These two have a key of their own kind, by which the rows go together with what they are about.
    const byInstance = clearedTables.filter((table) => !["recovery_leases", "action_history_damage"].includes(table));
    assert.deepEqual(byInstance.filter((table) => !indexed.some((index) => index.table === table && /^(?:hosting_|named_)?process_instance_id$/u.test(String(index.column)))), []);
    const references = await ask(`
      SELECT referring.relname::text AS table, held.attname::text AS column, referred.relname::text AS to
      FROM pg_constraint AS key JOIN pg_class AS referring ON referring.oid = key.conrelid JOIN pg_class AS referred ON referred.oid = key.confrelid
      JOIN pg_attribute AS held ON held.attrelid = key.conrelid AND held.attnum = key.conkey[1]
      WHERE key.contype = 'f' AND referring.relnamespace = 'bpmn_platform'::regnamespace
    `);
    for (const { table, column, to } of references.filter((reference) => clearedTables.includes(String(reference.to)))) {
      assert.ok(indexed.some((index) => index.table === table && index.column === column), `${String(table)} is read whole for each row of ${String(to)} that goes`);
    }
    const late = await ask(`
      SELECT relname::text AS table FROM pg_class
      WHERE relnamespace = 'bpmn_platform'::regnamespace AND relname = ANY($1::text[]) AND NOT COALESCE('autovacuum_vacuum_scale_factor=0.01' = ANY (reloptions), false) ORDER BY relname
    `, [...clearedTables, "confirmed_process_instances"]);
    assert.deepEqual(late, []);
  });

  /** Of what the values of a row depend on. Every other value names the instance or is its number. */
  const meaning: Readonly<Record<string, Readonly<Record<string, unknown>>>> = {
    operate_process_instances: { observation: "deleted", counted: true, definition_version: 1, process_id: Buffer.from("process"), deletion_held: false, clearing_began: false, deleted_at_epoch_ms: 1, ended_at_epoch_ms: 1 },
    work_processes: { observation: "deleted" },
    confirmed_process_instances: { state: "deleted", operate_pending: false, work_pending: false },
    operate_sent_commands: { kind: "message" },
    action_history_damage: { history: "work" },
  };
  const valueOf = (type: string, id: string, number: number): unknown => {
    switch (type) {
      case "bytea": return Buffer.from(id);
      case "text": return `of ${id}`;
      case "jsonb": return JSON.stringify({ of: id });
      case "bigint": case "integer": return number;
      case "boolean": return true;
      case "timestamp with time zone": return new Date(1);
      case "uuid": return `00000000-0000-4000-8000-${String(number).padStart(12, "0")}`;
      default: return assert.fail(`no value of the type ${type} is known here`);
    }
  };
  const store = async (table: string, id: string, number: number, own: Readonly<Record<string, unknown>> = {}) => {
    const held = columns.get(table)!;
    await unchecked(`INSERT INTO bpmn_platform.${table} (${held.map(({ name }) => name).toString()}) VALUES (${held.map(({ type }, index) => `$${String(index + 1)}::${type}`).toString()})`,
      ...held.map(({ name, type }) => ({ ...meaning[table], ...own })[name] ?? valueOf(type, id, number)));
  };
  const leasesOf = (id: string) => [
    ...["instances.reading", "operate.step-statistics", "operate.incident-action", "work.completion"].map((family) => [family, Buffer.from(id)] as const),
    ...[DefinitionsRecoveryFamily.ConfirmedRegistration, DefinitionsRecoveryFamily.DirectStart].map((family) => [family, encodeDefinitionsRecoveryCandidateKey({ family, processInstanceId: id })] as const),
    [DefinitionsRecoveryFamily.MessageStart, encodeDefinitionsRecoveryCandidateKey({ family: DefinitionsRecoveryFamily.MessageStart, publicationId: id })] as const,
  ];
  /** How many rows of each table tell of the instance. */
  const told = async (id: string) => {
    const found = await Promise.all([...columns.keys()].map(async (table) => {
      const [row] = await ask(`SELECT count(*)::integer AS rows FROM bpmn_platform.${table} AS held WHERE position($1 IN held::text) > 0 OR position($2 IN held::text) > 0`, id, Buffer.from(id).toString("hex"));
      return [table, Number(row!.rows)] as const;
    }));
    return Object.fromEntries(found.filter(([, rows]) => rows > 0));
  };

  test("nothing of a deleted instance is left but the note of its start, and the one beside it keeps every row", async () => {
    // What the values mean is of no account here, and a row in every table says more than one of each kind that is allowed.
    for (const { table, name } of await ask(`
      SELECT of.relname::text AS table, held.conname::text AS name FROM pg_constraint AS held JOIN pg_class AS of ON of.oid = held.conrelid
      WHERE held.contype = 'c' AND of.relnamespace = 'bpmn_platform'::regnamespace AND of.relname = ANY($1::text[])
    `, [...clearedTables, "confirmed_process_instances"])) await ask(`ALTER TABLE bpmn_platform.${String(table)} DROP CONSTRAINT "${String(name)}"`);
    for (const [number, id] of ["goes-away", "stays-here"].entries()) {
      for (const table of [...clearedTables.filter((name) => name !== "recovery_leases"), "confirmed_process_instances"]) await store(table, id, number + 1);
      for (const [family, itemKey] of leasesOf(id)) await store("recovery_leases", id, number + 1, { family, item_key: Buffer.from(itemKey) });
    }
    await ask("UPDATE bpmn_platform.operate_process_instances SET observation = 'closed', deleted_at_epoch_ms = NULL WHERE process_instance_id = 'stays-here'::bytea");
    await keep("days", 1);
    await set(true);
    const earlier = { gone: await told("goes-away"), stays: await told("stays-here") };
    const everywhere = [...clearedTables, "confirmed_process_instances"].toSorted();
    assert.deepEqual([Object.keys(earlier.gone).toSorted(), Object.keys(earlier.stays).toSorted()], [everywhere, everywhere]);

    const cleared = await runtime.transaction(async (session) => await clearDeletions(session, { only: null, onPicked: () => undefined, retentionMs: 86_400_000 }));
    assert.deepEqual([cleared.cleared, cleared.cameBack, cleared.heldBack, cleared.hasMore], [1, 0, 0, false]);
    assert.deepEqual(await told("goes-away"), { confirmed_process_instances: 1 });
    assert.deepEqual(await told("stays-here"), earlier.stays);
    const [left] = await ask(`SELECT ${note.emptied.toString()} FROM bpmn_platform.confirmed_process_instances WHERE process_instance_id = 'goes-away'::bytea`);
    assert.deepEqual(left, Object.fromEntries(note.emptied.map((name) => [name, null])));
    assert.deepEqual(await ask("SELECT history, thousand::integer AS thousand, position(B'1' IN deleted) AS first, bit_count(deleted)::integer AS deleted FROM bpmn_platform.action_history_marks ORDER BY history"),
      ["incident", "work"].map((history) => ({ history, thousand: 0, first: 1, deleted: 1 })));
    assert.deepEqual(await ask("SELECT convert_from(process_id, 'UTF8') AS process, definition_version::integer AS version, deleted::integer AS deleted FROM bpmn_platform.operate_deleted_instances"), [{ process: "process", version: 1, deleted: 1 }]);
  });
}
