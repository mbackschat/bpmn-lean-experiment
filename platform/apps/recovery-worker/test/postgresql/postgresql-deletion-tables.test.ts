/** That every table which has something of an ended instance is cleared, over the schema as the migrations leave it. A new table fails here until somebody decides. */
import assert from "node:assert/strict";
import { after, before, test } from "node:test";

import { DefinitionsRecoveryFamily, encodeDefinitionsRecoveryCandidateKey } from "@bpmn-lean/platform-definitions";

import { migratedDatabase } from "../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { deletionStore, letItBeTurnedOn } from "../support/deletion-store.ts";

const { recoveryWorkerFamilies } = await import(new URL("../../dist/family-loops.js", import.meta.url).href) as typeof import("../../src/family-loops.ts");
const { clearDeletions, clearedTables } = await import(new URL("../../dist/deletion-clearing.js", import.meta.url).href) as typeof import("../../src/deletion-clearing.ts");

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;

/** What stays of the start of an instance, and what is taken out of it. */
const note = {
  kept: ["process_instance_id", "public_instance_json", "work_locator", "state", "operate_pending", "work_pending", "deleted_at_epoch_ms", "deleted_after_days"],
  emptied: ["direct_intent_json", "direct_start_command", "starter_kind", "started_by"],
};

/** The tables that keep their rows, each with all its columns and why it stays, also with what names an instance or a person. A new column may name one, too. */
const staying: Readonly<Record<string, readonly [columns: string, why: string]>> = {
  action_history_checks: ["history began_at_epoch_ms through_ordinal checked_ordinal found_damaged found_missing result_at_epoch_ms result_entries result_damaged result_missing result_compared result_began_at_epoch_ms counting result_index_losses result_uncounted_tables", "the daily check of a whole history"],
  action_history_marks: ["history thousand deleted last_deleted_at_epoch_ms", "the numbers of the deleted entries"],
  audit_incident_sink_head: ["singleton head", "the last number"],
  audit_work_sink_head: ["singleton head", "the last number"],
  definition_decision_files: ["process_id version name sha256 byte_length decisions_json", "a file of a version"],
  definition_diagram_presentations: ["schema_epoch source_sha256 effective_generator_sha256 diagram_interchange_sha256 presentation_sha256 generator_id generator_version diagram_interchange_xml", "a file of a version"],
  definition_engine_deployments: ["first_run_id process_id version deployment_id", "a version in the engine"],
  definition_engine_registrations: ["process_id version state refusal_code", "a version in the engine"],
  definition_history_days: ["process_id version kind days stated read_again_at_epoch_ms", "the days of a version"],
  definition_newest_processes: ["name number process_id version", "a version"],
  definition_processes: ["process_id version saved_order declared_json called_json engine_versions_json calls_json direct_json refusal_json", "a version"],
  definition_reached_processes: ["process_id version caller caller_number called called_number", "a version"],
  definition_schedules: ["process_id version schedule_id source_kind source_id source_sha256 source_byte_length source_declared_encoding source_decoded_as source_overlay_id source_overlay_sha256 semantic_profile start_capabilities_json timer_start_event_id timer_duration_ms due_at process_instance_id host_schedule_id state cleanup_complete cancellation_origin process_locator refusal_code", "a planned start belongs to its version, and names the instance that it began"],
  definition_timer_start_marks: ["process_id version reason refusal count actor_id at_epoch_ms", "who marked a missed start of a version as done"],
  definition_timer_starts: ["process_id version start_event_id schedule_json wanted revision set_by set_by_actor set_from_version set_at_epoch_ms confirmed begins_held engine_state engine_timer_json next_due_epoch_ms read_at_epoch_ms engine_lacks needs_attention writes", "who set the timer of a version"],
  definition_version_heads: ["process_id next_version", "the last number"],
  definition_versions: ["process_id version source_kind source_id source_sha256 source_byte_length source_declared_encoding source_decoded_as source_overlay_id source_overlay_sha256 semantic_profile start_capabilities_json human_task_catalog_json", "a version"],
  engine_silence: ["singleton since_epoch_ms", "one row for the installation"],
  exact_artifacts: ["sha256 byte_length bytes", "the files of versions"],
  instance_look: ["singleton began_at_epoch_ms rests_until_epoch_ms unshown_since_epoch_ms put_back_at_epoch_ms turn_at_epoch_ms deleted_readings noted_since_epoch_ms", "one row for the installation"],
  operate_deleted_instances: ["process_id definition_version deleted", "how many of a version were deleted"],
  operate_engine_population: ["singleton revision looked_at_epoch_ms first_run_id recorded_at_epoch_ms same_since_epoch_ms seen_run_started_at_epoch_ms seen_history_length seen_at_epoch_ms older_since_epoch_ms", "one row for the installation"],
  operate_history_deletion_changes: ["revision actor_id changed_at_epoch_ms is_on default_days deletes_from_epoch_ms", "who set the deletion"],
  operate_history_deletion_count: ["singleton counted_at_epoch_ms revision due due_soon without_days not_understood not_understood_versions_json not_read not_read_versions_json not_whole", "one row for the installation"],
  operate_history_deletion_rest: ["singleton rests_until_epoch_ms", "one row for the installation"],
  operate_incident_action_audit_source_head: ["singleton head", "the last number"],
  operate_incident_snapshot_control: ["singleton population_head settled_losses", "one row for the installation"],
  operate_instance_releases: ["release_id actor_id recorded_at_epoch_ms first_run_id temporal_put_back instances", "who released how many instances at once, without their names"],
  operate_instance_search: ["singleton revision rests_until_epoch_ms first_run_id searched_to_epoch_ms daily_at_epoch_ms foreign_workflows away round_began_at_epoch_ms round_from_epoch_ms round_page round_foreign_workflows", "one row for the installation"],
  operate_short_instance_search: ["singleton rests_until_epoch_ms", "one row for the installation"],
  operate_step_population_totals: ["process_id definition_version source_sha256 instances stopped_by_engine ended_outside_engine stopped_unknown without_steps with_gap released", "the sums of a version"],
  operate_step_totals: ["process_id definition_version source_sha256 element_id open_count completed_count cancelled_count", "the sums of a version"],
  operate_unrecorded_deployments: ["deployment_id process_id source_sha256", "a version in the engine"],
  work_audit_source_head: ["singleton head", "the last number"],
  work_snapshot_control: ["singleton population_head settled_losses", "one row for the installation"],
};
/** Of what the item of a recovery family is. Only the leases of an instance, or of something that goes with it, are removed with it. */
const itemsOf: Readonly<Record<string, "instance" | "action" | "publication" | "version" | "one item">> = {
  "definitions.engine-registration": "version", "definitions.confirmed-registration": "instance", "definitions.direct-start": "instance", "definitions.schedule": "version",
  "definitions.message-start": "publication", "definitions.timer-start": "version", "definitions.history-days": "version", "operate.incident-action": "action",
  "operate.incident-audit": "one item", "operate.step-statistics": "instance", "operate.engine-population": "one item", "operate.instance-search": "one item",
  "operate.sent-messages": "one item", "operate.history-deletion": "one item", "operate.instance-deletion": "one item", "work.audit": "one item", "work.completion": "action",
  "instances.look": "one item", "instances.reading": "instance", "actions.history-check": "one item",
};
/** The column with the instance that a row belongs to. Any other names one that calls it or that it calls. */
const ownerOf = (names: readonly string[]): string | undefined => ["hosting_process_instance_id", "named_process_instance_id", "process_instance_id"].find((name) => names.includes(name));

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
  const namesOf = (table: string) => columns.get(table)!.map(({ name }) => name);

  test("every table is cleared with its instance, or it is named here why it is not", () => {
    const unnamed = [...columns.keys()].filter((table) => !clearedTables.includes(table) && table !== "confirmed_process_instances" && !Object.hasOwn(staying, table));
    assert.deepEqual(unnamed, [], "tables of which nobody decided what becomes of them when an instance is deleted");
    assert.deepEqual([...clearedTables, ...Object.keys(staying)].filter((table) => !columns.has(table)), [], "tables that are no more");
    assert.deepEqual([clearedTables.filter((table) => Object.hasOwn(staying, table)), new Set(clearedTables).size], [[], clearedTables.length]);
    for (const [table, [named]] of Object.entries(staying)) assert.deepEqual(namesOf(table).toSorted(), named.split(" ").toSorted(), table);
    assert.deepEqual(namesOf("confirmed_process_instances").toSorted(), [...note.kept, ...note.emptied].toSorted());
    assert.deepEqual(Object.keys(itemsOf).toSorted(), recoveryWorkerFamilies.toSorted(), "the families of which nobody decided what becomes of their leases");
  });

  test("each cleared table is found by its instance without reading the others, and is cleaned up soon", async () => {
    const indexed = await ask(`
      SELECT of.relname::text AS table, held.attname::text AS column FROM pg_index AS own JOIN pg_class AS of ON of.oid = own.indrelid
      JOIN pg_attribute AS held ON held.attrelid = own.indrelid AND held.attnum = own.indkey[0]
      WHERE of.relnamespace = 'bpmn_platform'::regnamespace AND own.indisvalid AND (own.indpred IS NULL OR pg_get_expr(own.indpred, own.indrelid) = '(' || held.attname || ' IS NOT NULL)')
    `);
    // These two have a key of their own kind, by which the rows go together with what they are about.
    const byInstance = clearedTables.filter((table) => !["recovery_leases", "action_history_damage"].includes(table));
    assert.deepEqual(byInstance.filter((table) => !indexed.some((index) => index.table === table && index.column === ownerOf(namesOf(table)))), []);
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
    const sinks = await ask("SELECT relname::text AS table FROM pg_class WHERE relnamespace = 'bpmn_platform'::regnamespace AND 'autovacuum_vacuum_insert_scale_factor=0.01' = ANY (reloptions) ORDER BY relname");
    assert.deepEqual(sinks.map(({ table }) => table), ["audit_incident_events", "audit_work_events"], "PostgreSQL looks at new entries soon, so that their indexes alone can answer");
  });

  /** Of what the values of a row depend on. Every other value names its instance and its column, or is the number of the instance. */
  const meaning: Readonly<Record<string, Readonly<Record<string, unknown>>>> = {
    operate_process_instances: { observation: "deleted", counted: true, definition_version: 1, process_id: Buffer.from("process"), deletion_held: false, clearing_began: false, deleted_at_epoch_ms: 1, ended_at_epoch_ms: 1 },
    work_processes: { observation: "deleted" },
    confirmed_process_instances: { state: "deleted", operate_pending: false, work_pending: false },
    operate_sent_commands: { kind: "message" },
    action_history_damage: { history: "work" },
  };
  const valueOf = (type: string, text: string, number: number): unknown => {
    switch (type) {
      case "bytea": return Buffer.from(text);
      case "text": return `of ${text}`;
      case "jsonb": return JSON.stringify({ of: text });
      case "bigint": case "integer": return number;
      case "boolean": return true;
      case "timestamp with time zone": return new Date(1);
      case "uuid": return `00000000-0000-4000-8000-${String(number).padStart(12, "0")}`;
      default: return assert.fail(`no value of the type ${type} is known here`);
    }
  };
  const store = async (table: string, id: string, number: number, own: Readonly<Record<string, unknown>> = {}) => {
    const held = columns.get(table)!;
    const owner = ownerOf(namesOf(table));
    await unchecked(`INSERT INTO bpmn_platform.${table} (${held.map(({ name }) => name).toString()}) VALUES (${held.map(({ type }, index) => `$${String(index + 1)}::${type}`).toString()})`,
      ...held.map(({ name, type }) => ({ ...meaning[table], ...own })[name] ?? valueOf(type, name === owner ? id : `${id} ${name}`, number)));
  };
  const leasesOf = (id: string) => recoveryWorkerFamilies.flatMap((family): readonly (readonly [family: string, itemKey: Uint8Array])[] => {
    switch (itemsOf[family]) {
      case "instance": return [[family, family === DefinitionsRecoveryFamily.ConfirmedRegistration || family === DefinitionsRecoveryFamily.DirectStart
        ? encodeDefinitionsRecoveryCandidateKey({ family, processInstanceId: id }) : Buffer.from(id)]];
      case "action": return [[family, Buffer.from(`${id} action_id`)]];
      case "publication": return [[family, encodeDefinitionsRecoveryCandidateKey({ family: DefinitionsRecoveryFamily.MessageStart, publicationId: `${id} publication_id` })]];
      default: return [];
    }
  });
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
    // A row belongs to one instance and may name another, such as the caller of a task's own.
    const others = (table: string) => namesOf(table).filter((name) => /process_instance_id$/u.test(name) && name !== ownerOf(namesOf(table)));
    const naming = clearedTables.filter((table) => others(table).length > 0);
    assert.ok(naming.includes("work_claims") && naming.includes("audit_incident_events"));
    for (const table of naming) await store(table, "calls-it", 3, Object.fromEntries(others(table).map((name) => [name, Buffer.from("goes-away")])));
    await ask("UPDATE bpmn_platform.operate_process_instances SET observation = 'closed', deleted_at_epoch_ms = NULL WHERE process_instance_id = 'stays-here'::bytea");
    await keep("days", 1);
    await set(true);
    const earlier = { gone: await told("goes-away"), stays: await told("stays-here"), calls: await told("calls-it") };
    const everywhere = [...clearedTables, "confirmed_process_instances"].toSorted();
    assert.deepEqual([Object.keys(earlier.gone).toSorted(), Object.keys(earlier.stays).toSorted()], [everywhere, everywhere]);

    const cleared = await runtime.transaction(async (session) => await clearDeletions(session, { only: null, onPicked: () => undefined, retentionMs: 86_400_000 }));
    assert.deepEqual([cleared.cleared, cleared.cameBack, cleared.heldBack, cleared.hasMore], [1, 0, 0, false]);
    assert.deepEqual(await told("calls-it"), earlier.calls);
    assert.deepEqual(await told("goes-away"), Object.fromEntries([...naming, "confirmed_process_instances"].map((table) => [table, 1])), "its note, and where another instance names it");
    assert.deepEqual(await told("stays-here"), earlier.stays);
    const [left] = await ask(`SELECT ${note.emptied.toString()} FROM bpmn_platform.confirmed_process_instances WHERE process_instance_id = 'goes-away'::bytea`);
    assert.deepEqual(left, Object.fromEntries(note.emptied.map((name) => [name, null])));
    assert.deepEqual(await ask("SELECT history, thousand::integer AS thousand, position(B'1' IN deleted) AS first, bit_count(deleted)::integer AS deleted FROM bpmn_platform.action_history_marks ORDER BY history"),
      ["incident", "work"].map((history) => ({ history, thousand: 0, first: 1, deleted: 1 })));
    assert.deepEqual(await ask("SELECT convert_from(process_id, 'UTF8') AS process, definition_version::integer AS version, deleted::integer AS deleted FROM bpmn_platform.operate_deleted_instances"), [{ process: "process", version: 1, deleted: 1 }]);
  });
}
