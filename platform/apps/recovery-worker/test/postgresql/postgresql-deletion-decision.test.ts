/** Which ended instances the decision marks as deleted, over the real database, and what it reads to find them. */
import assert from "node:assert/strict";
import { after, before, beforeEach, test } from "node:test";

import { askHeldBackAgain, PostgresqlHistoryDeletionRepository, PostgresqlHistoryDeletionStep } from "@bpmn-lean/platform-operate";
import type { PostgresqlQuery } from "@bpmn-lean/platform-postgresql-runtime";

import { migratedDatabase } from "../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { endIncompletely } from "../support/deleted-instances-contract.ts";
import { databaseNow as now, dayMs as day, deletionStore, letItBeTurnedOn } from "../support/deletion-store.ts";
import { copyInstance, explain, planSettings, rowsSeen } from "../support/statement-plans.ts";
import type { PlanNode } from "../support/statement-plans.ts";

const { decideDeletions } = await import(new URL("../../dist/deletion-decision.js", import.meta.url).href) as typeof import("../../src/deletion-decision.ts");

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
const nothing = { deleted: 0, heldBack: 0 };
const releaseId = "0d9f6b54-6f0e-4a5b-9a53-000000000001";

if (baseUrl === undefined) {
  test("the decision to delete requires the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const database = migratedDatabase(baseUrl, "deletion-decision");
  const { runtime } = database;
  const { ask, unchecked, empty, set, keep, started, endedFor, ended, states, again } = deletionStore(runtime);
  before(async () => {
    await database.createMigrated();
    await ask(letItBeTurnedOn);
  });
  after(async () => { await database.drop(); });
  beforeEach(empty);

  const decide = async () => await runtime.transaction(async (session) => {
    await askHeldBackAgain(session, 500);
    const { disagreeing, ...decided } = await decideDeletions(session);
    named.push(...disagreeing.map((key) => Buffer.from(key, "hex").toString()));
    return decided;
  });
  /** Those of which the log was to say that their entries disagree. */
  const named: string[] = [];
  const [stays, gone] = ["closed closed confirmed", "deleted deleted deleted"];
  const held = async (waitMs: number) => (await ask(`SELECT tries::integer AS tries, asks_at_epoch_ms > ${now} + $1::bigint AS waits FROM bpmn_platform.operate_history_deletion_held_back`, waitMs))[0];

  test("an instance whose days are over is marked in all three records with the days that applied, and nothing counts as lost", async () => {
    const p = await ended(91, "old", "young");
    await endedFor(89, "young");
    await p.start("open");
    await p.turn();
    await keep("days", 90);
    await set(true);
    const earlier = await runtime.databaseClockEpochMs();
    assert.deepEqual(await decide(), { deleted: 1, heldBack: 0 });
    assert.deepEqual(await states("old", "young"), [gone, stays]);
    const [note] = await ask("SELECT deleted_at_epoch_ms::text AS at, deleted_after_days AS days FROM bpmn_platform.confirmed_process_instances WHERE state = 'deleted'");
    assert.ok(Number(note?.at) >= earlier && note?.days === 90);
    for (const list of p.lists()) assert.deepEqual([(await list.read()).told, (await list.read()).lost], [["open"], 0], list.name);
    const [waiting] = await ask("SELECT history_read_at_epoch_ms AS reads, unknown_to_engine_since_epoch_ms AS unknown FROM bpmn_platform.operate_process_instances WHERE observation = 'deleted'");
    assert.deepEqual(waiting, { reads: null, unknown: null });
    assert.deepEqual(await decide(), nothing, "it is counted as settled once");
    await runtime.transaction((await new PostgresqlHistoryDeletionStep(runtime).step()).apply);
    assert.equal((await new PostgresqlHistoryDeletionRepository(runtime).counted())?.due, 0, "the page no longer says that it would go");
  });

  test("nothing goes while the deletion is off, in its first 24 hours, or where nobody knows the days", async () => {
    await ended(9_000, "old");
    await keep("days", 1);
    assert.deepEqual(await decide(), nothing, "never turned on");
    await set(true, 0, -23);
    assert.deepEqual(await decide(), nothing, "its time has not come");
    await set(true);
    await set(false);
    assert.deepEqual(await decide(), nothing, "turned off again");
    await set(true, 0);
    for (const kind of ["notUnderstood", "notRead"]) {
      await keep(kind, null);
      assert.deepEqual(await decide(), nothing, kind);
    }
    await unchecked("DELETE FROM bpmn_platform.definition_history_days");
    assert.deepEqual(await decide(), nothing, "no record of the days");
    await keep("none", null);
    await set(true, null);
    assert.deepEqual(await decide(), nothing, "no default");
    await set(true, 9_001);
    assert.deepEqual(await decide(), nothing, "a longer default");
    await set(true, 8_999);
    assert.deepEqual(await decide(), { deleted: 1, heldBack: 0 });
  });

  const released = async () => {
    await unchecked(`INSERT INTO bpmn_platform.operate_instance_releases (release_id, actor_id, recorded_at_epoch_ms, first_run_id, temporal_put_back, instances) VALUES ($1, 'anna'::bytea, ${now} - $2::bigint, 'run', false, 1)`, releaseId, 31 * day);
    await unchecked("INSERT INTO bpmn_platform.operate_released_instances (process_instance_id, release_id, cause, unknown_since_epoch_ms) VALUES ('held'::bytea, $1, 'expected', 1)", releaseId);
  };
  const watched = async (answeredDaysAgo: number | null, isRunning = false) => {
    await unchecked("DELETE FROM bpmn_platform.operate_released_instance_watch");
    await unchecked(`
      INSERT INTO bpmn_platform.operate_released_instance_watch (process_instance_id, asks_at_epoch_ms, running_since_epoch_ms, answered_at_epoch_ms)
      VALUES ('held'::bytea, 0, CASE WHEN $2::boolean THEN 1::bigint END, ${now} - $1::bigint)
    `, answeredDaysAgo === null ? null : answeredDaysAgo * day, isRunning);
  };
  const entry = async (table: string, host: string | null, ordinal: number) => {
    await unchecked(`INSERT INTO bpmn_platform.${table} (ordinal, event_id, action_id, action_outcome, event_json, delivered, hosting_process_instance_id) VALUES ($1::bigint, $2, $2, 'reserved', '{}', false, $3)`,
      ordinal, Buffer.from(`event-${String(ordinal)}`), host === null ? null : Buffer.from(host));
  };
  /** An entry that is copied, where the copy names `named`. */
  const copied = async (source: string, sink: string, host: string, named: string) => {
    await entry(source, host, 1);
    await unchecked(`UPDATE bpmn_platform.${source} SET delivered = true`);
    const ofItsTask = sink === "audit_work_events";
    await unchecked(`
      INSERT INTO bpmn_platform.${sink} (ordinal, event_id, actor_id, hosting_process_instance_id, action_id, action_kind, ${ofItsTask ? "action_outcome" : "outcome"}, event_json${ofItsTask ? ", task_process_instance_id, task_element_id, task_activation" : ""})
      VALUES (1, 'event-1'::bytea, 'anna'::bytea, $1, 'act'::bytea, ${ofItsTask ? "'completion'" : "'cancelInstance'"}, 'reserved', '{}'${ofItsTask ? ", $1, 'Review'::bytea, 1" : ""})
    `, Buffer.from(named));
  };
  const action = "INSERT INTO bpmn_platform.operate_incident_actions (action_id, actor_id, hosting_process_instance_id, action_kind, binding_json, state) VALUES ('act'::bytea, 'anna'::bytea, 'held'::bytea, 'cancelInstance', '{}', 'reserved')";
  /** A completion under the first claim of a task, whose claim is the `current` one by now. */
  const completion = async (state: string, current: number) => {
    await unchecked("INSERT INTO bpmn_platform.work_completions (action_id, actor_id, hosting_process_instance_id, task_process_instance_id, element_id, activation, claim_generation, binding_json, state, submission_started_at) VALUES ('act'::bytea, 'anna'::bytea, 'held'::bytea, 'held'::bytea, 'Review'::bytea, 1, 1, '{}', $1, clock_timestamp())", state);
    await unchecked("INSERT INTO bpmn_platform.work_claims (hosting_process_instance_id, task_process_instance_id, element_id, activation, claim_generation, actor_id) VALUES ('held'::bytea, 'held'::bytea, 'Review'::bytea, 1, $1::bigint, 'anna'::bytea)", current);
  };
  const ofHeld = (statement: string) => async () => { await unchecked(`${statement} WHERE process_instance_id = 'held'::bytea`); };
  const sql = (statement: string) => async () => { await unchecked(statement); };
  const obstacles: Readonly<Record<string, readonly [reason: string, arrange: () => Promise<void>, cure: () => Promise<void>]>> = {
    "the task list still has it open": ["stateUncertain", ofHeld("UPDATE bpmn_platform.work_processes SET observation = 'indeterminate'"), ofHeld("UPDATE bpmn_platform.work_processes SET observation = 'closed'")],
    "its start is not told to the lists yet": ["stateUncertain", ofHeld("UPDATE bpmn_platform.confirmed_process_instances SET work_pending = true"), ofHeld("UPDATE bpmn_platform.confirmed_process_instances SET work_pending = false")],
    "it is still being read": ["historyBeingRead", sql("INSERT INTO bpmn_platform.instance_readings (process_instance_id, read_at_epoch_ms, work_action_head, operate_action_head, schema_epoch) VALUES ('held'::bytea, 1, 0, 0, 65)"), sql("DELETE FROM bpmn_platform.instance_readings")],
    "an operator's action on it has no answer": ["actionUndecided", sql(action), sql("DELETE FROM bpmn_platform.operate_incident_actions")],
    "a completion of its task has no answer": ["actionUndecided", async () => { await completion("indeterminate", 2); }, sql("UPDATE bpmn_platform.work_completions SET state = 'rejected', result_json = '{}'")],
    "a completion of its task is still to be sent": ["actionUndecided", async () => { await completion("reserved", 1); }, sql("UPDATE bpmn_platform.work_claims SET claim_generation = 2")],
    "an entry about its task is not copied": ["entryNotCopied", async () => { await entry("work_audit_outbox", "held", 1); }, sql("UPDATE bpmn_platform.work_audit_outbox SET delivered = true")],
    "an entry about an operator's action is not copied": ["entryNotCopied", async () => { await entry("operate_incident_action_audit_outbox", "held", 1); }, sql("UPDATE bpmn_platform.operate_incident_action_audit_outbox SET delivered = true")],
    "the copy of an entry about its task names another instance": ["entriesDisagree", async () => { await copied("work_audit_outbox", "audit_work_events", "held", "young"); }, sql("UPDATE bpmn_platform.audit_work_events SET hosting_process_instance_id = 'held'::bytea")],
    "an entry about another instance has its name in the copy": ["entriesDisagree", async () => { await copied("operate_incident_action_audit_outbox", "audit_incident_events", "young", "held"); }, sql("UPDATE bpmn_platform.audit_incident_events SET hosting_process_instance_id = 'young'::bytea")],
    "no answer of the engine came since its release": ["engineNotAsked", async () => { await released(); await watched(null); }, async () => { await watched(0); }],
    "the last answer came within 30 days of its release": ["engineNotAsked", async () => { await released(); await watched(2); }, async () => { await watched(0); }],
    "it runs after its release": ["engineNotAsked", async () => { await released(); await watched(0, true); }, async () => { await watched(0); }],
    "nobody asks the engine for it after its release": ["engineNotAsked", released, async () => { await watched(0); }],
  };
  for (const [name, [reason, arrange, cure]] of Object.entries(obstacles)) {
    test(`an instance stays while ${name}, lets the others go, and goes itself once that is over`, async () => {
      await ended(2, "held", "other");
      await keep("days", 1);
      await set(true);
      await arrange();
      named.length = 0;
      const [earlier] = await states("held");
      assert.deepEqual(await decide(), { deleted: 1, heldBack: 1 });
      assert.deepEqual(await states("held", "other"), [`${String(earlier)} ${reason}`, gone]);
      assert.deepEqual(await decide(), nothing, "it is not looked at again at once");
      assert.deepEqual(await held(590_000), { tries: 1, waits: true });
      await again();
      assert.deepEqual(await decide(), { deleted: 0, heldBack: 1 });
      assert.deepEqual(await held(1_190_000), { tries: 2, waits: true }, "the next time takes longer to come");
      assert.deepEqual(named, reason === "entriesDisagree" ? ["held"] : [], "the log names it when it is found");
      await cure();
      await again();
      assert.deepEqual(await decide(), { deleted: 1, heldBack: 0 });
      assert.deepEqual(await states("held"), [gone]);
    });
  }

  for (const table of ["work_audit_outbox", "operate_incident_action_audit_outbox"]) {
    test(`an entry of ${table} from before entries named their instance lets nothing go until it is copied, and sets nobody aside`, async () => {
      await ended(2, "held", "other");
      await keep("days", 1);
      await set(true);
      await entry(table, null, 1);
      await entry(table, "somebody", 2);
      assert.deepEqual(await decide(), nothing);
      assert.deepEqual(await states("held", "other"), [stays, stays]);
      await unchecked(`UPDATE bpmn_platform.${table} SET delivered = true WHERE ordinal = 1`);
      assert.deepEqual(await decide(), { deleted: 2, heldBack: 0 });
    });
  }

  test("a completion that lost its claim before it was sent holds nothing up, nor does one of a released instance, which gets no answer any more", async () => {
    await ended(2, "held");
    await keep("days", 1);
    await set(true);
    await completion("reserved", 2);
    assert.deepEqual(await decide(), { deleted: 1, heldBack: 0 });
    await empty();
    await ended(40, "held");
    await keep("days", 1);
    await set(true);
    await completion("indeterminate", 1);
    await released();
    await watched(0);
    assert.deepEqual(await decide(), { deleted: 1, heldBack: 0 });
  });

  test("an instance goes after its days also where its history will never be whole, as of one that was released, ended outside the engine or lost its last steps", async () => {
    const { ids } = await endIncompletely(runtime);
    await started(...ids);
    await endedFor(2, ...ids);
    await keep("days", 1);
    await set(true);
    assert.deepEqual(await decide(), { deleted: ids.length, heldBack: 0 });
    assert.deepEqual(await states(...ids), ids.map(() => gone));
  });

  test("an instance that another transaction holds is left alone, and what that stored is seen the next time", async () => {
    await ended(2, "held");
    await keep("days", 1);
    await set(true);
    await runtime.transaction(async (session) => {
      await session.query({ text: "SELECT 1 FROM bpmn_platform.operate_process_instances WHERE process_instance_id = 'held'::bytea FOR SHARE" });
      await session.query({ text: action });
      assert.deepEqual(await decide(), nothing);
    });
    assert.deepEqual(await decide(), { deleted: 0, heldBack: 1 });
    assert.deepEqual(await states("held"), [`${stays} actionUndecided`]);
  });

  test("a decision that fails marks nothing, and fifty at most go at once", async () => {
    await ended(2, "order-0");
    await keep("days", 1);
    await set(true);
    await copyInstance(runtime, "order-0", 1, 70, 0, ["operate_process_instances", "work_processes", "confirmed_process_instances"]);
    for (const control of ["operate_incident_snapshot_control", "work_snapshot_control"]) await ask(`UPDATE bpmn_platform.${control} SET population_head = 71`);
    await assert.rejects(runtime.transaction(async (session) => {
      await decideDeletions(session);
      throw new Error("the lease is lost");
    }), /the lease is lost/u);
    assert.deepEqual(await states("order-0", "order-70"), [stays, stays]);
    assert.deepEqual([await decide(), await decide(), await decide()], [{ deleted: 50, heldBack: 0 }, { deleted: 21, heldBack: 0 }, nothing]);
    assert.deepEqual(await ask("SELECT work_records::integer AS work, operate_records::integer AS operate FROM bpmn_platform.lost_instance_records"), [{ work: 0, operate: 0 }]);
  });

  test("one that is to be passed over stays due, and the others go", async () => {
    await ended(2, "stuck", "other");
    await keep("days", 1);
    await set(true);
    const decided = await runtime.transaction(async (session) => await decideDeletions(session, { only: null, except: [Buffer.from("stuck").toString("hex")], onPicked: () => undefined }));
    assert.deepEqual([decided.deleted, await states("stuck", "other")], [1, [stays, gone]]);
    assert.deepEqual(await decide(), { deleted: 1, heldBack: 0 });
  });

  test("an instance with 50,000 entries is decided on without looking up each of them, and one wrong copy among them is found", async (context) => {
    await ended(2, "held");
    await keep("days", 1);
    await set(true);
    // Every second entry is about another instance, as those of many people who act at the same time.
    const host = "CASE WHEN number % 2 = 0 THEN 'held'::bytea ELSE convert_to('other-' || number, 'UTF8') END";
    const event = "convert_to('event-' || number, 'UTF8')";
    await unchecked(`
      INSERT INTO bpmn_platform.work_audit_outbox (ordinal, event_id, action_id, action_outcome, event_json, delivered, hosting_process_instance_id)
      SELECT number, ${event}, ${event}, 'reserved', jsonb_build_object('of', repeat('x', 500))::text, true, ${host} FROM generate_series(1, 100000) AS number
    `);
    await unchecked(`
      INSERT INTO bpmn_platform.audit_work_events (ordinal, event_id, actor_id, hosting_process_instance_id, action_id, action_kind, action_outcome, event_json, task_process_instance_id, task_element_id, task_activation)
      SELECT number, ${event}, 'anna'::bytea, ${host}, ${event}, 'completion', 'reserved', jsonb_build_object('of', repeat('x', 500))::text, ${host}, 'Review'::bytea, 1 FROM generate_series(1, 100000) AS number
    `);
    for (const table of ["work_audit_outbox", "audit_work_events"]) await ask(`VACUUM (ANALYZE) bpmn_platform.${table}`);
    const sent: PostgresqlQuery[] = [];
    await assert.rejects(runtime.transaction(async (session) => {
      const noting = { query: async (query: PostgresqlQuery) => { sent.push(query); return await session.query(query); } } as typeof session;
      assert.deepEqual(await decideDeletions(noting), { deleted: 1, heldBack: 0, disagreeing: [] });
      throw new Error("only looked at");
    }), /only looked at/u);
    let pages = 0;
    for (const query of sent) {
      const { Plan: plan, "Execution Time": ms } = await explain(runtime, "ANALYZE, BUFFERS", query, "SELECT 1");
      const ofThis = (plan["Shared Hit Blocks"] ?? 0) + (plan["Shared Read Blocks"] ?? 0);
      if (ofThis > 100) context.diagnostic(`${String(ofThis)} pages, ${String(ms)} ms: ${query.text.trim().slice(0, 80)}`);
      pages += ofThis;
    }
    assert.ok(pages <= 5_000, `${String(pages)} pages`);
    await unchecked("UPDATE bpmn_platform.audit_work_events SET hosting_process_instance_id = 'other'::bytea WHERE ordinal = 77776");
    assert.deepEqual(await decide(), { deleted: 0, heldBack: 1 });
    assert.deepEqual(await states("held"), [`${stays} entriesDisagree`]);
    for (const table of ["work_audit_outbox", "audit_work_events"]) await unchecked(`DELETE FROM bpmn_platform.${table}`);
  });

  /** The rows that the steps of a plan looked at in the instances of both lists. */
  const rowsOf = (node: PlanNode): number => (/^(?:operate_process_instances|work_processes)/u.test(node["Relation Name"] ?? node["Index Name"] ?? "") ? rowsSeen(node) : 0) + (node.Plans ?? []).reduce((all, plan) => all + rowsOf(plan), 0);

  test("instances within their days and deleted ones cost a decision nothing, whatever PostgreSQL knows of the tables", async (context) => {
    const both = ["operate_process_instances", "work_processes"];
    await ended(2, "due-0", "young-0", "gone-0");
    await keep("days", 1);
    await set(true);
    await endedFor(0, "young-0");
    await copyInstance(runtime, "due-0", 1, 60, 10, [...both, "confirmed_process_instances"]);
    await copyInstance(runtime, "young-0", 1, 10_000, 100, both);
    await ask("UPDATE bpmn_platform.operate_process_instances SET observation = 'deleted', deleted_at_epoch_ms = 1 WHERE process_instance_id = 'gone-0'::bytea");
    await copyInstance(runtime, "gone-0", 1, 10_000, 20_000, both);
    for (const table of both) await ask(`VACUUM (ANALYZE) bpmn_platform.${table}`);
    const sent: PostgresqlQuery[] = [];
    await assert.rejects(runtime.transaction(async (session) => {
      const noting = { query: async (query: PostgresqlQuery) => { sent.push(query); return await session.query(query); } } as typeof session;
      assert.deepEqual(await decideDeletions(noting), { deleted: 50, heldBack: 0, disagreeing: [] });
      throw new Error("only looked at");
    }), /only looked at/u);
    for (const [index, query] of sent.entries()) for (const [setting, statement] of Object.entries(planSettings(both))) {
      const { Plan: plan, "Execution Time": ms } = await explain(runtime, "ANALYZE, BUFFERS", query, statement);
      const rows = rowsOf(plan);
      context.diagnostic(`statement ${String(index + 1)}, ${setting}: ${String(rows)} rows, ${String(ms)} ms`);
      assert.ok(rows <= 300, `statement ${String(index + 1)}, ${setting}: ${String(rows)} rows\n${JSON.stringify(plan)}`);
    }
  });
}
