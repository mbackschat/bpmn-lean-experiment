/** How PostgreSQL carries out what is asked of 5,000 open instances beside a long action history. After an outage every reading is older than much of it. */
import assert from "node:assert/strict";
import { after, before, test } from "node:test";

import { PostgresqlIncidentSnapshotReader, PostgresqlOpenIncidents, PostgresqlOperateRecoveryCandidateSource } from "@bpmn-lean/platform-operate";
import type { PostgresqlQuery, PostgresqlRow, PostgresqlRuntime, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { recordPage, settleOwedReading } from "@bpmn-lean/platform-recovery-runtime";
import { PostgresqlOpenTasks, PostgresqlWorkSnapshotReader } from "@bpmn-lean/platform-work";

import { plannedFor, waysToPlan, type PlannedFor } from "../../../../../foundation/postgresql-runtime/test/support/general-plan.ts";
import { migratedDatabase } from "../../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { seedInPortions } from "../../../../../foundation/postgresql-runtime/test/support/seed-in-portions.ts";
import { recordLook } from "../../../../../foundation/recovery-runtime/test/support/record-look.ts";
import { noKeys } from "../../../../../modules/work/test/support/stored-open-tasks.ts";
import { openLists, readingFamily } from "../../support/open-lists.ts";
import { copyInstance, explain, planSettings, rowsSeen, tablesOfOne } from "../../support/statement-plans.ts";
import type { PlanNode } from "../../support/statement-plans.ts";

const { InstanceReading } = await import(new URL("../../../dist/instance-reading.js", import.meta.url).href) as typeof import("../../../src/instance-reading.ts");

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
/** The actions that were committed since the readings, `ofOpen` of them for one open instance and the others for instances that ended. */
const [open, committed, ofOpen] = [5_000, 40_000, 3];
const actedOn = `open-${String(open - 1)}`;
/** No reading here is too old, or the look for a missing entry would end at the first instance. */
const maxAgeMs = 86_400_000;
const histories = ["work_audit_outbox", "operate_incident_action_audit_outbox"] as const;

if (baseUrl === undefined) {
  test("the plans of the open lists require the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const database = migratedDatabase(baseUrl, "open-lists-plans");
  const { runtime } = database;

  const p = openLists(runtime);

  before(async () => {
    await database.createMigrated();
    await p.start("open-0");
    await p.turn();
    await seedInPortions({ first: 1, last: open - 1 }, async (first, last) => { await copyInstance(runtime, "open-0", first, last); });
    for (const control of ["operate_incident_snapshot_control", "work_snapshot_control"]) {
      await runtime.query({ text: `UPDATE bpmn_platform.${control} SET population_head = ${String(open)}` });
    }
    await p.look();
    const id = (prefix: string) => `convert_to('${prefix}-' || number, 'UTF8')`;
    const hosting = `CASE WHEN number <= ${String(ofOpen)} THEN convert_to('${actedOn}', 'UTF8') ELSE ${id("ended")} END`;
    await seedInPortions({ first: 1, last: committed }, async (first, last) => {
      // The history alone is of interest here, so nothing else is stored of the instances that ended. Each was read after its action, so none owes a reading.
      for (const text of [
        `INSERT INTO bpmn_platform.work_audit_outbox (ordinal, event_id, action_id, action_outcome, event_json, delivered, hosting_process_instance_id, reading_owed)
          SELECT number, ${id("event")}, ${id("action")}, 'committed', '{}', true, ${hosting}, number <= ${String(ofOpen)} FROM generate_series($1::bigint, $2::bigint) AS number`,
        `INSERT INTO bpmn_platform.operate_incident_actions (action_id, actor_id, hosting_process_instance_id, incident_process_instance_id, incident_element_id,
            incident_activation, incident_generation, action_kind, binding_json, state, result_json)
          SELECT ${id("action")}, 'otto'::bytea, ${hosting}, ${hosting}, 'Pay'::bytea, 1, number, 'retryIncident', '{}', 'committed', '{}' FROM generate_series($1::bigint, $2::bigint) AS number`,
        `INSERT INTO bpmn_platform.operate_incident_action_audit_outbox (ordinal, event_id, action_id, action_outcome, event_json, delivered, hosting_process_instance_id, reading_owed)
          SELECT number, ${id("event")}, ${id("action")}, 'committed', '{}', true, ${hosting}, number <= ${String(ofOpen)} FROM generate_series($1::bigint, $2::bigint) AS number`,
      ]) {
        await runtime.transaction(async (session) => {
          await session.query({ text: "SET LOCAL session_replication_role = replica" });
          await session.query({ text, values: [first, last] });
        });
      }
    });
    for (const head of ["work_audit_source_head", "operate_incident_action_audit_source_head"]) {
      await runtime.query({ text: `INSERT INTO bpmn_platform.${head} (singleton, head) VALUES (true, ${String(committed)}) ON CONFLICT (singleton) DO UPDATE SET head = excluded.head` });
    }
    for (const table of [...histories, "operate_incident_actions", ...tablesOfOne]) await runtime.query({ text: `VACUUM (ANALYZE) bpmn_platform.${table}` });
  });
  after(async () => { await database.drop(); });

  /** Everything that asks for the later actions of the open instances, with how many rows of a history it may see. */
  const looks: Readonly<Record<string, readonly [number, (over: PostgresqlRuntime) => Promise<unknown>]>> = {
    "the instances to be read": [2 * ofOpen, async (over) => {
      const due = await new InstanceReading({
        database: over, family: readingFamily, longestWaitMs: 300_000, engine: { read: async () => assert.fail("nobody is asked") }, candidateLimit: 1_000, history: p.history, candidates: p.candidates, reportFailure: () => assert.fail("nothing is reported"),
        incidents: new PostgresqlOpenIncidents({ maxIncidentsPerProcess: 1 }),
        tasks: new PostgresqlOpenTasks({ ...noKeys, maxTasks: 1, catalogs: { readHumanTaskCatalog: async () => null, readCalledDefinition: async () => null } }),
      }).listDue("news");
      assert.deepEqual(due.map((key) => Buffer.from(key).toString()), [actedOn]);
    }],
    "the instances that somebody waits for": [500, async (over) => {
      assert.deepEqual(await new PostgresqlOperateRecoveryCandidateSource(over).listWished(), [], "the latest actions are on instances that ended");
    }],
    "the task list": [ofOpen, async (over) => {
      const { value } = await new PostgresqlWorkSnapshotReader({ runtime: over, maxAgeMs, reportUnread: () => assert.fail("no stored row is damaged") }).read();
      assert.deepEqual([value.tasks.length, value.unread.map(({ hostingInstance }) => hostingInstance.processInstanceId)], [open, [actedOn]]);
    }],
    "the incident list": [ofOpen, async (over) => {
      const { value } = await new PostgresqlIncidentSnapshotReader({
        runtime: over, maxAgeMs, maxIncidentsPerProcess: 10, shownEntries: 2 * open, reportUnread: () => assert.fail("no stored row is damaged"),
      }).read();
      assert.deepEqual([value.incidents.length, value.unread?.causes.map(({ processInstances }) => processInstances)], [open, [1]]);
    }],
  };
  const settings = planSettings(histories);
  /** So many rows no step of a plan may have in all its rounds together. One that goes through all instances for each of them has 25 million. */
  const mostRows = 4 * open;

  /** Runs `ask`, and tells with its failure how PostgreSQL meant to carry out `query()`: a statement that was ended for its time tells nothing itself. */
  const orItsPlan = async <Answer>(ask: () => Promise<Answer>, query: () => PostgresqlQuery | undefined, setting: string): Promise<Answer> => {
    try {
      return await ask();
    } catch (cause: unknown) {
      const asked = query();
      throw asked === undefined ? cause : new Error(`${setting}: ${JSON.stringify(await explain(runtime, "COSTS", asked, setting))}`, { cause });
    }
  };

  /** The rows that `query` sees of each history after `setting`, which is undone, with the plan and the most that one step of it has. */
  const seenBy = async (query: PostgresqlQuery, name: string, setting: string, way = plannedFor.ownValues as PlannedFor) => {
    const { Plan: plan, "Planning Time": planningMs, "Execution Time": ms, JIT: compiled } = await orItsPlan(async () => await explain(runtime, "ANALYZE, BUFFERS", query, setting, way), () => query, setting);
    const rows = new Map<string, number>(histories.map((table) => [table, 0]));
    const nodes: string[] = [];
    let [most, step] = [0, ""];
    const visit = (node: PlanNode, above: string): void => {
      const seen = rowsSeen(node);
      if (seen > most) [most, step] = [seen, `${node["Node Type"]} ${node["Index Name"] ?? node["Relation Name"] ?? ""} in ${above}`];
      const table = node["Relation Name"] ?? "";
      if (rows.has(table)) {
        rows.set(table, rows.get(table)! + seen);
        nodes.push(`${node["Node Type"]} ${node["Index Name"] ?? table} ${String(seen)}`);
      }
      for (const child of node.Plans ?? []) visit(child, node["Node Type"]);
    };
    visit(plan, "the statement");
    return { rows, most, told: `${name}: ${String(ms)} ms, planned in ${String(planningMs)}, compiled in ${String(compiled?.Timing.Total ?? 0)}, most rows of a step ${String(most)} by ${step}: ${nodes}` };
  };

  for (const [name, [atMost, look]] of Object.entries(looks)) {
    test(`${name}: only the later actions of the open instances are looked at, however many others there were since`, async (context) => {
      const sent: PostgresqlQuery[] = [];
      const over = { query: async <Row extends PostgresqlRow>(query: PostgresqlQuery) => { sent.push(query); return await runtime.query<Row>(query); } } as unknown as PostgresqlRuntime;
      await orItsPlan(async () => await look(over), () => sent[0], "SELECT 1");
      assert.equal(sent.length, 1);
      const tooMuch: string[] = [];
      for (const [setting, statement] of Object.entries(settings)) for (const way of waysToPlan(sent[0])) {
        const { rows, most, told } = await seenBy(sent[0]!, `${setting}, ${way}`, statement, way);
        context.diagnostic(told);
        if (most > mostRows || [...rows.values()].some((seen) => seen > atMost)) tooMuch.push(told);
      }
      assert.deepEqual(tooMuch, []);
    });
  }

  test("a reading finds the events that it settles among all others by their instance", async (context) => {
    const sent: PostgresqlQuery[] = [];
    const over = { query: async (query: PostgresqlQuery) => { sent.push(query); return { rows: [], rowCount: 0 }; } } as unknown as Parameters<typeof settleOwedReading>[0];
    await settleOwedReading(over, Buffer.from(actedOn), { work: committed, operate: committed });
    assert.equal(sent.length, histories.length);
    const tooMuch: string[] = [];
    for (const [setting, statement] of Object.entries(settings)) {
      for (const query of sent) {
        const { rows, told } = await seenBy(query, setting, statement);
        context.diagnostic(told);
        // The index, the table and the rows that are written each count them once.
        if ([...rows.values()].some((seen) => seen > 3 * ofOpen)) tooMuch.push(told);
      }
    }
    assert.deepEqual(tooMuch, []);
  });

  test("what a look or a page of it tells is stored without going through all instances for each of them", async (context) => {
    const { rows: [stored] } = await runtime.query({ text: "SELECT began_at_epoch_ms::text AS began FROM bpmn_platform.instance_look" });
    const began = Number(stored?.began);
    // Every instance has moved on, so that each has a row to be written, but for a few that ended and are in no list any more.
    const ended = 100;
    const listed = Array.from({ length: open }, (_, number) => ({ processInstanceId: `open-${String(number)}`, mark: "moved:2", listedAtEpochMs: began + 1_000 })).slice(ended);
    const at = { beganAtEpochMs: began + 1_000, endedAtEpochMs: began + 2_000 };
    const sent: PostgresqlQuery[] = [];
    await runtime.withDedicatedSession(async (session) => {
      const over = { query: async (query: PostgresqlQuery) => { sent.push(query); return await session.query(query); } } as unknown as PostgresqlSession;
      await session.query({ text: "BEGIN" });
      try {
        for (const table of ["operate_process_instances", "work_processes"]) {
          await session.query({ text: `UPDATE bpmn_platform.${table} SET observation = 'closed' WHERE process_instance_id = ANY ($1::bytea[])`, values: [Array.from({ length: ended }, (_, number) => Buffer.from(`open-${String(number)}`))] });
        }
        await recordPage(over, began, { ...at, listed: listed.slice(0, 500) });
        assert.equal(await recordLook({ query: over.query, transaction: async (run) => await run(over) } as typeof runtime, began, { ...at, restsUntilEpochMs: began + 3_000, listed }), true);
      } finally {
        await session.query({ text: "ROLLBACK" });
      }
    });
    const tooMuch: string[] = [];
    for (const [setting, statement] of Object.entries(settings)) {
      for (const [number, query] of sent.entries()) {
        const { most, told } = await seenBy(query, `statement ${String(number + 1)} of ${String(sent.length)}, ${setting}`, statement);
        context.diagnostic(told);
        if (most > mostRows) tooMuch.push(told);
      }
    }
    assert.deepEqual(tooMuch, []);
  });
}
