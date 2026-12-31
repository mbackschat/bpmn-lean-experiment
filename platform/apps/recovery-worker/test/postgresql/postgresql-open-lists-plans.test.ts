/** How PostgreSQL carries out what is asked of the open instances beside a long action history. After an outage every reading is older than much of it. */
import assert from "node:assert/strict";
import { after, before, test } from "node:test";

import { PostgresqlIncidentLookup, PostgresqlIncidentSnapshotReader, PostgresqlOpenIncidents } from "@bpmn-lean/platform-operate";
import type { PostgresqlQuery, PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { PostgresqlOpenTasks, PostgresqlWorkSnapshotReader, PostgresqlWorkTaskLookup } from "@bpmn-lean/platform-work";

import { migratedDatabase } from "../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { seedInPortions } from "../../../../foundation/postgresql-runtime/test/support/seed-in-portions.ts";
import { heldStep, openLists, readingFamily, reviewOf } from "../support/open-lists.ts";

const { InstanceReading } = await import(new URL("../../dist/instance-reading.js", import.meta.url).href) as typeof import("../../src/instance-reading.ts");

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
/** The actions that were committed since the readings, `ofOpen` of them for one open instance and the others for instances that ended. */
const [open, committed, ofOpen] = [200, 40_000, 3];
const actedOn = `open-${String(open - 1)}`;
/** No reading here is too old, or the look for a missing entry would end at the first instance. */
const maxAgeMs = 86_400_000;
const histories = ["work_audit_outbox", "operate_incident_action_audit_outbox"] as const;

type PlanNode = Readonly<{
  "Node Type": string; "Relation Name"?: string; "Index Name"?: string; "Actual Rows": number; "Actual Loops": number; "Rows Removed by Filter"?: number; Plans?: readonly PlanNode[];
}>;

if (baseUrl === undefined) {
  test("the plans of the open lists require the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const database = migratedDatabase(baseUrl, "open-lists-plans");
  const { runtime } = database;

  before(async () => {
    await database.create();
    await database.migrate();
    const p = openLists(runtime);
    await p.start(...Array.from({ length: open }, (_, index) => `open-${String(index)}`));
    await p.turn();
    await p.look();
    const id = (prefix: string) => `convert_to('${prefix}-' || number, 'UTF8')`;
    const hosting = `CASE WHEN number <= ${String(ofOpen)} THEN convert_to('${actedOn}', 'UTF8') ELSE ${id("ended")} END`;
    await seedInPortions({ first: 1, last: committed }, async (first, last) => {
      // The history alone is of interest here, so nothing else is stored of the instances that ended.
      for (const text of [
        `INSERT INTO bpmn_platform.work_audit_outbox (ordinal, event_id, action_id, action_outcome, event_json, delivered, hosting_process_instance_id)
          SELECT number, ${id("event")}, ${id("action")}, 'committed', '{}', true, ${hosting} FROM generate_series($1::bigint, $2::bigint) AS number`,
        `INSERT INTO bpmn_platform.operate_incident_actions (action_id, actor_id, hosting_process_instance_id, incident_process_instance_id, incident_element_id,
            incident_activation, incident_generation, action_kind, binding_json, state, result_json)
          SELECT ${id("action")}, 'otto'::bytea, ${hosting}, ${hosting}, 'Pay'::bytea, 1, number, 'retryIncident', '{}', 'committed', '{}' FROM generate_series($1::bigint, $2::bigint) AS number`,
        `INSERT INTO bpmn_platform.operate_incident_action_audit_outbox (ordinal, event_id, action_id, action_outcome, event_json, delivered, hosting_process_instance_id)
          SELECT number, ${id("event")}, ${id("action")}, 'committed', '{}', true, ${hosting} FROM generate_series($1::bigint, $2::bigint) AS number`,
      ]) {
        await runtime.transaction(async (session) => {
          await session.query({ text: "SET LOCAL session_replication_role = replica" });
          await session.query({ text, values: [first, last] });
        });
      }
    });
    for (const table of [...histories, "operate_incident_actions", "instance_readings"]) await runtime.query({ text: `VACUUM (ANALYZE) bpmn_platform.${table}` });
  });
  after(async () => { await database.drop(); });

  /** Everything that asks for the later actions of the open instances, with how many rows of a history it may see. */
  const looks: Readonly<Record<string, readonly [number, (over: PostgresqlRuntime) => Promise<unknown>]>> = {
    "the instances to be read": [2 * ofOpen, async (over) => {
      const due = await new InstanceReading({
        database: over, family: readingFamily, engine: { read: async () => assert.fail("nobody is asked") }, candidateLimit: 1_000, reportFailure: () => assert.fail("nothing is reported"),
        incidents: new PostgresqlOpenIncidents({ maxIncidentsPerProcess: 1 }),
        tasks: new PostgresqlOpenTasks({ maxTasks: 1, catalogs: { readHumanTaskCatalog: async () => null, readCalledDefinition: async () => null } }),
      }).listDue();
      assert.deepEqual(due.map((key) => Buffer.from(key).toString()), [actedOn]);
    }],
    "the task list": [ofOpen, async (over) => {
      const { value } = await new PostgresqlWorkSnapshotReader({ runtime: over, maxAgeMs, reportUnread: () => assert.fail("no stored row is damaged") }).read();
      assert.deepEqual([value.tasks.length, value.unread.map(({ hostingInstance }) => hostingInstance.processInstanceId)], [open, [actedOn]]);
    }],
    "the incident list": [ofOpen, async (over) => {
      const { value } = await new PostgresqlIncidentSnapshotReader({
        runtime: over, maxAgeMs, maxIncidentsPerProcess: 10, shownEntries: 1_000, reportUnread: () => assert.fail("no stored row is damaged"),
      }).read();
      assert.deepEqual([value.incidents.length, value.unread?.causes.map(({ processInstances }) => processInstances)], [open, [1]]);
    }],
    "whether a task is gone": [ofOpen, async (over) => {
      assert.equal(await new PostgresqlWorkTaskLookup({ runtime: over, maxAgeMs }).isKnownAbsent(reviewOf("absent").taskId), false);
    }],
    "whether a held step is gone": [ofOpen, async (over) => {
      assert.equal(await new PostgresqlIncidentLookup({ runtime: over, maxAgeMs }).isKnownAbsent({ kind: "releaseHeldStep", heldStepId: heldStep("absent").id }), false);
    }],
  };
  const isHistory = `ANY (ARRAY[${histories.map((table) => `'bpmn_platform.${table}'::regclass`)}])`;
  /** What an installation may have otherwise than this one, each of which makes PostgreSQL prefer other plans. */
  const settings = [
    "SELECT 1",
    "SET LOCAL work_mem = '1GB'",
    "SET LOCAL max_parallel_workers_per_gather = 0",
    "SET LOCAL random_page_cost = 1",
    `WITH forgotten AS (DELETE FROM pg_statistic WHERE starelid = ${isHistory}) UPDATE pg_class SET relpages = 1, reltuples = 1 WHERE oid = ${isHistory}`,
  ];

  /** The rows that `query` sees of each history after `setting`, which is undone, with the plan. */
  const seenBy = async ({ text, values = [] }: PostgresqlQuery, setting: string) => {
    const explained = await runtime.withDedicatedSession(async (session) => {
      await session.query({ text: "BEGIN" });
      try {
        await session.query({ text: setting });
        return (await session.query({ text: `EXPLAIN (ANALYZE, BUFFERS, FORMAT JSON) ${text}`, values })).rows[0];
      } finally {
        await session.query({ text: "ROLLBACK" });
      }
    });
    const [{ Plan: plan, "Execution Time": ms }] = (explained as { "QUERY PLAN": [{ Plan: PlanNode; "Execution Time": number }] })["QUERY PLAN"];
    const rows = new Map<string, number>(histories.map((table) => [table, 0]));
    const nodes: string[] = [];
    const visit = (node: PlanNode): void => {
      const seen = (node["Actual Rows"] + (node["Rows Removed by Filter"] ?? 0)) * node["Actual Loops"];
      const table = node["Relation Name"] ?? "";
      if (rows.has(table)) {
        rows.set(table, rows.get(table)! + seen);
        nodes.push(`${node["Node Type"]} ${node["Index Name"] ?? table} ${String(seen)}`);
      }
      for (const child of node.Plans ?? []) visit(child);
    };
    visit(plan);
    return { rows, told: `${setting}: ${String(ms)} ms: ${nodes}` };
  };

  for (const [name, [atMost, look]] of Object.entries(looks)) {
    test(`${name}: only the later actions of the open instances are looked at, however many others there were since`, async (context) => {
      const sent: PostgresqlQuery[] = [];
      await look({ query: async <Row extends PostgresqlRow>(query: PostgresqlQuery) => { sent.push(query); return await runtime.query<Row>(query); } } as unknown as PostgresqlRuntime);
      assert.equal(sent.length, 1);
      for (const setting of settings) {
        const { rows, told } = await seenBy(sent[0]!, setting);
        context.diagnostic(told);
        for (const seen of rows.values()) assert.ok(seen <= atMost, told);
      }
    });
  }
}
