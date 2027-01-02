/** What it costs to find the instances that are due: as much as there are of them, however many others are open at rest or ended. */
import assert from "node:assert/strict";
import { after, before, test } from "node:test";

import { platformSchemaEpoch } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlQuery, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { migratedDatabase } from "../../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { seedInPortions } from "../../../../../foundation/postgresql-runtime/test/support/seed-in-portions.ts";
import { completeReview, openLists, readingFamily } from "../../support/open-lists.ts";
import { copyInstance, explain, planSettings, rowsSeen, tablesOfOne } from "../../support/statement-plans.ts";
import type { PlanNode } from "../../support/statement-plans.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
/** So many instances are open, and as many ended whose readings no look has deleted yet. */
const [few, many] = [2_000, 20_000];
/** The rows of all tables and indexes together that one statement may look at, where three instances are due and each is found twice and looked up by key. */
const mostRows = 200;

if (baseUrl === undefined) {
  test("the cost of finding the instances that are due requires the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const database = migratedDatabase(baseUrl, "due-readings-plans");
  const { runtime } = database;
  const p = openLists(runtime);
  const change = async (...texts: readonly string[]) => { for (const text of texts) await runtime.query({ text }); };

  before(async () => {
    await database.createMigrated();
    await p.start("open-0", "ended-0");
    await p.turn();
    await p.look();
    await p.turn();
    // The engine told the end, and Temporal's list still shows the instance as before.
    p.engine.isBehind = true;
    p.engine.states.set("ended-0", "closed");
    await completeReview(runtime, "ended-0", "committed");
    assert.deepEqual(await p.turn(), ["ended-0"]);
    await p.look();
    // As recovery notes it once the steps of the instance are in the sums.
    await change("UPDATE bpmn_platform.operate_process_instances SET counted = true WHERE observation = 'closed'");
  });
  after(async () => { await database.drop(); });

  const analyze = async () => { for (const table of [...tablesOfOne, "work_audit_outbox", "recovery_leases"]) await change(`VACUUM (ANALYZE) bpmn_platform.${table}`); };
  /**
   * Every other instance had no answer and waits out its pause, which ends for `open-5` alone. Those between them were listed an hour ago and never
   * tried, as they gather by the thousand while the engine answers nobody.
   */
  const silence = async (last: number) => {
    await change(`
      INSERT INTO bpmn_platform.recovery_leases (family, item_key, state, next_attempt_at, attempt_count)
      SELECT '${readingFamily}', convert_to('open-' || number, 'UTF8'), 'ready', clock_timestamp() + CASE number WHEN 5 THEN interval '-1 second' ELSE interval '1 hour' END, 1
      FROM generate_series(5, ${String(last)}, 2) AS number ON CONFLICT DO NOTHING
    `, `
      INSERT INTO bpmn_platform.recovery_leases (family, item_key, state, next_attempt_at, attempt_count)
      SELECT '${readingFamily}', convert_to('open-' || number, 'UTF8'), 'ready', clock_timestamp() - interval '1 hour', 0
      FROM generate_series(6, ${String(last)}, 2) AS number ON CONFLICT DO NOTHING
    `);
  };
  const copyBoth = async (first: number, last: number) => {
    // The first places are taken by the two that are copied.
    await copyInstance(runtime, "open-0", first, last, 1);
    await copyInstance(runtime, "ended-0", first, last, many + 1);
  };
  const asText = (keys: readonly Uint8Array[]) => keys.map((key) => Buffer.from(key).toString()).toSorted();

  /** The statements of the first page of a list and of the one that goes on after it. */
  async function statementsOf(list: (over: ReturnType<typeof openLists>) => Promise<readonly Uint8Array[]>, expected: readonly string[]): Promise<readonly PostgresqlQuery[]> {
    const sent: PostgresqlQuery[] = [];
    const over = { query: async (query: PostgresqlQuery) => { sent.push(query); return await runtime.query(query); } } as unknown as PostgresqlRuntime;
    // The pauses are an hour long here, so that none ends while the test runs.
    const lists = openLists(over, undefined, 2 * 3_600_000);
    for (let page = 0; page < 2; page += 1) assert.deepEqual(asText(await list(lists)), expected);
    assert.equal(sent.length, 2);
    return sent;
  }

  /** The rows that the steps of a plan looked at in tables and indexes. */
  function rowsOf(node: PlanNode, isCounted: (node: PlanNode) => boolean = () => true): Readonly<{ rows: number; steps: string }> {
    const isScan = (node["Relation Name"] !== undefined || node["Index Name"] !== undefined) && isCounted(node);
    const own = isScan ? { rows: rowsSeen(node), steps: `${node["Node Type"]} ${node["Index Name"] ?? node["Relation Name"]!} ${String(rowsSeen(node))}; ` } : { rows: 0, steps: "" };
    return (node.Plans ?? []).map((each) => rowsOf(each, isCounted)).reduce((all, { rows, steps }) => ({ rows: all.rows + rows, steps: all.steps + steps }), own);
  }

  const lists = {
    "the instances with news": [async (over: ReturnType<typeof openLists>) => await over.reading.listDue("news"), ["open-1", "open-2", "open-3"]],
    "the instances to be read again": [async (over: ReturnType<typeof openLists>) => await over.reading.listDue("again"), []],
    "the instances without an answer": [async (over: ReturnType<typeof openLists>) => await over.reading.listUnsettled(), ["open-5"]],
    "the histories to be read on": [async (over: ReturnType<typeof openLists>) => await over.reading.listHistories(), ["open-4"]],
  } as const;

  test("neither instances at rest nor ended ones cost anything where the due ones are looked for", async (context) => {
    await seedInPortions({ first: 1, last: few, rowsEach: 2 }, async (first, last) => {
      await copyBoth(first, last);
    });
    // One has made a step, of one the second registration came late, on one somebody acted, and of one the history goes on.
    await change(
      "UPDATE bpmn_platform.instance_readings SET listed_mark = 'run:9' WHERE process_instance_id = 'open-1'::bytea",
      "UPDATE bpmn_platform.work_processes SET has_part = false WHERE process_instance_id = 'open-2'::bytea",
      "UPDATE bpmn_platform.instance_readings SET history_whole_until_epoch_ms = 0, history_again_at_epoch_ms = 1 WHERE process_instance_id = 'open-4'::bytea",
    );
    await completeReview(runtime, "open-3", "indeterminate");
    await silence(few);
    await analyze();
    const settings = planSettings(["work_audit_outbox"]);
    const seen = async (): Promise<Readonly<Record<string, number>>> => {
      const all: Record<string, number> = {};
      for (const [name, [list, expected]] of Object.entries(lists)) {
        for (const [page, query] of (await statementsOf(list, expected)).entries()) {
          for (const [setting, statement] of Object.entries(settings)) {
            const { Plan: plan, "Execution Time": ms } = await explain(runtime, "ANALYZE, BUFFERS", query, statement);
            const { rows, steps } = rowsOf(plan);
            const key = `${name}, page ${String(page + 1)}, ${setting}`;
            all[key] = rows;
            context.diagnostic(`${key}: ${String(rows)} rows, ${String(ms)} ms: ${steps}`);
          }
        }
      }
      return all;
    };
    const before = await seen();
    await seedInPortions({ first: few + 1, last: many, rowsEach: 2 }, async (first, last) => {
      await copyBoth(first, last);
    });
    await silence(many);
    await analyze();
    const after = await seen();
    const tooMany = Object.entries(after).filter(([name, rows]) => rows > mostRows || rows > before[name]! + 20).map(([name, rows]) => `${name}: ${String(before[name])} rows at ${String(few)} instances and ${String(rows)} at ${String(many)}`);
    assert.deepEqual(tooMany, []);
  });
  test("nothing at rest is looked at either while PostgreSQL goes by statistics from a time when everything was due", async (context) => {
    // So it is after an update: analyzed at once, and then every instance is read, before the table is analyzed again.
    await runtime.transaction(async (session) => {
      await session.query({ text: "SET LOCAL session_replication_role = replica" });
      await session.query({
        text: `INSERT INTO bpmn_platform.work_audit_outbox (ordinal, event_id, action_id, action_outcome, event_json, delivered, hosting_process_instance_id)
          SELECT 1000 + number, convert_to('event-' || number, 'UTF8'), convert_to('action-' || number, 'UTF8'), 'committed', '{}', true, convert_to('open-' || number, 'UTF8') FROM generate_series(1000, 11000) AS number`,
      });
    });
    await change(
      "UPDATE bpmn_platform.instance_readings SET look_again_at_epoch_ms = 1, schema_epoch = 1, history_whole_until_epoch_ms = 0, history_again_at_epoch_ms = 1",
      "UPDATE bpmn_platform.operate_process_instances SET has_part = false, counted = false",
      "UPDATE bpmn_platform.work_processes SET has_part = false",
      "ANALYZE bpmn_platform.instance_readings, bpmn_platform.operate_process_instances, bpmn_platform.work_processes, bpmn_platform.work_audit_outbox",
      `UPDATE bpmn_platform.instance_readings SET look_again_at_epoch_ms = NULL, schema_epoch = ${String(platformSchemaEpoch)},
        history_again_at_epoch_ms = CASE WHEN process_instance_id = 'open-4'::bytea THEN 1 END`,
      "UPDATE bpmn_platform.operate_process_instances SET has_part = true, counted = observation = 'closed'",
      "UPDATE bpmn_platform.work_processes SET has_part = process_instance_id <> 'open-2'::bytea",
      "UPDATE bpmn_platform.work_audit_outbox SET reading_owed = false WHERE ordinal > 1000",
    );
    const tooMany: string[] = [];
    for (const [name, [list, expected]] of Object.entries(lists)) {
      for (const [page, query] of (await statementsOf(list, expected)).entries()) {
        const { Plan: plan, "Execution Time": ms } = await explain(runtime, "ANALYZE, BUFFERS", query, "SELECT 1");
        // An index still has the entries of the rows of before, until they are cleared up, and a bitmap of them counts those, too.
        const { rows, steps } = rowsOf(plan, ({ "Node Type": type }) => type !== "Bitmap Index Scan");
        const told = `${name}, page ${String(page + 1)}: ${String(rows)} rows, ${String(ms)} ms: ${steps}`;
        context.diagnostic(told);
        if (rows > mostRows) tooMany.push(told);
      }
    }
    assert.deepEqual(tooMany, []);
  });
}
