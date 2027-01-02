/** How PostgreSQL carries out what a page of the open tasks asks beside 20,000 open instances: no step of it goes through more than a page and the counted entries have. */
import assert from "node:assert/strict";
import { after, before, test } from "node:test";

import type { PostgresqlQuery, PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { boundedKey, TaskPart, WorkTaskList } from "@bpmn-lean/platform-work";
import type { TaskPlace } from "@bpmn-lean/platform-work";

import { migratedDatabase } from "../../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { seedInPortions } from "../../../../../foundation/postgresql-runtime/test/support/seed-in-portions.ts";
import { openLists } from "../../support/open-lists.ts";
import { tasksFor } from "../../support/pages-beside-whole-list.ts";
import { copyInstance, explain, planSettings, rowsSeen, tablesOfOne } from "../../support/statement-plans.ts";
import type { PlanNode } from "../../support/statement-plans.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
/** Every fourth instance has its task held, by one of ten people. */
const [open, held] = [20_000, 5_000];
const [shownTasks, countedTasks] = [100, 1_000];
/** What is counted of one cause at the most, twice of what a list counts, with the rows of a page. */
const mostRows = 2 * (countedTasks + 1) + shownTasks + 1;
/** No reading here is too old, as an outage has a statement of its own that reads all, twice a minute at the most. */
const maxAgeMs = 86_400_000;

if (baseUrl === undefined) {
  test("the plans of the pages of open tasks require the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const database = migratedDatabase(baseUrl, "pages-of-tasks-plans");
  const { runtime } = database;

  before(async () => {
    await database.createMigrated();
    const p = openLists(runtime);
    await p.start("open-0");
    await p.turn();
    await seedInPortions({ first: 1, last: open - 1 }, async (first, last) => { await copyInstance(runtime, "open-0", first, last); });
    await runtime.query({ text: `UPDATE bpmn_platform.work_snapshot_control SET population_head = ${String(open)}` });
    await runtime.transaction(async (session) => {
      const holder = "convert_to('person-' || place % 10, 'UTF8')";
      await session.query({
        text: `
          INSERT INTO bpmn_platform.work_claims (hosting_process_instance_id, task_process_instance_id, element_id, activation, claim_generation, actor_id)
          SELECT process_instance_id, task_process_instance_id, element_id, activation, 1, ${holder} FROM bpmn_platform.work_open_tasks WHERE place <= $1
        `,
        values: [held],
      });
      await session.query({ text: `UPDATE bpmn_platform.work_open_tasks SET holder = ${holder} WHERE place <= $1`, values: [held] });
    });
    await p.look();
    for (const table of [...tablesOfOne, "work_claims"]) await runtime.query({ text: `VACUUM (ANALYZE) bpmn_platform.${table}` });
  });
  after(async () => { await database.drop(); });

  const person = { id: "person-1", groups: ["reviewers", "operators"] };
  /** A page in the middle of each part. */
  const middle = { rank: 50, standsBack: false, place: open / 2, processInstanceId: "open-1", elementId: "Review", activation: 1 } as const;
  const pages: Readonly<Record<string, readonly [WorkTaskList, TaskPlace | null, number]>> = {
    "the first page": [WorkTaskList.Inbox, null, shownTasks],
    "a page among the free tasks": [WorkTaskList.Inbox, { part: TaskPart.Free, order: middle }, shownTasks],
    "a page among the own tasks": [WorkTaskList.Inbox, { part: TaskPart.Own, order: { ...middle, place: held - 100 } }, shownTasks],
    "the first page of the claimed tasks": [WorkTaskList.Claimed, null, shownTasks],
    "a later page of the claimed tasks": [WorkTaskList.Claimed, { part: TaskPart.Claimed, holderKey: boundedKey("person-5"), order: { ...middle, place: held / 2 } }, shownTasks],
  };

  for (const [name, [which, place, expected]] of Object.entries(pages)) {
    test(`${name} reads no more than it has to beside ${String(open)} open instances`, async (context) => {
      const sent: PostgresqlQuery[] = [];
      const over = { query: async <Row extends PostgresqlRow>(query: PostgresqlQuery) => { sent.push(query); return await runtime.query<Row>(query); } } as unknown as PostgresqlRuntime;
      const { list, reported } = tasksFor(over, maxAgeMs, person, { shownTasks, countedTasks });
      const page = await list.read(which, place);
      assert.deepEqual([page.value.tasks.length, page.tasksOfList, page.value.unread, reported], [expected, countedTasks + 1, undefined, []]);
      const tooMuch: string[] = [];
      for (const query of sent) {
        // The count of the lost records goes through all of them, every ten minutes and not for a look.
        if (query.text.includes("population_ordinal >")) continue;
        for (const [setting, statement] of Object.entries(planSettings([]))) {
          if (setting.startsWith("histories")) continue;
          const { Plan: plan, "Execution Time": ms } = await explain(runtime, "ANALYZE, BUFFERS", query, statement);
          let [most, step] = [0, ""];
          const visit = (node: PlanNode): void => {
            const seen = rowsSeen(node);
            if (seen > most) [most, step] = [seen, `${node["Node Type"]} ${node["Index Name"] ?? node["Relation Name"] ?? ""}`];
            for (const child of node.Plans ?? []) visit(child);
          };
          visit(plan);
          const told = `${setting}: ${String(ms)} ms, most rows of a step ${String(most)} by ${step}, of ${query.text.trim().slice(0, 80).replaceAll(/\s+/gu, " ")}`;
          context.diagnostic(told);
          if (most > mostRows) tooMuch.push(told);
        }
      }
      assert.deepEqual(tooMuch, []);
    });
  }
}
