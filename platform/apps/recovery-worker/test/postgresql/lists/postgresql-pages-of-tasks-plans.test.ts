/** How PostgreSQL carries out what a page of the open tasks asks beside 20,000 open instances: no step of it goes through more than a page and the counted entries have. */
import assert from "node:assert/strict";
import { after, before, test } from "node:test";

import type { PostgresqlQuery, PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { boundedKey, TaskPart, WorkTaskList } from "@bpmn-lean/platform-work";
import type { PostgresqlWorkTaskList, TaskPlace } from "@bpmn-lean/platform-work";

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

  /** The statements that `ask` sends of a list with their plans, each in all installations that are unlike this one, without the count of the lost records, which goes through all of them every ten minutes and not for a look. */
  async function explained(ask: (list: PostgresqlWorkTaskList) => Promise<void>) {
    const sent: PostgresqlQuery[] = [];
    const over = { query: async <Row extends PostgresqlRow>(query: PostgresqlQuery) => { sent.push(query); return await runtime.query<Row>(query); } } as unknown as PostgresqlRuntime;
    const { list, reported } = tasksFor(over, maxAgeMs, person, { shownTasks, countedTasks });
    await ask(list);
    assert.deepEqual(reported, []);
    const plans: Readonly<{ setting: string; query: PostgresqlQuery; nodes: readonly PlanNode[]; ms: number }>[] = [];
    for (const query of sent.filter(({ text }) => !text.includes("population_ordinal >"))) {
      for (const [setting, statement] of Object.entries(planSettings([]))) {
        if (setting.startsWith("histories")) continue;
        const { Plan: plan, "Execution Time": ms } = await explain(runtime, "ANALYZE, BUFFERS", query, statement);
        const nodesOf = (node: PlanNode): readonly PlanNode[] => [node, ...(node.Plans ?? []).flatMap(nodesOf)];
        plans.push({ setting, query, nodes: nodesOf(plan), ms });
      }
    }
    return plans;
  }
  const mostOf = (nodes: readonly PlanNode[]): PlanNode => nodes.reduce((most, node) => rowsSeen(node) > rowsSeen(most) ? node : most);
  const told = ({ setting, query, nodes, ms }: Awaited<ReturnType<typeof explained>>[number]): string => {
    const most = mostOf(nodes);
    return `${setting}: ${String(ms)} ms, most rows of a step ${String(rowsSeen(most))} by ${most["Node Type"]} ${most["Index Name"] ?? most["Relation Name"] ?? ""}, of ${query.text.trim().slice(0, 80).replaceAll(/\s+/gu, " ")}`;
  };

  for (const [name, [which, place, expected]] of Object.entries(pages)) {
    test(`${name} reads no more than it has to beside ${String(open)} open instances`, async (context) => {
      const plans = await explained(async (list) => {
        const page = await list.read(which, place);
        assert.deepEqual([page.value.tasks.length, page.tasksOfList, page.value.unread], [expected, countedTasks + 1, undefined]);
      });
      for (const plan of plans) context.diagnostic(told(plan));
      const tooMuch = plans.filter(({ nodes }) => rowsSeen(mostOf(nodes)) > mostRows).map(told);
      assert.deepEqual(tooMuch, []);
    });
  }

  for (const [name, [which, place, expected]] of Object.entries(pages)) {
    test(`a search for what every task has ends on ${name} after as many as are counted`, async (context) => {
      const plans = await explained(async (list) => {
        const page = await list.read(which, place, { find: "open review" });
        assert.deepEqual([page.value.tasks.length, page.tasksOfList, page.value.unsearchedBusinessKeys], [expected, countedTasks + 1, undefined]);
      });
      for (const plan of plans) context.diagnostic(told(plan));
      // A later page of the claimed tasks also passes over those of the holders before its place.
      const most = which === WorkTaskList.Claimed && place !== null ? held + mostRows : mostRows;
      assert.deepEqual(plans.filter(({ nodes }) => rowsSeen(mostOf(nodes)) > most).map(told), []);
    });
  }

  for (const which of [WorkTaskList.Inbox, WorkTaskList.Claimed]) {
    test(`a search of the ${which} for what no task has goes through its entries once, and through no row of a free task`, async (context) => {
      const plans = await explained(async (list) => {
        const page = await list.read(which, null, { find: "nowhere" });
        assert.deepEqual([page.value.tasks.length, page.tasksOfList], [0, 0]);
      });
      for (const plan of plans) context.diagnostic(told(plan));
      assert.deepEqual(plans.filter(({ nodes }) => rowsSeen(mostOf(nodes)) > open).map(told), []);
      // Without statistics PostgreSQL may take the other index, which reads the rows, until the table is analyzed.
      const own = plans.filter(({ setting, query }) => setting === "the statistics of these rows" && query.text.includes("strpos("));
      const large = own.flatMap(({ nodes }) => nodes.filter((node) => node["Relation Name"] === "work_open_tasks" && rowsSeen(node) > mostRows));
      if (which === WorkTaskList.Inbox) assert.deepEqual(large.map((node) => [node["Node Type"], node["Index Name"], node["Heap Fetches"]]), [["Index Only Scan", "work_open_tasks_text_idx", 0]]);
    });
  }
}
