/** How PostgreSQL carries out what a page of the open tasks asks beside 20,000 open instances: no step of it goes through more than a page and the counted entries have. */
import assert from "node:assert/strict";
import { after, before, test } from "node:test";

import type { PostgresqlQuery, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { boundedKey, PostgresqlWorkRepository, PostgresqlWorkTaskLookup, TaskPart, WorkTaskList } from "@bpmn-lean/platform-work";
import type { PostgresqlWorkTaskList, TaskPlace } from "@bpmn-lean/platform-work";

import { explainFor, waysToPlan } from "../../../../../foundation/postgresql-runtime/test/support/general-plan.ts";
import { migratedDatabase } from "../../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { seedInPortions } from "../../../../../foundation/postgresql-runtime/test/support/seed-in-portions.ts";
import { claimInput, releaseInput } from "../../../../../modules/work/test/support/work-repository-contract.ts";
import { runtimeAfter } from "../../support/listened-runtime.ts";
import { completeReview, openLists, reviewOf } from "../../support/open-lists.ts";
import { tasksFor } from "../../support/pages-beside-whole-list.ts";
import { copyInstance, explain, planSettings, rowsSeen, tablesOfOne } from "../../support/statement-plans.ts";
import type { Explained, PlanNode } from "../../support/statement-plans.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
/** Every fourth instance has its task held, by one of ten people. */
const [open, held] = [20_000, 5_000];
const [shownTasks, countedTasks] = [100, 1_000];
/** What is counted of one cause at the most, twice of what a list counts, with the rows of a page. */
const mostRows = 2 * (countedTasks + 1) + shownTasks + 1;
const maxAgeMs = 86_400_000;
type PlanOfStatement = Readonly<{ setting: string; query: PostgresqlQuery; nodes: readonly PlanNode[]; ms: number }>;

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
    // As many actions are long known to the readings.
    await runtime.transaction(async (session) => {
      for (const text of [
        "SET LOCAL session_replication_role = replica",
        `INSERT INTO bpmn_platform.work_audit_outbox (ordinal, event_id, action_id, action_outcome, event_json, delivered, hosting_process_instance_id, reading_owed)
          SELECT number, convert_to('event-' || number, 'UTF8'), convert_to('action-' || number, 'UTF8'), 'committed', '{}', true, convert_to('open-' || number - 1, 'UTF8'), false FROM generate_series(1, ${String(open)}) AS number`,
        `INSERT INTO bpmn_platform.work_audit_source_head (singleton, head) VALUES (true, ${String(open)}) ON CONFLICT (singleton) DO UPDATE SET head = excluded.head`,
        `UPDATE bpmn_platform.instance_readings SET work_action_head = ${String(open)}`,
      ]) await session.query({ text });
    });
    for (const table of [...tablesOfOne, "work_claims", "work_audit_outbox"]) await runtime.query({ text: `VACUUM (ANALYZE) bpmn_platform.${table}` });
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

  /**
   * The statements that `ask` sends of a list with their plans, each in all installations that are unlike this one and with each kind of plan, without the two counts that go through all
   * instances beside the looks: of the lost records every ten minutes, and of the open instances twice a minute while some are old.
   */
  async function explained(ask: (list: PostgresqlWorkTaskList, sent: PostgresqlQuery[]) => Promise<void>, more: Parameters<typeof tasksFor>[3] = {}) {
    const sent: PostgresqlQuery[] = [];
    /** The settings that a statement is sent under, by what its transaction sent before it. */
    const under = new Map<PostgresqlQuery, readonly string[]>();
    const over = runtimeAfter(runtime, (query, settings) => {
      sent.push(query);
      under.set(query, [...settings]);
    });
    const { list, reported } = tasksFor(over, maxAgeMs, person, { shownTasks, countedTasks, ...more });
    await ask(list, sent);
    assert.deepEqual(reported, []);
    const plans: PlanOfStatement[] = [];
    for (const query of sent.filter(({ text }) => !text.includes("population_ordinal >") && !text.includes("AS open_instances"))) {
      for (const [setting, statement] of Object.entries(planSettings([]))) {
        if (setting.startsWith("histories")) continue;
        for (const way of waysToPlan(query)) {
          const { Plan: plan, "Execution Time": ms } = await explain(runtime, "ANALYZE, BUFFERS", query, [statement, ...under.get(query)!].join("; "), way);
          plans.push({ setting: `${setting}, ${way}`, query, nodes: nodesOf(plan), ms });
        }
      }
    }
    return plans;
  }
  const nodesOf = (node: PlanNode): readonly PlanNode[] => [node, ...(node.Plans ?? []).flatMap(nodesOf)];
  /** What looked at more rows than `most`, each such step of a plan for itself. */
  const beyond = (plans: readonly PlanOfStatement[], most: number): readonly string[] => plans.flatMap(({ setting, query, nodes }) => nodes.filter((node) => rowsSeen(node) > most)
    .map((node) => `${setting}: ${String(rowsSeen(node))} rows by ${node["Node Type"]} ${node["Index Name"] ?? node["Relation Name"] ?? ""}, of ${query.text.trim().slice(0, 80).replaceAll(/\s+/gu, " ")}`));
  const mostOf = (nodes: readonly PlanNode[]): PlanNode => nodes.reduce((most, node) => rowsSeen(node) > rowsSeen(most) ? node : most);
  const told = ({ setting, query, nodes, ms }: PlanOfStatement): string => {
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
      assert.deepEqual(beyond(plans, mostRows), []);
    });
  }

  for (const [name, [which, place, expected]] of Object.entries(pages)) {
    test(`a search for what every task has ends on ${name} after as many as are counted`, async (context) => {
      const plans = await explained(async (list) => {
        const page = await list.read(which, place, { find: "open review" });
        assert.deepEqual([page.value.tasks.length, page.tasksOfList, page.value.unsearchedBusinessKeys], [expected, countedTasks + 1, undefined]);
      });
      for (const plan of plans) context.diagnostic(told(plan));
      assert.deepEqual(beyond(plans, mostRows), []);
    });
  }

  for (const which of [WorkTaskList.Inbox, WorkTaskList.Claimed]) {
    test(`a search of the ${which} for what no task has goes through its entries once, and through no row of a free task`, async (context) => {
      const plans = await explained(async (list) => {
        const page = await list.read(which, null, { find: "nowhere" });
        assert.deepEqual([page.value.tasks.length, page.tasksOfList], [0, 0]);
      });
      for (const plan of plans) context.diagnostic(told(plan));
      assert.deepEqual(beyond(plans, which === WorkTaskList.Claimed ? held : open - held), []);
      // Without statistics PostgreSQL may take the other index, which reads the rows, until the table is analyzed.
      const own = plans.filter(({ setting, query }) => setting.startsWith("the statistics of these rows,") && query.text.includes("strpos("));
      const large = own.flatMap(({ nodes }) => nodes.filter((node) => node["Relation Name"] === "work_open_tasks" && rowsSeen(node) > mostRows));
      if (which === WorkTaskList.Inbox) assert.deepEqual(large.map((node) => [node["Node Type"], node["Index Name"], node["Heap Fetches"]]), waysToPlan().map(() => ["Index Only Scan", "work_open_tasks_text_idx", 0]));
    });
  }

  test("a search that its page asks again finds the tasks that it shows by their keys", async (context) => {
    const plans = await explained(async (list, sent) => {
      await list.read(WorkTaskList.Inbox, null, { find: "open review" });
      sent.length = 0;
      assert.equal((await list.read(WorkTaskList.Inbox, null, { find: "open review", isRepeated: true })).value.tasks.length, shownTasks);
      assert.equal(sent.filter(({ text }) => text.includes("strpos(")).length, 0);
    }, { sharedForMs: 600_000 });
    for (const plan of plans) context.diagnostic(told(plan));
    assert.deepEqual(beyond(plans, mostRows), []);
  });

  test("what was done after a number is found without going through the actions before it", async (context) => {
    const plans = await explained(async (list, sent) => {
      for (let looks = 0; looks < 2; looks += 1) {
        sent.length = 0;
        await list.read(WorkTaskList.Inbox);
      }
      assert.equal(sent.length, 2, "the page, and what was done after the number of the reading that the looks share");
    }, { sharedForMs: 600_000, doneSharedForMs: 600_000 });
    for (const plan of plans) context.diagnostic(told(plan));
    assert.deepEqual(beyond(plans, mostRows), []);
  });

  test("what somebody does with one task looks at no other, however many there are", async (context) => {
    const plans: PlanOfStatement[] = [];
    // Each statement is explained right before it is sent, in its own transaction: later it would meet what it had stored itself, or wait for its locks.
    const over = runtimeAfter(runtime, async (query, _settings, within) => {
      const explainAll = async (session: PostgresqlSession) => {
        for (const [setting, statement] of Object.entries(planSettings([]))) for (const way of waysToPlan(query)) {
          if (setting.startsWith("histories")) continue;
          await session.query({ text: `SAVEPOINT one_way; ${statement}` });
          const { Plan: plan, "Execution Time": ms } = await explainFor(way, session, "ANALYZE, BUFFERS", query) as Explained;
          await session.query({ text: "ROLLBACK TO SAVEPOINT one_way" });
          plans.push({ setting: `${setting}, ${way}`, query, nodes: nodesOf(plan), ms });
        }
      };
      await (within === null ? runtime.transaction(explainAll) : explainAll(within));
    });
    const [free, done] = [`open-${String(held + 10)}`, `open-${String(held + 20)}`];
    const work = new PostgresqlWorkRepository(over);
    const { audit, ...claim } = claimInput("claim-one", "ada", 0, "claim-one");
    const { audit: releaseAudit, ...release } = releaseInput("release-one", "ada", 1, "release-one");
    const own = <Events extends object>(events: Events): Events => Object.fromEntries(Object.entries(events).map(([name, event]) => [name, { ...event as object, ...reviewOf(free) }])) as Events;
    assert.equal((await new PostgresqlWorkTaskLookup(over).find(reviewOf(free).taskId))?.registration.instance.processInstanceId, free);
    assert.ok(await work.getProcessRegistration(free));
    assert.equal((await work.claimTask({ ...claim, task: reviewOf(free), audit: own(audit) })).kind, "claimed");
    assert.equal((await work.getClaim(reviewOf(free))).claim?.actorId, "ada");
    assert.equal(await work.getClaimReleaseAction("release-one"), null);
    assert.equal((await work.releaseTask({ ...release, task: reviewOf(free), audit: own(releaseAudit) })).kind, "released");
    await completeReview(over, done, "committed");
    assert.equal((await work.getCompletionAction(`complete-${done}`))?.binding.actorId, "ada");
    const ownPlans = plans.filter(({ setting }) => setting.startsWith("the statistics of these rows,"));
    assert.ok(ownPlans.length > 20, String(ownPlans.length));
    for (const plan of ownPlans) context.diagnostic(told(plan));
    assert.deepEqual(beyond(plans, 10), []);
  });

  // The last tests, as they leave the instances old.
  test("of the instances that are behind no more are looked at than are counted, and only the first one where none is too old, however many have ended", async (context) => {
    // The list has yet to show that they are gone.
    await runtime.query({
      text: `
        INSERT INTO bpmn_platform.instance_readings (process_instance_id, read_at_epoch_ms, read_mark, listed_mark, listed_at_epoch_ms, behind_since_epoch_ms, work_action_head, operate_action_head, schema_epoch)
        SELECT convert_to('ended-' || number, 'UTF8'), read_at_epoch_ms, 'missing', 'run:1', read_at_epoch_ms, 1, work_action_head, operate_action_head, schema_epoch
        FROM bpmn_platform.instance_readings, generate_series(1, $1::bigint) AS number WHERE process_instance_id = 'open-1'
      `,
      values: [held],
    });
    await runtime.query({
      text: `
        UPDATE bpmn_platform.instance_readings SET listed_mark = 'run:2', behind_since_epoch_ms = read_at_epoch_ms - 3600000 - numbered.number
        FROM (SELECT process_instance_id AS id, row_number() OVER () AS number FROM bpmn_platform.instance_readings WHERE read_mark <> 'missing') AS numbered
        WHERE process_instance_id = numbered.id AND numbered.number <= $1
      `,
      values: [held],
    });
    await runtime.query({ text: "VACUUM (ANALYZE) bpmn_platform.instance_readings" });
    for (const [ageMs, aged, most] of [[maxAgeMs, undefined, 1], [600_000, countedTasks + 1, countedTasks + 1]] as const) {
      const plans = await explained(async (list) => { assert.equal((await list.read(WorkTaskList.Inbox)).value.aged?.processInstances, aged); }, { maxAgeMs: ageMs });
      const ofBehind = plans.filter(({ query }) => query.text.includes("AS behind"));
      assert.ok(ofBehind.length > 0);
      for (const plan of ofBehind) context.diagnostic(told(plan));
      assert.deepEqual(beyond(ofBehind, most), []);
    }
  });

  test("while the looks at the engine's list stand still, no more readings are looked at than are counted", async (context) => {
    await runtime.query({ text: `UPDATE bpmn_platform.instance_look SET began_at_epoch_ms = began_at_epoch_ms - ${String(2 * maxAgeMs)}, listed_at_epoch_ms = listed_at_epoch_ms - ${String(2 * maxAgeMs)}` });
    await runtime.query({ text: `UPDATE bpmn_platform.instance_readings SET read_at_epoch_ms = read_at_epoch_ms - ${String(2 * maxAgeMs)}, listed_at_epoch_ms = listed_at_epoch_ms - ${String(2 * maxAgeMs)}, behind_since_epoch_ms = CASE WHEN read_mark = 'missing' THEN 1 ELSE behind_since_epoch_ms - ${String(2 * maxAgeMs)} END` });
    await runtime.query({ text: "VACUUM (ANALYZE) bpmn_platform.instance_readings" });
    const plans = await explained(async (list) => {
      await list.read(WorkTaskList.Inbox);
      await list.settled();
      const { aged } = (await list.read(WorkTaskList.Inbox)).value;
      assert.deepEqual([aged?.processInstances, aged?.ofProcessInstances], [countedTasks + 1, open]);
    });
    const ofAges = plans.filter(({ query }) => query.text.includes("AS old"));
    assert.ok(ofAges.length > 0);
    for (const plan of ofAges) context.diagnostic(told(plan));
    assert.deepEqual(beyond(plans, mostRows), []);
  });
}
