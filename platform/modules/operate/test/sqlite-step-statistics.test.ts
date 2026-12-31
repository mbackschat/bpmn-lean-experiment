import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";

import { FailureDiagnosis, maximumNamedStoppedInstances } from "@bpmn-lean/platform-contracts";
import {
  ExecutionPublicationProjectionStatus,
  ExecutionPublicationReconciliationService,
  FlowNodeMetricsAggregationService,
  FlowNodeOccurrenceProjectionStatus,
  FlowNodeOccurrenceReconciliationService,
  SqliteExecutionPublicationRepository,
  SqliteFlowNodeOccurrenceRepository,
  SqliteProcessInstanceRepository,
  SqliteStepStatisticsRepository,
  stoppedInstancesPosition,
} from "@bpmn-lean/platform-operate";
import type { OperateProcessRegistration, StoppedInstancesPosition, StoppedInstancesReading } from "@bpmn-lean/platform-operate";

import { completedPage, current, firstPage, headOnlyPage, pageOf as of, registration, secondPage } from "./execution-publication-fixture.ts";
import { occurrenceFirstPage, occurrenceSecondPage } from "./flow-node-occurrence-fixture.ts";

const { definition } = registration.instance;

async function withStore(run: (store: Awaited<ReturnType<typeof open>>) => Promise<void>): Promise<void> {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-step-statistics-"));
  const store = await open(join(root, "operate.sqlite"));
  try {
    await run(store);
  } finally {
    store.close();
    await rm(root, { recursive: true, force: true });
  }
}

async function open(databaseFile: string) {
  const instances = new SqliteProcessInstanceRepository(databaseFile);
  const clock = { now: 1 };
  const executions = new SqliteExecutionPublicationRepository(databaseFile, 5_000, () => clock.now);
  const occurrences = new SqliteFlowNodeOccurrenceRepository(databaseFile, executions);
  const statistics = new SqliteStepStatisticsRepository(databaseFile);
  let asked = 0;
  const silent = { observe: async () => { asked += 1; return { kind: "unavailable" }; } };
  const metrics = new FlowNodeMetricsAggregationService({
    definitions: { get: async () => definition },
    statistics,
    executions: new ExecutionPublicationReconciliationService({ registrations: instances, publications: executions, gateway: silent }),
    occurrences: new FlowNodeOccurrenceReconciliationService({ publications: occurrences, gateway: silent }),
  });
  const start = async (id: string): Promise<OperateProcessRegistration> => {
    await instances.recordConfirmed({ instance: { ...registration.instance, processInstanceId: id }, locator: registration.locator });
    return (await instances.getRegistration(id))!;
  };
  return {
    instances, executions, occurrences, statistics, start, clock,
    /** An instance with its task done, retained to its end. */
    finish: async (id: string) => {
      const started = await start(id);
      await executions.applyPage(started, of(firstPage(), id));
      await occurrences.applyPage(started, of(occurrenceFirstPage(), id));
      await executions.applyPage(started, of(completedPage(), id));
      await occurrences.applyPage(started, of(occurrenceSecondPage(), id));
      return started;
    },
    /** How many instances the totals hold, the steps as open, completed and cancelled, and who stands beside them. */
    cut: async () => {
      const { totals: { instances: held, steps }, open: beside } = await statistics.cut(definition);
      return [held, Object.fromEntries(steps.map(([elementId, ...counts]) => [elementId, counts])), beside.map(({ instance }) => instance.processInstanceId)];
    },
    /** How many instances the writers of the projections have counted, before any answer counts what they left. */
    held: () => {
      const database = new DatabaseSync(databaseFile, { readOnly: true });
      try { return Number(database.prepare("SELECT coalesce(sum(instances), 0) AS held FROM step_population_totals").get()?.held); } finally { database.close(); }
    },
    metrics: async () => {
      asked = 0;
      const answer = await metrics.get({ processId: definition.processId, version: definition.version });
      return [answer?.kind === "available" ? answer.snapshot.population.processInstances : answer?.kind, asked];
    },
    execute: (sql: string) => {
      const database = new DatabaseSync(databaseFile);
      try { database.exec(sql); } finally { database.close(); }
    },
    close: () => { for (const repository of [statistics, occurrences, executions, instances]) repository.close(); },
  };
}

test("an instance enters the totals with the page that completes it, and no answer asks the engine for it again", async () => {
  await withStore(async ({ start, executions, occurrences, cut, held, metrics }) => {
    const one = await start("one\u0000");
    assert.deepEqual(await cut(), [0, {}, ["one\u0000"]]);
    await executions.applyPage(one, of(firstPage(), "one\u0000"));
    await occurrences.applyPage(one, of(occurrenceFirstPage(), "one\u0000"));
    await executions.applyPage(one, of(completedPage(), "one\u0000"));
    assert.deepEqual(await cut(), [0, {}, ["one\u0000"]], "its last step is not known yet");
    for (let reading = 0; reading < 2; reading += 1) {
      await occurrences.applyPage(one, of(occurrenceSecondPage(), "one\u0000"));
      assert.equal(held(), 1);
      assert.deepEqual(await cut(), [1, { StartEvent_1: [0, 1, 0], Task_1: [0, 1, 0] }, []]);
    }
    assert.deepEqual(await metrics(), [1, 0]);
    await occurrences.replaceFromPages(one, [of(occurrenceFirstPage(3), "one\u0000"), of(occurrenceSecondPage(), "one\u0000")]);
    await executions.replaceFromPages(one, [of(firstPage(3), "one\u0000"), of(completedPage(), "one\u0000")]);
    assert.deepEqual((await cut())[0], 1, "a rebuilt history counts once too");
  });
});

test("an instance that a rebuilt history brings to its end is counted with it, whichever of the two was rebuilt", async () => {
  await withStore(async ({ start, executions, occurrences, held }) => {
    const one = await start("one");
    await executions.applyPage(one, of(firstPage(), "one"));
    await occurrences.applyPage(one, of(occurrenceFirstPage(), "one"));
    await executions.applyPage(one, of(secondPage(), "one"));
    await occurrences.applyPage(one, of(occurrenceSecondPage(), "one"));
    await executions.mark(one, ExecutionPublicationProjectionStatus.Gap);
    await executions.replaceFromPages(one, [of(firstPage(3), "one"), of(completedPage(), "one")]);
    assert.equal(held(), 1);

    const two = await start("two");
    await executions.applyPage(two, of(firstPage(), "two"));
    await occurrences.applyPage(two, of(occurrenceFirstPage(), "two"));
    await executions.applyPage(two, of(completedPage(), "two"));
    await occurrences.mark(two, FlowNodeOccurrenceProjectionStatus.Gap);
    assert.equal(held(), 1);
    await occurrences.replaceFromPages(two, [of(occurrenceFirstPage(3), "two"), of(occurrenceSecondPage(), "two")]);
    assert.equal(held(), 2);
  });
});

test("the reason of a stop that arrives after the last step brings the instance into the totals", async () => {
  await withStore(async ({ start, executions, occurrences, cut, held }) => {
    const one = await start("Instance_1");
    await executions.applyPage(one, firstPage());
    await occurrences.applyPage(one, occurrenceFirstPage());
    await executions.applyPage(one, { ...headOnlyPage(2, false), current: { ...current(2), stopped: "stoppedByEngine" } });
    assert.equal(held(), 1);
    assert.deepEqual(await cut(), [1, { StartEvent_1: [0, 1, 0], Task_1: [1, 0, 0] }, []]);
  });
});

test("every stopped instance is counted and named with its reason and the time it was noticed, the last one first", async () => {
  await withStore(async ({ start, finish, executions, occurrences, statistics, clock }) => {
    assert.deepEqual(await statistics.stoppedInstances(), { count: 0, named: [], nextCursor: null });
    const stopped = (id: string, over: object) => of({ ...headOnlyPage(2, false), current: { ...current(2), ...over } }, id);
    const begin = async (id: string) => {
      const one = await start(id);
      await executions.applyPage(one, of(firstPage(), id));
      await occurrences.applyPage(one, of(occurrenceFirstPage(), id));
      return one;
    };
    const oldest = await begin("began first, stopped last");
    const stop = async (at: number, id: string, over: object) => {
      clock.now = at;
      await executions.applyPage(await begin(id), stopped(id, over));
    };
    await stop(1_000, "without", { stopped: "stoppedByEngine" });
    await stop(2_000, "ended\u0000", { stopped: "endedOutsideEngine" });
    await finish("done");
    await start("running");
    clock.now = 3_000;
    await executions.applyPage(oldest, stopped("began first, stopped last", { stopped: "stoppedByEngine" }));
    const { count, named } = await statistics.stoppedInstances();
    assert.deepEqual([count, named.map(({ instance, stopped: how, stopReason, noticedAt }) => [instance.processInstanceId, how, stopReason, Date.parse(noticedAt)])], [3, [
      ["began first, stopped last", "stoppedByEngine", null, 3_000], ["ended\u0000", "endedOutsideEngine", null, 2_000], ["without", "stoppedByEngine", null, 1_000]]]);
    clock.now = 9_000;
    await executions.applyPage(oldest, stopped("began first, stopped last", { stopped: "stoppedByEngine", stopReason: "waitingInstancesFull" }));
    assert.deepEqual((await statistics.stoppedInstances()).named.map(({ stopReason, noticedAt }) => [stopReason, Date.parse(noticedAt)])[0], ["waitingInstancesFull", 3_000],
      "a reason that is learned later keeps the time");
  });
});

test("a stopped instance whose record is damaged is told of by itself and hides none of the others", async () => {
  await withStore(async ({ start, executions, statistics, clock, execute }) => {
    for (const [index, id] of ["whole", "no identity", "no execution"].entries()) {
      clock.now = index;
      await executions.mark(await start(id), ExecutionPublicationProjectionStatus.EndedOutside);
    }
    execute("UPDATE process_instances SET public_identity_json = '{}' WHERE process_instance_id = 'no identity'");
    execute("UPDATE execution_publications SET current_json = 'no JSON' WHERE process_instance_id = 'no execution'");
    const { count, named, damaged } = await statistics.stoppedInstances();
    assert.deepEqual([count, named.map(({ instance }) => instance.processInstanceId), damaged?.map(({ diagnosis, processInstanceId }) => [diagnosis, processInstanceId])], [3, ["whole"], [
      [FailureDiagnosis.InstanceRecordDamaged, "no execution"], [FailureDiagnosis.InstanceRecordDamaged, "no identity"]]]);
  });
});

test("each of many stopped instances is named, page by page, and one that can be read again leaves the list", async () => {
  await withStore(async ({ start, executions, statistics, clock }) => {
    const ids = Array.from({ length: 2 * maximumNamedStoppedInstances + 1 }, (_, index) => `stopped-${String(index).padStart(3, "0")}`);
    for (const [index, id] of ids.entries()) {
      clock.now = Math.floor(index / 3);
      await executions.mark(await start(id), ExecutionPublicationProjectionStatus.EndedOutside);
    }
    const named: string[] = [];
    let after: StoppedInstancesPosition | null = null;
    for (;;) {
      const page: StoppedInstancesReading = await statistics.stoppedInstances(after);
      assert.equal(page.count, ids.length);
      named.push(...page.named.map(({ instance }) => instance.processInstanceId));
      if (page.nextCursor === null) break;
      after = stoppedInstancesPosition(page.nextCursor);
    }
    assert.deepEqual(named, [...ids].reverse());
    await executions.applyPage(await start(ids[0]!), of(firstPage(), ids[0]!));
    assert.equal((await statistics.stoppedInstances()).count, ids.length - 1);
  });
});

test("an instance that can be read no more stays beside the totals, so that the engine is asked for it again", async () => {
  await withStore(async ({ start, executions, occurrences, cut }) => {
    const one = await start("one");
    await executions.applyPage(one, of(firstPage(), "one"));
    await executions.mark(one, ExecutionPublicationProjectionStatus.EndedOutside);
    const two = await start("two");
    await executions.applyPage(two, of({ ...firstPage(), current: { ...current(2), stopped: "stoppedByEngine" } }, "two"));
    await occurrences.mark(two, FlowNodeOccurrenceProjectionStatus.EndedOutside);
    assert.deepEqual(await cut(), [0, {}, ["one", "two"]]);
  });
});

test("the limit of 100 counts the instances that go on, whatever has finished beside them", async () => {
  await withStore(async ({ start, finish, instances, metrics }) => {
    for (let index = 0; index < 101; index += 1) await finish(`finished-${String(index)}`);
    assert.deepEqual(await metrics(), [101, 0]);
    for (let index = 0; index < 100; index += 1) await start(`running-${String(index)}`);
    assert.deepEqual(await metrics(), ["unavailable", 1], "the engine is asked, and does not answer");
    await instances.recordConfirmed({ instance: { ...registration.instance, processInstanceId: "one too many" }, locator: registration.locator });
    assert.deepEqual(await metrics(), ["unavailable", 0], "nobody asks for so many");
  });
});

test("instances from before the statistics are counted 100 at a time, and another version's not at all", async () => {
  await withStore(async ({ finish, metrics, statistics, execute, cut }) => {
    for (let index = 0; index < 201; index += 1) await finish(`earlier-${String(index)}`);
    execute("DELETE FROM step_contributions; DELETE FROM step_totals; DELETE FROM step_population_totals");
    assert.deepEqual(await metrics(), ["unavailable", 0]);
    assert.deepEqual(await metrics(), [201, 0], "200 are counted, and the last one is read as before");
    assert.deepEqual(await cut(), [201, { StartEvent_1: [0, 201, 0], Task_1: [0, 201, 0] }, []]);
    assert.deepEqual(await statistics.cut({ ...definition, version: 2 }), {
      totals: { instances: 0, stopped: { stoppedByEngine: 0, endedOutsideEngine: 0, stoppedUnknown: 0 }, withoutSteps: 0, withGap: 0, released: 0, steps: [] }, open: [] });
  });
});

test("damaged steps keep their instance out of the totals and do not stop its execution from being stored", async () => {
  await withStore(async ({ start, executions, occurrences, cut, execute }) => {
    const one = await start("Instance_1");
    await executions.applyPage(one, firstPage());
    await occurrences.applyPage(one, occurrenceFirstPage());
    execute("UPDATE flow_node_occurrences SET occurrence_json = '{}'");
    await executions.applyPage(one, { ...headOnlyPage(2, false), current: { ...current(2), stopped: "stoppedByEngine" } });
    assert.equal((await executions.get("Instance_1"))?.current?.stopped, "stoppedByEngine");
    await assert.rejects(cut(), TypeError);
  });
});
