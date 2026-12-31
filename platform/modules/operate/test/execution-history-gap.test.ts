import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";

import { FailureDiagnosis, FlowNodeMetricsResultKind } from "@bpmn-lean/platform-contracts";
import type { ExecutionHistoryGap, ExecutionPublicationPage, FlowNodeOccurrencePage } from "@bpmn-lean/platform-contracts";
import {
  applyExecutionPublicationPage,
  ExecutionPublicationCursorError,
  ExecutionPublicationIntegrityError,
  ExecutionPublicationReconciliationKind,
  ExecutionPublicationReconciliationService,
  FlowNodeMetricsAggregationService,
  FlowNodeOccurrenceReconciliationKind,
  FlowNodeOccurrenceReconciliationService,
  SqliteExecutionPublicationRepository,
  SqliteFlowNodeOccurrenceRepository,
  SqliteProcessInstanceRepository,
  SqliteStepStatisticsRepository,
  withExecutionHistoryGap,
} from "@bpmn-lean/platform-operate";

import { completedPage, current, firstPage, identity, registration, secondPage } from "./execution-publication-fixture.ts";
import { occurrenceFirstPage, occurrenceSecondPage } from "./flow-node-occurrence-fixture.ts";
import { storedExecution } from "./stored-occurrence-pair-fixture.ts";

const { definition } = registration.instance;

/** One step of a Timer, from `revision - 1` to `revision`. */
const timerStep = (revision: number) => ({
  commandId: `command-timer-${String(revision)}`, fromRevision: revision - 1, throughRevision: revision,
  transitions: [{ revision, role: { kind: "input", input: "timerFire" }, element: "Timer_1", sourceType: "boundaryEvent" }],
} as const);
const executionBatches = [...firstPage().batches, ...secondPage().batches, timerStep(4), timerStep(5), timerStep(6), timerStep(7)];
const occurrenceBatches = [...occurrenceFirstPage().batches, ...occurrenceSecondPage().batches,
  ...[4, 5, 6, 7].map((revision) => ({ ...timerStep(revision), transitions: [] }))];

/** An engine whose instance ran from revision 0 to 7 in several Runs, of which it reaches those after `goneThrough` alone. */
function engine() {
  const state = { goneThrough: 0, head: 6, early: false, completed: false, terminated: false, silent: false, asked: [] as number[] };
  const answer = (batches: readonly Readonly<{ fromRevision: number; throughRevision: number }>[], after: number, head: object) => {
    if (state.silent) return { kind: "unavailable" };
    if (after < state.goneThrough) return { kind: "gap", retainedAfterRevision: state.goneThrough, early: state.early };
    const [next] = batches.filter(({ fromRevision, throughRevision }) => fromRevision === after && throughRevision <= state.head);
    const through = next?.throughRevision ?? after;
    return { kind: "available", page: {
      ...identity, requestedAfterRevision: after, pageThroughRevision: through, headRevision: state.head,
      batches: next === undefined ? [] : [next], ...(through === state.head ? head : "current" in head ? { current: null } : {}),
    } };
  };
  return {
    state,
    execution: (after: number) => answer(executionBatches, after, {
      current: state.completed ? { ...completedPage().current, revision: state.head }
        : { ...current(state.head), ...(state.terminated ? { stopped: "endedOutsideEngine" } : {}) },
    }),
    occurrences: (after: number) => answer(occurrenceBatches, after, {}),
  };
}

type Engine = ReturnType<typeof engine>;
type Observing = Readonly<{ afterRevision: number }>;

async function withLocalStore(run: (store: Awaited<ReturnType<typeof open>>, runs: Engine) => Promise<void>): Promise<void> {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-history-gap-"));
  const runs = engine();
  const store = await open(join(root, "operate.sqlite"), runs);
  try {
    await run(store, runs);
  } finally {
    store.close();
    await rm(root, { recursive: true, force: true });
  }
}

async function open(databaseFile: string, runs: Engine) {
  const instances = new SqliteProcessInstanceRepository(databaseFile);
  const executions = new SqliteExecutionPublicationRepository(databaseFile);
  const occurrences = new SqliteFlowNodeOccurrenceRepository(databaseFile, executions);
  const statistics = new SqliteStepStatisticsRepository(databaseFile);
  await instances.recordConfirmed({ instance: registration.instance, locator: registration.locator });
  const registered = (await instances.getRegistration("Instance_1"))!;
  const reader = (observe: (request: Observing) => Promise<unknown> = async ({ afterRevision }) => {
    runs.state.asked.push(afterRevision);
    return runs.execution(afterRevision);
  }) => new ExecutionPublicationReconciliationService({ registrations: instances, publications: executions, gateway: { observe }, now: () => 5_000 });
  const occurrenceReader = new FlowNodeOccurrenceReconciliationService({
    publications: occurrences, gateway: { observe: async ({ afterRevision }) => runs.occurrences(afterRevision) },
  });
  const metrics = new FlowNodeMetricsAggregationService({ definitions: { get: async () => definition }, statistics, executions: reader(), occurrences: occurrenceReader });
  return {
    executions, occurrences, registered, reader, occurrenceReader,
    storeIdentity: (json: string) => {
      const database = new DatabaseSync(databaseFile);
      try { database.prepare("UPDATE process_instances SET public_identity_json = ?").run(json); } finally { database.close(); }
    },
    read: async () => await reader().reconcile("Instance_1"),
    /** The population and the counted elements. */
    metrics: async () => {
      const answer = await metrics.get({ processId: definition.processId, version: definition.version });
      if (answer?.kind !== FlowNodeMetricsResultKind.Available) return answer?.kind;
      const { population: { processInstances, withoutSteps, withGap }, flowNodes } = answer.snapshot;
      return [processInstances, withoutSteps, withGap, flowNodes.map(({ elementId }) => elementId)];
    },
    gaps: async () => (await executions.get("Instance_1"))?.gaps.map(({ afterRevision, throughRevision, early }) => [afterRevision, throughRevision, early === true]),
    close: () => { for (const each of [instances, executions, occurrences, statistics]) each.close(); },
  };
}

const gap = (afterRevision: number, throughRevision: number): ExecutionHistoryGap => ({ afterRevision, throughRevision, noticedAtEpochMs: 5_000 });
const across = (after: number, head = 6): ExecutionPublicationPage => ({
  ...identity, requestedAfterRevision: after, pageThroughRevision: head, headRevision: head,
  batches: executionBatches.filter(({ fromRevision, throughRevision }) => fromRevision >= after && throughRevision <= head), current: current(head),
});

test("the page after a gap is taken only where the gap is declared, and the gap only at the head", () => {
  const stored = storedExecution(firstPage());
  assert.throws(() => applyExecutionPublicationPage(stored, across(4)), ExecutionPublicationIntegrityError);
  for (const wrong of [gap(0, 4), gap(3, 4), gap(2, 2)]) assert.throws(() => withExecutionHistoryGap(stored, wrong), ExecutionPublicationIntegrityError);
  const next = applyExecutionPublicationPage(withExecutionHistoryGap(stored, gap(2, 4)), across(4));
  assert.deepEqual([next.status, next.headRevision, next.producerHeadRevision, next.gaps], ["healthy", 6, 6, [gap(2, 4)]]);
  assert.deepEqual(next.batches.map(({ throughRevision }) => throughRevision), [2, 5, 6]);
  assert.throws(() => applyExecutionPublicationPage(withExecutionHistoryGap(stored, gap(2, 3)), across(4)), ExecutionPublicationIntegrityError, "a step after the gap is missing");
});

test("a page that arrives after its gap was entered changes nothing, and one that contradicts what is stored is refused", () => {
  const stored = applyExecutionPublicationPage(withExecutionHistoryGap(storedExecution(firstPage()), gap(2, 4)), across(4));
  assert.deepEqual(applyExecutionPublicationPage(stored, across(2)), stored);
  assert.deepEqual(applyExecutionPublicationPage(stored, across(2, 4)), stored);
  const [begin, ...rest] = across(0).batches;
  assert.throws(() => applyExecutionPublicationPage(stored, { ...across(0), batches: [{ ...begin!, commandId: "another" }, ...rest] }), ExecutionPublicationIntegrityError);
});

test("a Run that was removed is one gap in the page and the export, with the steps after it, and the statistics leave the instance out", async () => {
  await withLocalStore(async ({ executions, occurrences, occurrenceReader, read, metrics, gaps, storeIdentity }, { state }) => {
    state.head = 2;
    assert.deepEqual(await occurrences.listWithGap(), { count: 0, first: [] });
    assert.equal((await read()).kind, ExecutionPublicationReconciliationKind.Available);
    assert.deepEqual(await metrics(), [1, 0, 0, ["StartEvent_1", "Task_1"]]);
    Object.assign(state, { head: 6, goneThrough: 4, early: true });
    const result = await read();
    if (result.kind !== ExecutionPublicationReconciliationKind.Available) return assert.fail(result.kind);
    assert.deepEqual([result.projection.headRevision, await gaps()], [6, [[2, 4, true]]]);
    const missing = { ...gap(2, 4), early: true };
    const whole = await executions.export("Instance_1");
    assert.deepEqual([whole?.gaps, whole?.batches.map(({ throughRevision }) => throughRevision)], [[missing], [2, 5, 6]]);
    const page = async (afterRevision: number, limit: number) => {
      const answer = await executions.page("Instance_1", { afterRevision, limit });
      return [answer?.batches.length, answer?.gaps, answer?.pageThroughRevision];
    };
    assert.deepEqual(await page(0, 1), [1, [missing], 4]);
    assert.deepEqual(await page(2, 1), [1, [missing], 5]);
    assert.deepEqual(await page(4, 1), [1, [], 5]);
    await assert.rejects(page(3, 1), ExecutionPublicationCursorError);
    assert.deepEqual(await metrics(), [1, 0, 1, []]);
    assert.equal((await occurrenceReader.reconcile(registration)).kind, FlowNodeOccurrenceReconciliationKind.Lost);
    assert.deepEqual(await occurrences.listWithGap(), { count: 1, first: [registration.instance] });
    const listed = async () => {
      const { count, first, damaged } = await occurrences.listWithGap();
      return [count, first.length, damaged?.map(({ diagnosis, processInstanceId }) => [diagnosis, processInstanceId])];
    };
    const damaged = [1, 0, [[FailureDiagnosis.InstanceRecordDamaged, "Instance_1"]]];
    const identity = JSON.stringify(registration.instance);
    for (const wrong of ["{}", '{"processInst', identity.replace("Instance_1", "Instance_2")]) {
      storeIdentity(wrong);
      assert.deepEqual(await listed(), damaged, wrong.slice(0, 20));
    }
    storeIdentity(identity);
    assert.deepEqual(await listed(), [1, 1, undefined]);
    Object.assign(state, { head: 7, completed: true });
    assert.deepEqual(await metrics(), [1, 0, 1, []]);
    state.silent = true;
    state.asked.length = 0;
    assert.deepEqual([await metrics(), state.asked], [[1, 0, 1, []], []], "an instance that is over is in the totals");
  });
});

test("Runs that go one after the other leave gaps that follow on one another, from the beginning or up to the head", async () => {
  await withLocalStore(async ({ executions, read, gaps }, { state }) => {
    Object.assign(state, { goneThrough: 2, head: 3 });
    await read();
    Object.assign(state, { goneThrough: 5, head: 5 });
    await read();
    assert.deepEqual(await gaps(), [[0, 2, false], [3, 5, false]]);
    const whole = await executions.export("Instance_1");
    assert.deepEqual([whole?.batches.map(({ throughRevision }) => throughRevision), whole?.headRevision, whole?.current.revision], [[3], 5, 5]);
    assert.equal((await executions.page("Instance_1", { afterRevision: 3 }))?.current?.revision, 5, "a page may hold nothing but a gap");
  });
});

test("a gap is entered only with the page after it, and one that has grown meanwhile as it is by then", async () => {
  await withLocalStore(async ({ reader, read, gaps }, runs) => {
    runs.state.goneThrough = 3;
    let asked = 0;
    const silentAfterwards = reader(async ({ afterRevision }) => {
      asked += 1;
      return asked === 1 ? runs.execution(afterRevision) : { kind: "unavailable" };
    });
    assert.equal((await silentAfterwards.reconcile("Instance_1")).kind, ExecutionPublicationReconciliationKind.Unavailable);
    assert.deepEqual([asked, await gaps()], [2, []]);
    runs.state.goneThrough = 5;
    await read();
    assert.deepEqual(await gaps(), [[0, 5, false]]);
  });
});

test("two readers at one gap enter it once, and a page read before the Run was removed changes nothing after it", async () => {
  await withLocalStore(async ({ executions, occurrences, registered, read, gaps }, { state }) => {
    const early = across(0, 3);
    state.goneThrough = 4;
    assert.deepEqual((await Promise.all([read(), read()])).map(({ kind }) => kind),
      [ExecutionPublicationReconciliationKind.Available, ExecutionPublicationReconciliationKind.Available]);
    assert.deepEqual(await gaps(), [[0, 4, false]]);
    const stored = await executions.get("Instance_1");
    assert.deepEqual(await executions.applyPage(registered, across(4), gap(0, 4)), stored, "the slower one finds the head moved");
    assert.deepEqual(await executions.applyPage(registered, early), stored);
    const lost = await occurrences.get("Instance_1");
    assert.equal(lost?.status, "lost");
    assert.deepEqual(await occurrences.applyPage(registered, { ...occurrenceFirstPage(), headRevision: 6 } as FlowNodeOccurrencePage), lost);
  });
});

test("steps that are behind a gap the execution had already passed stop there, also of an instance that is over", async () => {
  await withLocalStore(async ({ read, metrics, occurrenceReader, gaps }, { state }) => {
    Object.assign(state, { completed: true });
    await read();
    state.goneThrough = 6;
    assert.deepEqual(await gaps(), []);
    assert.deepEqual(await metrics(), [1, 0, 1, []]);
    assert.equal((await occurrenceReader.reconcile(registration, 6)).kind, FlowNodeOccurrenceReconciliationKind.Lost);
    state.silent = true;
    assert.deepEqual(await metrics(), [1, 0, 1, []]);
  });
});

test("a gap that reaches to the end of a finished or a terminated instance closes it, with the state at its end", async () => {
  for (const end of ["completed", "terminated"] as const) {
    await withLocalStore(async ({ executions, read, metrics, gaps }, { state }) => {
      state.head = 2;
      await read();
      Object.assign(state, { head: 6, goneThrough: 6, [end]: true });
      const result = await read();
      if (result.kind !== ExecutionPublicationReconciliationKind.Available) return assert.fail(result.kind);
      const { current: last } = result.projection;
      assert.deepEqual([await gaps(), last?.revision, last?.state.status, last?.stopped], end === "completed"
        ? [[[2, 6, false]], 6, "completed", undefined] : [[[2, 6, false]], 6, "running", "endedOutsideEngine"]);
      assert.deepEqual((await executions.export("Instance_1"))?.batches.length, 1);
      state.silent = true;
      state.asked.length = 0;
      assert.deepEqual([(await read()).kind, await metrics(), state.asked], [ExecutionPublicationReconciliationKind.Available, [1, 0, 1, []], []], "nobody asks for it again");
    });
  }
});

test("steps that were not read when the execution entered a gap stay where they are, before the gap too", async () => {
  await withLocalStore(async ({ occurrences, read, metrics }, { state }) => {
    state.head = 2;
    await read();
    Object.assign(state, { head: 6, goneThrough: 4 });
    await read();
    const stored = await occurrences.get("Instance_1");
    assert.deepEqual([stored?.status, stored?.headRevision, stored?.occurrences], ["lost", 0, []]);
    assert.deepEqual(await metrics(), [1, 0, 1, []]);
  });
});
