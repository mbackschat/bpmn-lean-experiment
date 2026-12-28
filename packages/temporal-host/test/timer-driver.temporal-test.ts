/**
 * The driver of a Timer start on the pinned server, whose clock is this computer's: it starts one instance for each date, once,
 * whatever becomes of the Workers meanwhile, a later release goes on with one that sleeps, and orders and reads reach it
 * across its Runs and after its end.
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { after, before, test } from "node:test";
import { fileURLToPath } from "node:url";

import type { TestWorkflowEnvironment } from "@temporalio/testing";
import { DefaultLogger, Worker, bundleWorkflowCode, type WorkflowBundleWithSourceMap } from "@temporalio/worker";

import { ProcessClient, Scheduling, TimerClient, processInstanceWorkflowId } from "@bpmn-lean/temporal-host/client";
import { TimerDriverState, timerDriverWorkflowId, type TimerDriverView, type TimerName, type TimerOrderState } from "@bpmn-lean/temporal-host/host";
import { createCachedLocalEnvironment } from "@bpmn-lean/temporal-host/testing";
import { replayHistory } from "@bpmn-lean/temporal-host/worker";
import { timerInstanceId } from "@bpmn-lean/kernel";

import { wireProgram } from "./fixtures/boundary-sequence.ts";
import { createdPopulation } from "./fixtures/created-population.ts";
import { servedBy, until } from "./fixtures/live-instance.ts";

const { openEngineWorker } = await import(new URL("../dist/engine-worker.js", import.meta.url).href) as typeof import("../src/engine-worker.ts");
const { workerParts } = await import(new URL("../dist/worker.js", import.meta.url).href) as typeof import("../src/worker.ts");

const { Active, Held, Finished, Replaced } = TimerDriverState;
const config = { scheduling: Scheduling.Durable, historyEventBudget: null };
let environment: TestWorkflowEnvironment;
let laterRelease: WorkflowBundleWithSourceMap;

before(async () => {
  environment = await createCachedLocalEnvironment({ identity: "timer-driver",
    downloadDirectory: fileURLToPath(new URL("../../../.cache/temporal-cli/", import.meta.url)) });
  // Another bundle than the engine's own, whose driver is the engine's.
  laterRelease = await bundleWorkflowCode({ workflowsPath: fileURLToPath(new URL("./fixtures/unreplayable-workflows.ts", import.meta.url)),
    logger: new DefaultLogger("ERROR") });
}, { timeout: 60_000 });
after(async () => { await environment.teardown(); }, { timeout: 60_000 });

/** A population of its own whose deployment, by the request `v1`, starts at each date of `cycle` and then waits. */
async function timed(cycle: string) {
  const { client } = environment;
  const queue = `timer-${randomUUID()}`;
  const population = await createdPopulation(client, queue, queue, config);
  const program = await wireProgram("message", [], `<bpmn:userTask id="Wait"/><bpmn:sequenceFlow id="F0" sourceRef="Start" targetRef="Wait"/><bpmn:sequenceFlow id="F1" sourceRef="Wait" targetRef="End"/>`,
    null, { key: "Timed", starting: `<bpmn:timerEventDefinition id="StartD"><bpmn:timeCycle>${cycle}</bpmn:timeCycle></bpmn:timerEventDefinition>` });
  const timers = new TimerClient(client, queue, config);
  const processes = new ProcessClient(client, queue);
  let name: TimerName = { population: queue, deploymentId: 0, startEvent: "Start" };
  let deployedAtMs = 0;
  const deploy = async (request: string): Promise<void> => {
    const answer = await population.registerDeployment({ deploymentRequestId: request, label: null, digest: request, program });
    if (!("deploymentId" in answer)) throw new Error(`deployment refused: ${answer.refused}`);
    if (request === "v1") {
      name = { ...name, deploymentId: answer.deploymentId };
      deployedAtMs = answer.deployedAtMs;
    }
  };
  const read = async (): Promise<TimerDriverView> => await timers.read(name) ?? assert.fail("there is no driver");
  return {
    queue, deploy, read,
    driver: () => client.workflow.getHandle(timerDriverWorkflowId(queue, name.deploymentId, "Start")),
    order: (state: TimerOrderState, revision: number) => timers.order(name, { state, revision }),
    dueMs: (period: number, periodMs: number) => deployedAtMs + period * periodMs,
    /** Whether the date `dueMs` started its instance. */
    began: async (dueMs: number) => await processes.describe(processInstanceWorkflowId(queue, timerInstanceId(name.deploymentId, "Start", dueMs))) !== null,
  };
}

const skipped = (view: TimerDriverView): number => view.notMade.filter(({ reason }) => reason === "skipped").reduce((sum, { count }) => sum + count, 0);
const settled = (label: string, read: () => Promise<TimerDriverView>, done: (view: TimerDriverView) => boolean) => until(label, read, done, 40_000);

/** Lets another release serve `queue`, with the engine's Activities, while `work` goes on. */
async function laterServing(queue: string, work: () => Promise<void>): Promise<void> {
  const connection = environment.nativeConnection;
  const { engine, waiting } = workerParts({ taskQueue: queue, scriptTimeoutMs: 1_000, callsPerHandler: 1, effects: [] });
  const serving = await openEngineWorker({ connection, ...engine, workflowBundle: laterRelease });
  const answering = await Worker.create({ connection, ...waiting });
  const over = serving.run();
  try {
    await answering.runUntil(work);
  } finally {
    serving.shutdown();
    await over;
  }
}

test("a counted cycle starts one instance for each date and ends, which is read without a Worker", { timeout: 90_000 }, async (context) => {
  const { queue, deploy, order, read, began, dueMs, driver } = await timed("R4/PT3S");
  await servedBy(environment.nativeConnection, queue, [], async () => {
    await deploy("v1");
    assert.equal((await order(Active, 0))?.taken, true);
    assert.equal((await order(Active, 0))?.view.revision, 1, "sent again it is the same order");
    await settled("the last date", read, ({ state }) => state === Finished);
  });
  const view = await read();
  const starts = await Promise.all([1, 2, 3, 4].map((period) => began(dueMs(period, 3_000))));
  // A loaded computer may be late for a date, which is then counted and not started.
  assert.equal(starts.filter(Boolean).length + skipped(view), 4, JSON.stringify(view));
  assert.deepEqual([view.nextDueMs, view.notMade.filter(({ reason }) => reason !== "skipped")], [null, []]);
  const history = await driver().fetchHistory();
  context.diagnostic(`${String(history.events?.length)} Events for ${String(starts.filter(Boolean).length)} dates`);
  await replayHistory(history, driver().workflowId);
});

test("without a Worker for several dates one start comes late, once, and another release goes on with the sleeping driver", { timeout: 120_000 }, async () => {
  const { queue, deploy, order, read, began, dueMs } = await timed("R/PT5S");
  let nextDueMs: number | null = null;
  await servedBy(environment.nativeConnection, queue, [], async () => {
    await deploy("v1");
    await order(Active, 0);
    ({ nextDueMs } = await settled("the first start", read, (view) => view.lastStart !== null && view.nextDueMs !== null));
  });
  const missed = nextDueMs!;
  await until("three dates", async () => Date.now(), (now) => now > missed + 11_000);
  await laterServing(queue, async () => {
    await settled("the next start on time", read, ({ lastStart }) => lastStart!.dueMs > missed + 10_000);
  });
  await servedBy(environment.nativeConnection, queue, [], async () => {
    const view = await read();
    assert.deepEqual(view.notMade.map(({ reason }) => reason), ["skipped"], JSON.stringify(view));
    assert.deepEqual([await began(missed), await began(missed + 5_000), await began(missed + 10_000)], [true, false, false]);
    assert.ok(view.notMade[0]!.firstDueMs === missed + 5_000 && skipped(view) >= 2);
    assert.ok(view.lastStart!.dueMs >= dueMs(5, 5_000));
  });
});

test("a held driver starts nothing, a later version ends one, and its end is read without a Worker", { timeout: 120_000 }, async () => {
  const { queue, deploy, order, read, began } = await timed("R/PT3S");
  await servedBy(environment.nativeConnection, queue, [], async () => {
    await deploy("v1");
    await order(Active, 0);
    const first = await settled("the first start", read, ({ lastStart, nextDueMs }) => lastStart !== null && nextDueMs !== null);
    assert.equal((await order(Held, 1))?.view.state, Held);
    const held = await settled("no start under way", read, ({ underWayDueMs }) => underWayDueMs === null);
    await until("two dates", async () => Date.now(), (now) => now > first.nextDueMs! + 4_000);
    const still = await read();
    assert.deepEqual([still.lastStart, still.notMade], [held.lastStart, held.notMade]);
    assert.ok(still.nextDueMs! > Date.now() - 1_000, "it names the date a release would go on with");
    assert.equal((await order(Active, 1))?.taken, false, "an older revision");
    const releasedMs = Date.now();
    assert.equal((await order(Active, 2))?.taken, true);
    const on = await settled("a start after the release", read, ({ lastStart }) => lastStart!.dueMs !== held.lastStart!.dueMs);
    assert.ok(on.lastStart!.dueMs > releasedMs - 1_000 && await began(on.lastStart!.dueMs));
    await deploy("v2");
    assert.equal((await settled("its end", read, ({ state }) => state === Replaced)).stoppedBy, null);
  });
  assert.equal((await read()).state, Replaced);
  assert.equal((await order(Held, 3))?.taken, false);
});

test("a driver keeps its state, its orders and its dates over a change of Run", { timeout: 120_000 }, async (context) => {
  const { queue, deploy, order, read, driver } = await timed("R/PT5S");
  await servedBy(environment.nativeConnection, queue, [], async () => {
    await deploy("v1");
    await order(Active, 0);
    const { runId } = await driver().describe();
    // Every order is five Events, taken or not, and the server suggests a new Run at 4,096.
    let sent = 0;
    for (; (await driver().describe()).runId === runId; sent += 200) {
      assert.ok(sent < 2_000, "no new Run");
      for (let batch = 0; batch < 25; batch += 1) await Promise.all(Array.from({ length: 8 }, () => order(Held, 77)));
    }
    context.diagnostic(`a new Run after at most ${String(sent)} orders`);
    const over = await read();
    assert.deepEqual([over.state, over.revision], [Active, 1]);
    const next = await settled("a start of the new Run", read, ({ lastStart }) => lastStart !== null && lastStart.dueMs !== over.lastStart?.dueMs);
    assert.deepEqual(next.notMade.filter(({ reason }) => reason !== "skipped"), []);
  });
});
