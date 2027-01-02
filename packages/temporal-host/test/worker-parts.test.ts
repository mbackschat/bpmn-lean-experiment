/** What the Workers of one process serve, by Task Queue (`worker.ts`), and the lists of handlers no process can serve. */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { NativeConnection, WorkerOptions } from "@temporalio/worker";

import type { EffectHandler } from "../src/handler-contract.ts";
import { serverPlaces } from "./temporal-stand-in.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { createHostWorker, openScriptWorker, waitingPlaces, workerParts } = await load("worker") as typeof import("../src/worker.ts");
const { EngineWorker } = await load("engine-worker") as typeof import("../src/engine-worker.ts");
const { DiscardableWorker } = await load("sdk-worker") as typeof import("../src/sdk-worker.ts");
const { populationCapacity } = await load("population") as typeof import("../src/population.ts");
const { scriptProcessLimits } = await load("script-processes") as typeof import("../src/script-processes.ts");
const { handlerQueue, intakeQueue, roomQueue, scriptQueue, waitingQueue } = await load("handler-queue") as typeof import("../src/handler-queue.ts");
const { EffectResultKind } = await load("port") as typeof import("../src/port.ts");

const handler: EffectHandler = async () => ({ kind: EffectResultKind.Success, outputs: [] });
const ship = { protocol: "p", operation: "ship", handler };
const bill = { protocol: "p", operation: "bill", handler };
const parts = (change: Partial<Parameters<typeof workerParts>[0]> = {}) =>
  workerParts({ taskQueue: "q", effects: [ship, bill], scriptTimeoutMs: 1_000, ...change });

test("each handler has a Worker on its own queue that serves nothing but effects, with places of its own", () => {
  const { engine, handlers } = parts();
  assert.equal(engine.taskQueue, "q");
  assert.ok(!("evaluateScript" in engine.activities) && !("executeEffect" in engine.activities), "the engine's Worker takes no effect and no Script");
  assert.deepEqual(handlers.map(({ activities, ...rest }) => ({ ...rest, serves: Object.keys(activities) })), [ship, bill].map((key) => ({
    taskQueue: handlerQueue("q", key), serves: ["executeEffect"], maxConcurrentActivityTaskExecutions: 100, maxConcurrentActivityTaskPolls: 2 })));
  assert.deepEqual(parts({ effects: [] }).handlers, [], "a process may serve no handler");
  const [single] = parts({ callsPerHandler: 1 }).handlers;
  assert.deepEqual([single?.maxConcurrentActivityTaskExecutions, single?.maxConcurrentActivityTaskPolls], [1, 1]);
});

test("the Activities that wait for the population ingress have a Worker and places of their own, and the engine's Worker takes none of them", () => {
  const { engine, waiting } = parts();
  assert.equal(waiting.taskQueue, waitingQueue("q"));
  assert.deepEqual([waiting.maxConcurrentActivityTaskExecutions, waiting.maxConcurrentActivityTaskPolls], [waitingPlaces, waitingPlaces]);
  assert.ok("registerPopulation" in waiting.activities);
  assert.deepEqual(Object.keys(waiting.activities).filter((name) => name in engine.activities), []);
});

test("Scripts have a Worker of their own that takes no more than there are processes, so the others wait at Temporal and hold nothing", () => {
  const { activities, ...scripts } = parts().scripts;
  assert.deepEqual(Object.keys(activities), ["evaluateScript"]);
  assert.deepEqual(scripts, { taskQueue: scriptQueue("q"), maxConcurrentActivityTaskExecutions: scriptProcessLimits.places, maxConcurrentActivityTaskPolls: 2 });
});

test("the Activities that wait for a fan-out leave a place that turns over, and all of them beside waiting clients fit the server's places", () => {
  // Timer firings as long as their commands wait, and the question of the one chain being reached (`registrationVerdict`).
  assert.ok(waitingPlaces > populationCapacity.commandsWaiting + 1);
  assert.ok(waitingPlaces + populationCapacity.commandsWaiting <= serverPlaces);
});

test("each Worker that runs Workflows polls every partition of the engine's queue twice and its own instances no less than without a setting", async (context) => {
  const opened: WorkerOptions[] = [];
  const idle = { run: async () => undefined, shutdown: () => undefined, getState: () => "INITIALIZED", discard: async () => undefined, onFailed: () => undefined };
  const create = async (options: WorkerOptions) => { opened.push(options); return idle; };
  for (const type of [EngineWorker, DiscardableWorker]) context.mock.method(type, "create", create as never);
  await createHostWorker({ connection: {} as NativeConnection, taskQueue: "q", effects: [ship], scriptTimeoutMs: 1_000 });
  assert.equal(opened.length, 6);
  assert.deepEqual(new Map(opened.map(({ taskQueue, workflowBundle }) => [taskQueue, workflowBundle !== undefined])),
    new Map([["q", true], [waitingQueue("q"), false], [intakeQueue("q"), true], [roomQueue(intakeQueue("q")), false], [scriptQueue("q"), false], [handlerQueue("q", ship), false]]));
  // The defaults and the split of the SDK's core 1.27.0 (`worker/mod.rs`, `resolve_effective_behavior`; `pollers/sticky.rs`, `sticky_poller_behavior`).
  const [unsetPolls, unsetRatio] = [5, 0.2];
  const split = (polls = unsetPolls, ratio = unsetRatio) => {
    const common = Math.max(1, Math.floor(polls * ratio));
    return { polls, common, own: Math.max(1, polls - common) };
  };
  const partitions = 4;
  for (const runs of opened.filter(({ workflowBundle }) => workflowBundle !== undefined)) {
    const { polls, common, own } = split(runs.maxConcurrentWorkflowTaskPolls, runs.nonStickyToStickyPollRatio);
    assert.ok(common >= 2 * partitions, `${String(common)} polls on the common queue of ${runs.taskQueue}`);
    assert.ok(own >= split().own, `${String(own)} polls for what the Worker of ${runs.taskQueue} holds`);
    assert.ok(polls + 40 <= runs.maxConcurrentWorkflowTaskExecutions!, "forty instances may wait to be rebuilt beside every poll, and others still get their places");
  }
});

test("a list no process can serve is refused before a Worker exists", () => {
  assert.throws(() => parts({ effects: [ship, bill, { ...ship }] }), /twice/u);
  assert.throws(() => parts({ effects: [{ ...ship, operation: "" }] }), /nonempty/u);
  assert.throws(() => parts({ taskQueue: handlerQueue("q", ship) }), /handler's own/u);
  assert.throws(() => parts({ taskQueue: waitingQueue("q") }), /waiting Activities/u);
  assert.throws(() => parts({ taskQueue: scriptQueue("q") }), /Scripts/u);
  for (const callsPerHandler of [0, -1, 1.5, Number.NaN]) assert.throws(() => parts({ callsPerHandler }), /positive integer/u);
});

test("a Script limit that a Script's Activity could not keep is refused before a Worker exists", () => {
  for (const scriptTimeoutMs of [1, 55_000]) assert.ok(parts({ scriptTimeoutMs }));
  for (const scriptTimeoutMs of [0, -1, 1.5, 55_001, Number.NaN]) {
    assert.throws(() => parts({ scriptTimeoutMs }), { name: "TypeError", message: `scriptTimeoutMs must be a whole number from 1 to 55000, not ${String(scriptTimeoutMs)}` });
  }
});

test("the Worker of the Scripts opens only once a process for them stood ready", async () => {
  const steps: string[] = [];
  const opening = (begin: () => Promise<void>) => openScriptWorker({ begin }, async () => { steps.push("open"); return {} as never; });
  await opening(async () => { steps.push("ready"); });
  assert.deepEqual(steps, ["ready", "open"]);
  await assert.rejects(opening(() => Promise.reject(new Error("no process"))), /no process/u);
  assert.deepEqual(steps, ["ready", "open"]);
});
