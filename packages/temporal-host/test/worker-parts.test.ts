/** What the Workers of one process serve, by Task Queue (`worker.ts`), and the lists of handlers no process can serve. */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { EffectHandler } from "../src/handler-contract.ts";
import { serverPlaces } from "./temporal-stand-in.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { waitingPlaces, workerParts } = await load("worker") as typeof import("../src/worker.ts");
const { populationCapacity } = await load("population") as typeof import("../src/population.ts");
const { handlerQueue, waitingQueue } = await load("handler-queue") as typeof import("../src/handler-queue.ts");
const { EffectResultKind } = await load("port") as typeof import("../src/port.ts");

const handler: EffectHandler = async () => ({ kind: EffectResultKind.Success, outputs: [] });
const ship = { protocol: "p", operation: "ship", handler };
const bill = { protocol: "p", operation: "bill", handler };
const parts = (change: Partial<Parameters<typeof workerParts>[0]> = {}) =>
  workerParts({ taskQueue: "q", effects: [ship, bill], scriptTimeoutMs: 1_000, ...change });

test("each handler has a Worker on its own queue that serves nothing but effects, with places of its own", () => {
  const { engine, handlers } = parts();
  assert.equal(engine.taskQueue, "q");
  assert.ok("evaluateScript" in engine.activities && !("executeEffect" in engine.activities), "the engine's Worker takes no effect");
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

test("the Activities that wait for a fan-out leave a place that turns over, and all of them beside waiting clients fit the server's places", () => {
  // Timer firings as long as their commands wait, and the question of the one chain being reached (`registrationVerdict`).
  assert.ok(waitingPlaces > populationCapacity.commandsWaiting + 1);
  assert.ok(waitingPlaces + populationCapacity.commandsWaiting <= serverPlaces);
});

test("a list no process can serve is refused before a Worker exists", () => {
  assert.throws(() => parts({ effects: [ship, bill, { ...ship }] }), /twice/u);
  assert.throws(() => parts({ effects: [{ ...ship, operation: "" }] }), /nonempty/u);
  assert.throws(() => parts({ taskQueue: handlerQueue("q", ship) }), /handler's own/u);
  assert.throws(() => parts({ taskQueue: waitingQueue("q") }), /waiting Activities/u);
  for (const callsPerHandler of [0, -1, 1.5, Number.NaN]) assert.throws(() => parts({ callsPerHandler }), /positive integer/u);
});

test("a Script limit that a Script's Activity could not keep is refused before a Worker exists", () => {
  for (const scriptTimeoutMs of [1, 55_000]) assert.ok(parts({ scriptTimeoutMs }));
  for (const scriptTimeoutMs of [0, -1, 1.5, 55_001, Number.NaN]) {
    assert.throws(() => parts({ scriptTimeoutMs }), { name: "TypeError", message: `scriptTimeoutMs must be a whole number from 1 to 55000, not ${String(scriptTimeoutMs)}` });
  }
});
