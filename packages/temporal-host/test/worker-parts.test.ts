/** What the Workers of one process serve, by Task Queue (`worker.ts`), and the lists of handlers no process can serve. */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { EffectHandler } from "../src/activities.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { workerParts } = await load("worker") as typeof import("../src/worker.ts");
const { handlerQueue } = await load("handler-queue") as typeof import("../src/handler-queue.ts");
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

test("a list no process can serve is refused before a Worker exists", () => {
  assert.throws(() => parts({ effects: [ship, bill, { ...ship }] }), /twice/u);
  assert.throws(() => parts({ effects: [{ ...ship, operation: "" }] }), /nonempty/u);
  assert.throws(() => parts({ taskQueue: handlerQueue("q", ship) }), /handler's own/u);
  for (const callsPerHandler of [0, -1, 1.5, Number.NaN]) assert.throws(() => parts({ callsPerHandler }), /positive integer/u);
});
