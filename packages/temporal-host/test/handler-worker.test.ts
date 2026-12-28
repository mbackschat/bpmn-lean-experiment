/** What a process of handlers is refused before it connects (`handler-worker.ts`), and that the engine's Workers and it serve a handler alike. */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { EffectHandler } from "../src/handler-contract.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { createHandlerWorker, handlerParts } = await load("handler-worker") as typeof import("../src/handler-worker.ts");
const { workerParts } = await load("worker") as typeof import("../src/worker.ts");
const { EffectResultKind } = await load("port") as typeof import("../src/port.ts");

const handler: EffectHandler = async () => ({ kind: EffectResultKind.Success, outputs: [] });
const ship = { protocol: "p", operation: "ship", handler };

test("handlers that no process can serve together, or none at all, are refused before anything connects", async () => {
  // Nothing listens at the address, which would be the error had it connected.
  const started = (change: Partial<Parameters<typeof createHandlerWorker>[0]>) =>
    createHandlerWorker({ address: "127.0.0.1:1", tls: null, namespace: "n", engineTaskQueue: "q", handlers: [ship], ...change });
  await assert.rejects(started({ handlers: [] }), /serves nothing/u);
  await assert.rejects(started({ handlers: [ship, { ...ship }] }), /twice/u);
  await assert.rejects(started({ engineTaskQueue: "" }), /nonempty/u);
  await assert.rejects(started({ callsPerHandler: 0 }), /positive integer/u);
  await assert.rejects(started({ tls: { caFile: "/nowhere" } }), /^TemporalSettingsError: tls\.caFile names a file that cannot be read/u);
});

test("a handler has the same Task Queue and places in a process of its own as beside the engine's Worker", () => {
  const plain = (parts: ReturnType<typeof handlerParts>) => parts.map(({ activities, ...rest }) => ({ ...rest, serves: Object.keys(activities) }));
  assert.deepEqual(plain(handlerParts("q", [ship])), plain(workerParts({ taskQueue: "q", effects: [ship], scriptTimeoutMs: 1_000 }).handlers));
});
