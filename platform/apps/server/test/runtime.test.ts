import assert from "node:assert/strict";
import { createServer } from "node:http";
import { test } from "node:test";

import { closeResources, NodePlatformServerRuntime } from "../src/runtime.ts";

test("closes every composed owner once and does not connect merely to close", async () => {
  const closed: string[] = [];
  const runtime = new NodePlatformServerRuntime(
    createServer(),
    [
      { close: async () => { closed.push("temporal"); } },
      { close: () => { closed.push("definitions"); } },
    ],
    {
      host: "127.0.0.1",
      port: 3000,
      publicOrigin: "http://127.0.0.1:3000",
    },
  );

  await Promise.all([runtime.close(), runtime.close()]);
  await runtime.close();

  assert.deepEqual(closed, ["definitions", "temporal"]);
});

test("accepts nobody before what has to come first is done, and closes after it", async () => {
  const [events, prepared]: [string[], PromiseWithResolvers<void>] = [[], Promise.withResolvers<void>()];
  const server = createServer();
  server.once("listening", () => { events.push("listening"); });
  const runtime = new NodePlatformServerRuntime(server, [{ close: () => { events.push("closed"); } }], { host: "127.0.0.1", port: 0, publicOrigin: "http://127.0.0.1" }, async () => {
    events.push("prepares");
    await prepared.promise;
    events.push("prepared");
  });
  const listening = runtime.listen();
  await new Promise(setImmediate);
  const closing = runtime.close();
  assert.deepEqual(events, ["prepares"]);
  prepared.resolve();
  await Promise.all([listening, closing]);
  assert.deepEqual(events, ["prepares", "prepared", "listening", "closed"]);
});

test("attempts every composed close after one owner fails", async () => {
  const closed: string[] = [];
  const runtime = new NodePlatformServerRuntime(
    createServer(),
    [
      { close: () => { closed.push("temporal"); } },
      {
        close: () => {
          closed.push("definitions");
          throw new Error("definitions close failed");
        },
      },
    ],
    {
      host: "127.0.0.1",
      port: 3000,
      publicOrigin: "http://127.0.0.1:3000",
    },
  );

  await assert.rejects(runtime.close(), /definitions close failed/u);
  assert.deepEqual(closed, ["definitions", "temporal"]);
});

test("a close while the server is still binding closes the listener before the composed owners", async () => {
  const server = createServer();
  const listeningAtClose: boolean[] = [];
  const runtime = new NodePlatformServerRuntime(
    server,
    [{ close: () => { listeningAtClose.push(server.listening); } }],
    { host: "127.0.0.1", port: 0, publicOrigin: "http://127.0.0.1" },
  );
  try {
    const listening = runtime.listen();
    assert.equal(server.listening, false);
    await runtime.close();
    await listening;
    assert.deepEqual([server.listening, listeningAtClose], [false, [false]]);
  } finally {
    server.close();
  }
});

test("a close while binding fails still closes the composed owners", async () => {
  const occupied = createServer();
  await new Promise<void>((resolve) => { occupied.listen(0, "127.0.0.1", resolve); });
  const address = occupied.address();
  assert.ok(address !== null && typeof address === "object");
  const closed: string[] = [];
  const runtime = new NodePlatformServerRuntime(
    createServer(),
    [{ close: () => { closed.push("owner"); } }],
    { host: "127.0.0.1", port: address.port, publicOrigin: "http://127.0.0.1" },
  );
  try {
    const listening = assert.rejects(runtime.listen(), { code: "EADDRINUSE" });
    await runtime.close();
    await listening;
    assert.deepEqual(closed, ["owner"]);
  } finally {
    occupied.close();
  }
});

test("a close that fails with undefined is still a failure", async () => {
  const closed: string[] = [];
  let outcome = "closed";
  await closeResources([
    { close: () => { closed.push("first"); throw new Error("later failure"); } },
    { close: () => { closed.push("last"); return Promise.reject(undefined); } },
  ]).catch((error: unknown) => { outcome = `failed with ${String(error)}`; });
  assert.equal(outcome, "failed with undefined");
  assert.deepEqual(closed, ["last", "first"]);
});
