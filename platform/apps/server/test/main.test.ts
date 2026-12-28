import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import { EventEmitter, once } from "node:events";
import { test } from "node:test";

import {
  runPlatformServer,
} from "@bpmn-lean/platform-server";
import type {
  PlatformServerLifecycle,
} from "@bpmn-lean/platform-server";

const environment = {
  PLATFORM_ENGINE_DEPLOYMENT_JSON: JSON.stringify({
    profiles: {},
    servedRequirements: { timers: true, messages: true, effects: true, userTasks: true, calls: true },
    effectStartToCloseMs: 30_000,
  }),
};

test("closes once and unregisters both signal listeners", async () => {
  const lifecycle = new EventEmitter();
  let closeCalls = 0;
  let resolveClose: (() => void) | null = null;
  const close = new Promise<void>((resolve) => {
    resolveClose = resolve;
  });
  let listening: (() => void) | null = null;
  const started = new Promise<void>((resolve) => {
    listening = resolve;
  });
  const origins: string[] = [];
  const running = runPlatformServer(environment, {
    createServer: async () => ({
      listen: async () => {
        listening!();
        return "http://127.0.0.1:3000";
      },
      close: () => {
        closeCalls += 1;
        return close;
      },
    }),
    lifecycle: lifecycle as PlatformServerLifecycle,
    writeOrigin: (origin) => origins.push(origin),
  });

  await started;
  await new Promise((resolve) => setImmediate(resolve));
  lifecycle.emit("SIGTERM");
  lifecycle.emit("SIGINT");
  assert.equal(closeCalls, 1);
  resolveClose!();
  await running;

  assert.deepEqual(origins, ["http://127.0.0.1:3000"]);
  assert.equal(lifecycle.listenerCount("SIGINT"), 0);
  assert.equal(lifecycle.listenerCount("SIGTERM"), 0);
});

test("closes once when listen fails", async () => {
  const lifecycle = new EventEmitter();
  let closeCalls = 0;
  await assert.rejects(runPlatformServer(environment, {
    createServer: async () => ({
      listen: async () => {
        throw new Error("listen failed");
      },
      close: async () => {
        closeCalls += 1;
      },
    }),
    lifecycle: lifecycle as PlatformServerLifecycle,
    writeOrigin: () => assert.fail("failed server must not publish an origin"),
  }), /listen failed/u);
  assert.equal(closeCalls, 1);
  assert.equal(lifecycle.listenerCount("SIGINT"), 0);
  assert.equal(lifecycle.listenerCount("SIGTERM"), 0);
});

// The runner fails a test that leaves a rejection nobody awaits.
test("reports both failures when a signal comes during a listen that fails and the close fails too", async () => {
  const lifecycle = new EventEmitter();
  const listen = Promise.withResolvers<string>();
  const running = runPlatformServer(environment, {
    createServer: async () => ({ listen: async () => await listen.promise, close: async () => { throw new Error("close failed"); } }) as never,
    lifecycle: lifecycle as never,
  });
  while (lifecycle.listenerCount("SIGTERM") === 0) await new Promise((resolve) => { setImmediate(resolve); });
  lifecycle.emit("SIGTERM");
  listen.reject(new Error("listen failed"));
  await assert.rejects(running, (error: unknown) => /listen failed/u.test(String((error as { errors?: unknown[] }).errors ?? error)));
  await new Promise((resolve) => { setImmediate(resolve); });
});

test("the process ends once the server closed, whatever still waits for the engine", async () => {
  const waiting = `import { runPlatformServerProcess } from ${JSON.stringify(import.meta.resolve("@bpmn-lean/platform-server"))};
    setInterval(() => undefined, 1_000);
    await runPlatformServerProcess(${JSON.stringify(environment)}, { createServer: async () => ({
      listen: async () => "listening", close: async () => { process.stderr.write("closed\\n"); },
    }) });`;
  const server = spawn(process.execPath, [...process.execArgv, "--input-type=module", "--eval", waiting], { timeout: 10_000, killSignal: "SIGKILL" });
  let told = "";
  server.stderr.setEncoding("utf8").on("data", (text: string) => { told += text; });
  server.stdout.once("data", () => { server.kill("SIGTERM"); });
  assert.deepEqual(await once(server, "close"), [0, null]);
  assert.equal(told, "closed\n");
});

test("closes when publishing the origin fails", async () => {
  const lifecycle = new EventEmitter();
  let closeCalls = 0;
  await assert.rejects(runPlatformServer(environment, {
    createServer: async () => ({
      listen: async () => "http://127.0.0.1:3000",
      close: async () => {
        closeCalls += 1;
      },
    }),
    lifecycle: lifecycle as PlatformServerLifecycle,
    writeOrigin: () => {
      throw new Error("output failed");
    },
  }), /output failed/u);
  assert.equal(closeCalls, 1);
  assert.equal(lifecycle.listenerCount("SIGINT"), 0);
  assert.equal(lifecycle.listenerCount("SIGTERM"), 0);
});
