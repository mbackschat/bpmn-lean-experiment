import assert from "node:assert/strict";
import test from "node:test";

import {
  RecoveryWorkerInfrastructureError,
  RecoveryWorkerRuntime,
  reportRecordedEngine,
  reportRecoveryWorkerFailure,
} from "../dist/runtime.js";
import { readRecoveryWorkerConfig } from "../dist/config.js";
import { recoveryWorkerFamilies } from "../dist/family-loops.js";

test("an observed loop error aborts every sibling and fails the run", async () => {
  const settled: string[] = [];
  const loops = recoveryWorkerFamilies.map((family, index) => ({
    family,
    runUntilAborted: async (signal: AbortSignal, observe: (run: never, settlementFailure: null) => Promise<void>) => {
      if (index === 0) {
        await observe({
          claimed: 1,
          completed: 0,
          retried: 0,
          permanentlyFailed: 0,
          leaseLost: 0,
          errors: 1,
        } as never, null);
      } else {
        await aborted(signal);
        settled.push(family);
      }
    },
  }));
  const runtime = new RecoveryWorkerRuntime(
    loops,
    owner("engine"),
    owner("postgresql"),
    async () => undefined,
  );
  await assert.rejects(runtime.run(), RecoveryWorkerInfrastructureError);
  assert.equal(settled.length, recoveryWorkerFamilies.length - 1);
});

test("a worker that ends names the family and the class and place of its cause, and never the message", async () => {
  const text = "password=secret";
  const ending = async (endFirst: (observe: (run: never, settlementFailure: { error: unknown }) => Promise<void>) => Promise<void>) => {
    const runtime = new RecoveryWorkerRuntime(
      recoveryWorkerFamilies.map((family, index) => ({
        family,
        runUntilAborted: async (signal: AbortSignal, observe: (run: never, settlementFailure: { error: unknown }) => Promise<void>) =>
          index === 0 ? await endFirst(observe) : await aborted(signal),
      })),
      owner("engine"),
      owner("postgresql"),
      async () => undefined,
    );
    const lines: string[] = [];
    await runtime.run().then(() => assert.fail("the worker ended without a failure"), (error: unknown) => {
      reportRecoveryWorkerFailure(error, (line) => lines.push(line));
    });
    assert.equal(lines.length, 1);
    assert.equal(lines[0]!.includes(text), false);
    return JSON.parse(lines[0]!);
  };

  const settlement = await ending(async (observe) =>
    await observe({ claimed: 1, completed: 0, retried: 0, permanentlyFailed: 0, leaseLost: 0, errors: 1 } as never, { error: new RangeError(text) }));
  assert.deepEqual([settlement.event, settlement.family, settlement.error.name], ["recoveryWorkerFailure", recoveryWorkerFamilies[0], "RecoveryWorkerInfrastructureError"]);
  assert.equal(settlement.error.cause.name, "RangeError");
  assert.match(settlement.error.cause.stack[0], /runtime\.test\.ts:\d+:\d+$/u);

  const discovery = await ending(async () => { throw new TypeError(text); });
  assert.deepEqual([discovery.event, discovery.error.name], ["recoveryWorkerFailure", "TypeError"]);
});

test("a wrong setting of the connection to the engine is told in its own sentence, without a value", () => {
  const lines: string[] = [];
  try {
    readRecoveryWorkerConfig({ PLATFORM_POSTGRESQL_RUNTIME_URL: "postgresql://localhost/platform", PLATFORM_RECOVERY_WORKER_ID: "w", PLATFORM_PROJECTION_REFRESH_AFTER_MS: "1",
      PLATFORM_TEMPORAL_ADDRESS: "SECRET-7f3a:7233" });
    assert.fail("it was taken");
  } catch (error) {
    reportRecoveryWorkerFailure(error, (line) => lines.push(line));
  }
  assert.deepEqual(lines, ["PLATFORM_TEMPORAL_TLS must be on or off, since PLATFORM_TEMPORAL_ADDRESS names a server\n"]);
});

test("the engine that the store comes to belong to is told in one line with where it was found", () => {
  const lines: string[] = [];
  reportRecordedEngine({ firstRunId: "run-1", seenRunStartedAtEpochMs: 500 }, { temporalNamespace: "default", temporalTaskQueue: "bpmn" }, (line) => { lines.push(line); });
  assert.deepEqual(lines, ['{"event":"engineRecorded","temporalNamespace":"default","temporalTaskQueue":"bpmn","firstRunId":"run-1","runStartedAt":"1970-01-01T00:00:00.500Z"}\n']);
});

test("permanent domain failures are reported without aborting siblings", async () => {
  const controller = new AbortController();
  const reports: unknown[] = [];
  const loops = recoveryWorkerFamilies.map((family) => ({
    family,
    runUntilAborted: async (signal: AbortSignal, observe: (run: never, settlementFailure: null) => Promise<void>) => {
      await observe({
        claimed: 1,
        completed: 0,
        retried: 0,
        permanentlyFailed: 1,
        leaseLost: 0,
        errors: 0,
      } as never, null);
      controller.abort();
      await aborted(signal);
    },
  }));
  const runtime = new RecoveryWorkerRuntime(
    loops,
    owner("engine"),
    owner("postgresql"),
    async (report) => { reports.push(report); },
  );
  const run = runtime.run();
  await runtime.close();
  await run;
  assert.equal(reports.length, recoveryWorkerFamilies.length);
});

test("shutdown settles loops before attempting both owners and is idempotent", async () => {
  const events: string[] = [];
  const loops = recoveryWorkerFamilies.map((family) => ({
    family,
    runUntilAborted: async (signal: AbortSignal) => {
      events.push(`start:${family}`);
      await aborted(signal);
      events.push(`settle:${family}`);
    },
  }));
  const runtime = new RecoveryWorkerRuntime(
    loops,
    { close: async () => { events.push("close:engine"); throw new Error("engine close"); } },
    { close: async () => { events.push("close:postgresql"); } },
  );
  const run = runtime.run();
  await assert.rejects(runtime.close(), /engine close/u);
  await run;
  await assert.rejects(runtime.close(), /engine close/u);
  const firstOwnerClose = events.findIndex((event) => event.startsWith("close:"));
  const lastLoopSettle = events.findLastIndex((event) => event.startsWith("settle:"));
  assert.ok(firstOwnerClose > lastLoopSettle);
  assert.equal(events.filter((event) => event === "close:engine").length, 1);
  assert.equal(events.filter((event) => event === "close:postgresql").length, 1);
});

function aborted(signal: AbortSignal): Promise<void> {
  if (signal.aborted) return Promise.resolve();
  return new Promise((resolve) => signal.addEventListener("abort", () => resolve(), { once: true }));
}

function owner(label: string) {
  return { close: async () => { void label; } };
}
