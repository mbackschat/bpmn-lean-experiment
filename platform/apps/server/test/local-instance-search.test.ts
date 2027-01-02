/** The rounds local mode makes by itself: when the next step comes, what is told of a failure, and how they end. */
import assert from "node:assert/strict";
import { mock, test } from "node:test";

import { InstanceSearchService, SqliteInstanceSearchRepository } from "@bpmn-lean/platform-operate";
import type { InstanceSearchStep } from "@bpmn-lean/platform-operate";

import { startInstanceSearch } from "../src/local-instance-search.ts";

const done: InstanceSearchStep = { again: false, failure: null };

/** A search whose steps answer `answers` in turn and `done` after them, by a clock that only `pass` moves. */
async function withSearch(answers: readonly (InstanceSearchStep | Promise<InstanceSearchStep> | Error)[], use: (search: Readonly<{
  steps: () => number;
  failures: unknown[];
  close: () => void | Promise<void>;
  pass: (ms: number) => Promise<void>;
}>) => Promise<void>): Promise<void> {
  mock.timers.enable({ apis: ["setTimeout"] });
  let steps = 0;
  const failures: unknown[] = [];
  const search = startInstanceSearch({ step: async () => {
    const answer = answers[steps++] ?? done;
    if (answer instanceof Error) throw answer;
    return await answer;
  } }, (error) => { failures.push(error); });
  const settle = async (): Promise<void> => { for (let turn = 0; turn < 20; turn += 1) await Promise.resolve(); };
  try {
    await settle();
    await use({ steps: () => steps, failures, close: () => search.close(), pass: async (ms) => { mock.timers.tick(ms); await settle(); } });
  } finally {
    await search.close();
    mock.timers.reset();
  }
}

test("steps follow one another while one is due, and then every half minute", async () => {
  await withSearch([{ ...done, again: true }, { ...done, again: true }], async ({ steps, pass }) => {
    assert.equal(steps(), 3);
    await pass(29_999);
    assert.equal(steps(), 3);
    await pass(1);
    assert.equal(steps(), 4);
    await pass(30_000);
    assert.equal(steps(), 5);
  });
});

test("a step without an answer is told and made again after a minute, so that a Temporal that starts later is met", async () => {
  const [silent, broken] = [new Error("unavailable"), new Error("the store is busy")];
  await withSearch([{ again: false, failure: { error: silent } }, broken], async ({ steps, failures, pass }) => {
    assert.deepEqual([steps(), failures], [1, [silent]]);
    await pass(60_000);
    assert.deepEqual([steps(), failures], [2, [silent, broken]]);
    await pass(60_000);
    assert.deepEqual([steps(), failures.length], [3, 2]);
    await pass(29_999);
    assert.equal(steps(), 3);
  });
});

test("a step that failed is told, and the steps still due are made before the pause", async () => {
  const error = new Error("one version cannot be recorded");
  await withSearch([{ again: true, failure: { error } }, { ...done, again: true }], async ({ steps, failures, pass }) => {
    assert.deepEqual([steps(), failures], [3, [error]]);
    await pass(59_999);
    assert.equal(steps(), 3);
    await pass(1);
    assert.equal(steps(), 4);
  });
});

test("for two hours neither kind of round keeps the other from its work by failing each time", async () => {
  const [minute, hour] = [60_000, 3_600_000];
  const definition = { ref: { definitionKey: "Order_Process", version: 4, sha256: "5f".repeat(32) }, profile: "cibseven-2.2.0", sourceOverlay: null };
  for (const failing of ["short", "long"] as const) {
    mock.timers.enable({ apis: ["setTimeout", "Date"], now: 100 * 24 * hour });
    const began = Date.now();
    const [recorded, longRounds, failures] = [new Set<string>(), [] as number[], [] as unknown[]];
    const lost = { processInstanceId: "lost", startedAtEpochMs: began + 5 * minute, definition, deploymentId: null };
    const started = () => Array.from({ length: Math.floor((Date.now() - began) / minute) }, (_, index) =>
      ({ processInstanceId: `by itself ${String(index)}`, startedAtEpochMs: began + (index + 1) * minute, definition: null, deploymentId: 7 }));
    const engine = { firstRunId: "run-1" };
    const repository = new SqliteInstanceSearchRepository(":memory:", () => Date.now());
    const search = startInstanceSearch(new InstanceSearchService({
      reportDamaged: (failure) => assert.fail(failure),
      repository,
      population: { known: async () => engine, look: async () => ({ look: "same", bound: true, known: engine, failure: null }) } as never,
      engine: {
        instancesSince: async (since, _page, _sendBefore, running = false) => {
          if (!running) {
            longRounds.push(Date.now());
            if (failing === "long" && longRounds.length > 1) throw new Error("the list refuses this page");
          }
          return { instances: [...Date.now() >= lost.startedAtEpochMs ? [lost] : [], ...started()].filter(({ startedAtEpochMs }) => since === null || startedAtEpochMs >= since), foreign: 0, next: null };
        },
        instanceStart: async () => ({ status: "committed", directIntent: null, ended: false }),
        deployedVersion: async () => null,
      },
      recordedInstances: async (ids) => ({ recorded: new Set(ids.filter((id) => recorded.has(id))), open: new Set() }),
      version: async (processId, version) => ({ registration: "registered", definition: { processId, version, source: { sha256: "5f".repeat(32) }, semanticProfile: "cibseven-2.2.0", sourceOverlay: null } as never }),
      deployments: { known: async () => ({ processId: "Order_Process", version: 4 }), of: async (_engine, numbers) => ({ versions: new Map(numbers.map((number) => [number, { processId: "Order_Process", version: 4 }])), failure: null }), unregistered: async () => null },
      takeUp: async ({ instance, startedByEngine }) => {
        if (failing === "short" && startedByEngine) throw new Error("cannot be recorded");
        recorded.add(instance.processInstanceId);
        return true;
      },
    }), (error) => { failures.push(error); });
    try {
      for (let halfMinutes = 0; halfMinutes < 240; halfMinutes += 1) {
        for (let turn = 0; turn < 5; turn += 1) await new Promise((resolve) => { setImmediate(resolve); });
        mock.timers.tick(30_000);
      }
      for (let turn = 0; turn < 5; turn += 1) await new Promise((resolve) => { setImmediate(resolve); });
    } finally {
      await search.close();
      repository.close();
      mock.timers.reset();
    }
    assert.ok(failures.length > 10, failing);
    if (failing === "short") assert.deepEqual([longRounds.length >= 11, recorded.has("lost")], [true, true]);
    else assert.ok(recorded.size >= 118, String(recorded.size));
  }
});

test("closing ends the wait at once, waits for a running step, and lets none follow", async () => {
  await withSearch([], async ({ steps, close, pass }) => {
    await close();
    await pass(6_000_000);
    assert.equal(steps(), 1);
  });
  const running = Promise.withResolvers<InstanceSearchStep>();
  await withSearch([running.promise], async ({ steps, close, pass }) => {
    let closed = false;
    const closing = Promise.resolve(close()).then(() => { closed = true; });
    await pass(0);
    assert.equal(closed, false);
    running.resolve({ ...done, again: true });
    await closing;
    assert.equal(steps(), 1);
  });
});
