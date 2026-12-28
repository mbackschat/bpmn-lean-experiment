/** The rounds local mode makes by itself: when the next step comes, what is told of a failure, and how they end. */
import assert from "node:assert/strict";
import { mock, test } from "node:test";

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

test("steps follow one another while one is due, and then every ten minutes", async () => {
  await withSearch([{ ...done, again: true }, { ...done, again: true }], async ({ steps, pass }) => {
    assert.equal(steps(), 3);
    await pass(599_999);
    assert.equal(steps(), 3);
    await pass(1);
    assert.equal(steps(), 4);
    await pass(600_000);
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
    await pass(60_000);
    assert.equal(steps(), 3);
  });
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
