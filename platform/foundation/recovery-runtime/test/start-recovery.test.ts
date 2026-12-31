import assert from "node:assert/strict";
import { test } from "node:test";

import { GrowingPauses, recoverAtStart } from "../dist/index.js";

test("an item of a repeated round waits twice as long after each failure, five minutes at most, and anew after it was settled", () => {
  let nowMs = 0;
  const pauses = new GrowingPauses(10_000, () => nowMs);
  const waits: number[] = [];
  for (let failure = 0; failure < 7; failure += 1) {
    assert.equal(pauses.isDue("a"), true);
    pauses.failed("a");
    const failedAtMs = nowMs;
    while (!pauses.isDue("a")) nowMs += 10_000;
    waits.push((nowMs - failedAtMs) / 1_000);
  }
  assert.deepEqual(waits, [10, 20, 40, 80, 160, 300, 300]);
  pauses.failed("a");
  assert.equal(pauses.isDue("b"), true, "another item waits for none");
  pauses.settled("a");
  pauses.failed("a");
  nowMs += 10_000;
  assert.equal(pauses.isDue("a"), true);
});

test("a start asks for all items at once, so that none waits for another's answer", async () => {
  const asked: number[] = [];
  let everyoneAsked = (): void => undefined;
  const all = new Promise<void>((resolve) => { everyoneAsked = resolve; });
  const decided: number[] = [];
  await recoverAtStart([1, 2, 3], async (item) => {
    asked.push(item);
    if (asked.length === 3) everyoneAsked();
    await all;
    decided.push(item);
  }, { reportFailure: (error) => { throw error; }, answerWaitMs: 5_000 });
  assert.deepEqual(decided, [1, 2, 3]);
});

test("a start waits a bounded time, and what fails before or after it is reported one by one", async (context) => {
  context.mock.timers.enable({ apis: ["setTimeout"] });
  const reported: string[] = [];
  let fail = (_: Error): void => undefined;
  let over = false;
  const started = recoverAtStart(["now", "silent", "later"], (item) => {
    switch (item) {
      case "now": throw new Error("now");
      case "later": return new Promise((_resolve, reject) => { fail = reject; });
      default: return new Promise(() => undefined);
    }
  }, { reportFailure: (error) => { reported.push((error as Error).message); } }).then(() => { over = true; });
  context.mock.timers.tick(9_999);
  await new Promise((resolve) => setImmediate(resolve));
  assert.equal(over, false);
  context.mock.timers.tick(1);
  await started;
  assert.deepEqual(reported, ["now"]);
  fail(new Error("later"));
  await new Promise((resolve) => setImmediate(resolve));
  assert.deepEqual(reported, ["now", "later"]);
});
