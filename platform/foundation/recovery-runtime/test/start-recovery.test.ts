import assert from "node:assert/strict";
import { test } from "node:test";

import { recoverAtStart } from "../dist/index.js";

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
