/** The limits are tried on invented numbers before a hosted run depends on them. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { backLimitMs, finishedInOrder, growthVerdict, messageTimes, whyNotHeld } from "./intake-judgement.ts";
import { Book } from "./throughput-load.ts";
import { windowOf } from "./throughput-statistics.ts";

const same = { before: 50, after: 52 };
const climb = (workers: number, held: number, machinePercent = 50) => ({ workers, held, machinePercent });

test("one step lower for four Workers together is allowed, two are not", () => {
  const verdict = (few: number, many: number): string => growthVerdict(climb(1, few), climb(4, many), same, true).verdict;
  assert.deepEqual([verdict(0.8, 0.8), verdict(0.8, 0.7), verdict(0.8, 0.6), verdict(0.6, 0.5), verdict(0.9, 0.7)], ["NOT REFUTED", "NOT REFUTED", "REFUTED", "REFUTED", "REFUTED"]);
});

test("a job says nothing where the machine, U or the plain comparison speaks against it", () => {
  assert.equal(growthVerdict(climb(1, 0.8), climb(4, 0.8), { before: 50, after: 56 }, true).verdict, "SAYS NOTHING");
  assert.equal(growthVerdict(climb(1, 0.8), climb(4, 0.5), { before: 50, after: null }, true).verdict, "SAYS NOTHING");
  assert.equal(growthVerdict(climb(1, 0.8), climb(4, 0.5, 71), same, true).verdict, "SAYS NOTHING");
  assert.equal(growthVerdict(climb(1, 0.8), climb(4, 0.5), same, false).verdict, "SAYS NOTHING");
  assert.equal(growthVerdict(climb(1, 0.9), climb(4, 0.9), same, null).verdict, "NOT REFUTED");
});

/** One Message a second for 200 s, each with what `tookMs` says. */
function invented(tookMs: (second: number) => number): Book {
  const book = new Book();
  for (let second = 0; second < 200; second += 1) {
    const [at, took] = [second * 1_000, tookMs(second)];
    const isDone = at + took < 200_000;
    book.journeys.push({ plannedMs: at, startedMs: at, finishedMs: isDone ? at + took : null, lostMs: null });
    if (isDone) book.answers.push({ step: "message by key", fromMs: at, tookMs: took }); else book.open.set({}, { step: "message by key", fromMs: at });
  }
  return book;
}
const why = (book: Book): readonly string[] => whyNotHeld(windowOf(book, 0, 200_000), messageTimes(book, 0, 200_000), 200);

test("a step is held by its 95th percentile, and a Message that never ends counts as late", () => {
  assert.deepEqual(why(invented(() => 1_000)), []);
  assert.deepEqual(why(invented((second) => second % 25 === 0 ? 9_000 : 1_000)), [], "4 % over the limit");
  assert.notDeepEqual(why(invented((second) => second % 10 === 0 ? 9_000 : 1_000)), []);
  assert.ok(why(invented((second) => second % 10 === 0 && second < 190 ? Infinity : 1_000)).some((each) => each.includes("Messages took over")));
  const slow = invented(() => 1_000);
  slow.trouble("message by key: one call took over 30 s, for which the platform answers 503");
  slow.troubles[0]!.atMs = 100_000;
  assert.deepEqual(why(slow), ["1 calls over 30 s"]);
});

test("what order alone costs, and the time to come back, are those of the limits", () => {
  const ofHighest = (step: number): number => Math.round(finishedInOrder(2 * step) / step * 10) / 10;
  assert.deepEqual([0.7, 0.8, 0.9].map(ofHighest), [1, 0.8, 0.6]);
  assert.equal(finishedInOrder(0.8), 0.8);
  assert.deepEqual([0.7, 0.9].map((step) => Math.round(backLimitMs(step, 180_000) / 6_000) / 10), [3.7, 8.7]);
  assert.equal(backLimitMs(0.5, 180_000), 0);
});
