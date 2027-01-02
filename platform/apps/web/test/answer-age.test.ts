/** When a page that keeps an answer tells that it is older than permitted, and how soon it asks for the next one. */
import assert from "node:assert/strict";
import { test } from "node:test";
import type { TestContext } from "node:test";

import { projectionFreshnessResponseHeaders } from "@bpmn-lean/platform-contracts";

import { readAgainWhileFresh, thisInstant, useHasPassed, useIsFirstTime, useNowAmong, useOldAge, useOldSince, withAge } from "../src/answer-age.ts";
import type { AnswerAge } from "../src/answer-age.ts";
import { pageOf } from "./hook-page.ts";

const oldestEpochMs = Date.UTC(2026, 11, 31, 9);

/** The age of an answer that came just now, or at `cameAt`, and was `ageMs` old then, where 30 seconds are permitted. */
function answered(ageMs: number, cameAt = thisInstant()): AnswerAge {
  const headers = new Headers(projectionFreshnessResponseHeaders({ observedAfterEpochMs: oldestEpochMs, nowEpochMs: oldestEpochMs + ageMs, maxAgeMs: 30_000 }));
  return withAge({}, headers, cameAt).age!;
}

/** A clock that nobody sets and one that says another year, as on a computer whose time is wrong. */
function clocks(t: TestContext) {
  let [steadyMs, dateMs] = [1_000, Date.UTC(2031, 0, 1)];
  t.mock.timers.enable({ apis: ["setTimeout"] });
  t.mock.method(performance, "now", () => steadyMs);
  t.mock.method(Date, "now", () => dateMs);
  return {
    /** Lets `ms` go by, of which both clocks show `lateMs` less, as those do that a browser makes coarse. */
    pass: (ms: number, lateMs = 0) => { steadyMs += ms - lateMs; dateMs += ms - lateMs; t.mock.timers.tick(ms); },
    /** Somebody sets the clock with the date, or the computer sleeps for so long, in which nothing else goes on. */
    set: (ms: number) => { dateMs += ms; },
  };
}

test("what a page keeps is told as old once the time it was permitted is over, counted from the server's own time", async (t) => {
  const clock = clocks(t);
  let age: AnswerAge | undefined = answered(10_000);
  const page = pageOf(() => useOldSince(age));
  await page.settle();
  assert.equal(page.result, null);
  clock.pass(19_999);
  await page.settle();
  assert.equal(page.result, null);
  clock.pass(1);
  await page.settle();
  assert.equal(page.result, oldestEpochMs);
  const kept = age;
  age = answered(0);
  page.draw();
  assert.equal(page.result, null, "a newer answer is young again");
  page.leave();
  const later = pageOf(() => useOldSince(kept));
  assert.equal(later.result, oldestEpochMs, "one that was kept while nobody was at the page is old at once");
  later.leave();
});

test("a timer that fires before the clock shows its time is set again", async (t) => {
  const clock = clocks(t);
  const age = answered(10_000);
  const page = pageOf(() => useOldSince(age));
  clock.pass(20_000, 0.4);
  await page.settle();
  assert.equal(page.result, null);
  clock.pass(1);
  await page.settle();
  assert.equal(page.result, oldestEpochMs);
  page.leave();
});

test("the time a computer slept counts, although its timers and its steady clock stood still", async (t) => {
  const clock = clocks(t);
  const age = answered(0);
  const page = pageOf(() => useOldSince(age));
  clock.pass(5_000);
  clock.set(3_600_000);
  clock.pass(1_000);
  await page.settle();
  assert.equal(page.result, oldestEpochMs, "a second after the lid was opened");
  clock.set(-7_200_000);
  page.draw();
  assert.equal(page.result, oldestEpochMs, "what was told as old does not become young again");
  page.leave();
});

test("a clock that is set back makes no answer younger", async (t) => {
  const clock = clocks(t);
  const age = answered(0);
  const page = pageOf(() => useOldSince(age));
  clock.set(-3_600_000);
  clock.pass(30_000);
  await page.settle();
  assert.equal(page.result, oldestEpochMs);
  page.leave();
});

test("the age of an old answer goes on counting while the same answer is shown, also through a sleep, and is gone with the first fresh one", async (t) => {
  const clock = clocks(t);
  let age: AnswerAge | undefined = answered(10_000);
  let drawn = 0;
  const page = pageOf(() => { drawn += 1; return useOldAge(age); });
  // Asked by a call each time: after a comparison with `null` the type of `page.result` itself would stay `null`.
  const old = () => page.result;
  assert.equal(page.result, null);
  const after = async (ms: number) => {
    for (let passed = 0; passed < ms; passed += 1_000) clock.pass(1_000);
    await page.settle();
    return page.result?.words;
  };
  assert.deepEqual([await after(20_000), old()?.cameOld, old()?.sinceEpochMs], ["less than a minute", false, oldestEpochMs]);
  assert.equal(await after(30_000), "1 minute");
  const before = drawn;
  assert.equal(await after(59_000), "1 minute");
  assert.ok(drawn <= before + 1, "nothing is drawn while the words stay");
  assert.equal(await after(1_000), "2 minutes");
  clock.set(3_600_000);
  assert.equal(await after(1_000), "1 hour");
  age = answered(360_000);
  page.draw();
  assert.deepEqual([old()?.words, old()?.cameOld], ["6 minutes", true]);
  age = answered(49 * 3_600_000);
  page.draw();
  assert.equal(old()?.words, "2 days");
  age = answered(0);
  page.draw();
  assert.equal(page.result, null);
  page.leave();
});

test("a sentence that comes and goes on a page is announced when it comes first, for as long as it stands then, and never again", async () => {
  let isShown = false;
  const page = pageOf(() => useIsFirstTime(isShown));
  const then = async (next: boolean) => { isShown = next; page.draw(); await page.settle(); return page.result; };
  assert.deepEqual([await then(true), await then(true)], [true, true]);
  await then(false);
  assert.deepEqual([await then(true), await then(false), await then(true)], [false, false, false]);
  page.leave();
});

test("an answer without an age, as in local mode, is never told as old and changes no pause", async (t) => {
  const clock = clocks(t);
  const answer = withAge({ tasks: [] }, new Headers(), thisInstant());
  assert.deepEqual(answer, { tasks: [] });
  const page = pageOf(() => useOldSince(answer.age));
  clock.pass(600_000);
  await page.settle();
  assert.equal(page.result, null);
  assert.equal(readAgainWhileFresh(answer.age, 30_000), 30_000);
  page.leave();
});

test("a date that passes while nothing else changes on the page is told a second later at most, and a later one is still to come", async (t) => {
  const clock = clocks(t);
  let date: number | undefined = Date.now() + 90_000;
  const page = pageOf(() => useHasPassed(date));
  clock.pass(89_999);
  await page.settle();
  assert.equal(page.result, false);
  clock.pass(1);
  await page.settle();
  assert.equal(page.result, true);
  date = Date.now() + 3_600_000;
  page.draw();
  assert.equal(page.result, false, "the date was changed");
  clock.set(3_600_000);
  clock.pass(1_000);
  await page.settle();
  assert.equal(page.result, true, "the computer slept past it");
  date = undefined;
  page.draw();
  assert.equal(page.result, false);
  page.leave();
});

test("a page with several dates is drawn again as each of them passes, and not for one that passed before", async (t) => {
  const clock = clocks(t);
  const from = Date.now();
  const dates = [from + 60_000, from - 5_000, from + 30_000];
  let drawn = 0;
  const page = pageOf(() => { drawn += 1; return useNowAmong(dates); });
  const passed = () => dates.filter((date) => date <= page.result).length;
  assert.deepEqual([passed(), drawn], [1, 1]);
  for (const [ms, count] of [[29_999, 1], [1, 2], [29_999, 2], [1, 3], [90_000, 3]] as const) {
    clock.pass(ms);
    await page.settle();
    assert.equal(passed(), count, `after ${String(ms)} more`);
  }
  assert.ok(drawn <= 5, "nothing is drawn between two dates");
  page.leave();
});

test("a page asks again before what it shows is too old, but not more often than for an entry that it awaits", () => {
  assert.deepEqual([0, 5_000, 20_000, 24_000, 29_000, 40_000].map((ageMs) => readAgainWhileFresh(answered(ageMs), 30_000)),
    [28_000, 23_000, 8_000, 5_000, 5_000, 5_000]);
  assert.equal(readAgainWhileFresh(answered(0), 5_000), 5_000);
});
