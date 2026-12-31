/** When a page that keeps an answer tells that it is older than permitted, and how soon it asks for the next one. */
import assert from "node:assert/strict";
import { test } from "node:test";
import type { TestContext } from "node:test";

import { projectionFreshnessResponseHeaders } from "@bpmn-lean/platform-contracts";

import { readAgainWhileFresh, useOldSince, withAge } from "../src/answer-age.ts";
import type { AnswerAge } from "../src/answer-age.ts";
import { pageOf } from "./hook-page.ts";

const oldestEpochMs = Date.UTC(2026, 11, 31, 9);

/** The age of an answer that came at the instant `cameAtMs` and was `ageMs` old then, where 30 seconds are permitted. */
function answered(ageMs: number, cameAtMs: number): AnswerAge {
  const headers = new Headers(projectionFreshnessResponseHeaders({ observedAfterEpochMs: oldestEpochMs, nowEpochMs: oldestEpochMs + ageMs, maxAgeMs: 30_000 }));
  return withAge({}, headers, cameAtMs).age!;
}

/** A clock that nobody sets and one that says another year, as on a computer whose time is wrong. */
function clocks(t: TestContext) {
  let nowMs = 1_000;
  t.mock.timers.enable({ apis: ["setTimeout", "Date"], now: Date.UTC(2031, 0, 1) });
  t.mock.method(performance, "now", () => nowMs);
  return { now: () => nowMs, pass: (ms: number) => { nowMs += ms; t.mock.timers.tick(ms); } };
}

test("what a page keeps is told as old once the time it was permitted is over, counted from the server's own time", async (t) => {
  const clock = clocks(t);
  let age: AnswerAge | undefined = answered(10_000, clock.now());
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
  age = answered(0, clock.now());
  page.draw();
  assert.equal(page.result, null, "a newer answer is young again");
  page.leave();
  const later = pageOf(() => useOldSince(kept));
  assert.equal(later.result, oldestEpochMs, "one that was kept while nobody was at the page is old at once");
  later.leave();
});

test("an answer without an age, as in local mode, is never told as old and changes no pause", async (t) => {
  const clock = clocks(t);
  const answer = withAge({ tasks: [] }, new Headers(), clock.now());
  assert.deepEqual(answer, { tasks: [] });
  const page = pageOf(() => useOldSince(answer.age));
  clock.pass(600_000);
  await page.settle();
  assert.equal(page.result, null);
  assert.equal(readAgainWhileFresh(answer.age, 30_000), 30_000);
  page.leave();
});

test("a page asks again before what it shows is too old, but not more often than for an entry that it awaits", () => {
  assert.deepEqual([0, 5_000, 20_000, 24_000, 29_000, 40_000].map((ageMs) => readAgainWhileFresh(answered(ageMs, 0), 30_000)),
    [28_000, 23_000, 8_000, 5_000, 5_000, 5_000]);
  assert.equal(readAgainWhileFresh(answered(0, 0), 5_000), 5_000);
});
