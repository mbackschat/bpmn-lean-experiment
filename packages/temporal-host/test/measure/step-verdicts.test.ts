/** PROBE, never merged: each limit of `INTAKE-13-COLLAPSE.md` on small invented lines, once where it holds and once where it does not. */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { StepEvent } from "./step-record.ts";
import { movedIn, returnOf, rivalsOf, shardWord, stepsOf, verdictOf, whyNothing, wordOf, type Course, type Steps, type Try } from "./step-verdicts.ts";

const quiet: Steps = { longestLine: 3, tooLate: 0, rebuilt: 0, cacheFull: 0, turns: 100, asked: 10 };
/** A course of 300 a minute at 110 %, so 273 is what it could. */
const course = (aMinute: number, more: Partial<Course> = {}): Course => ({ fullBefore: 89.2, fullAfter: 92.2, machinePercent: 45, partsWithARefusedStep: 0, steps: quiet, ...more,
  finished: { aMinute, sharePercent: Math.round(aMinute / 273 * 100), isEnough: aMinute >= 273 * 2 / 3 } });
/** As GitHub gives the lines: each behind its job and time, with others between them. */
const logOf = (job: string, ...courses: readonly Course[]): string => courses.flatMap((one, at) => [`${job}, something\t2027-01-02T14:31:56.1Z READING C another word: {"x":1}`,
  `${job}, something\t2027-01-02T14:35:07.8Z RESULT ${job}, left at 1.10, 300 a minute, 1 Workers, course ${String(at)}: ${JSON.stringify({ word: wordOf(one), ...one })}`]).join("\n");
const says = (job: string, ...courses: readonly Course[]): string => verdictOf(job, logOf(job, ...courses));

test("a course counts only with a full Worker and room in the machine, and collapses below two thirds of what it could", () => {
  assert.deepEqual([course(48), course(182), course(181)].map(wordOf), ["IT COLLAPSES", "IT STILL FINISHES", "IT COLLAPSES"]);
  assert.deepEqual([course(48, { fullBefore: 80 }), course(200, { machinePercent: 85.1 })].map(wordOf), ["SAYS NOTHING", "SAYS NOTHING"]);
  assert.deepEqual(whyNothing(course(48, { fullBefore: 80, machinePercent: 90 })), ["the Worker was not full before the stop", "the machine was 90 % busy"]);
});
test("a job without two courses that count decides nothing and says why", () => {
  assert.equal(says("C 1", course(48)), "NOT MEASURED, 1 of 2 courses");
  assert.equal(verdictOf("C 2", logOf("C 1", course(48), course(200))), "NOT MEASURED, 0 of 2 courses");
  assert.equal(says("C 1", course(48, { partsWithARefusedStep: 20 }), course(200, { fullBefore: 80 })), "SAYS NOTHING, course 2: the Worker was not full before the stop");
});
test("C 1: the refused ends are the reason, a part of it, or not", () => {
  const first = (parts: number): Course => course(48, { partsWithARefusedStep: parts });
  assert.equal(says("C 1", first(10), course(190)), "HOLDS");
  assert.equal(says("C 1", first(9), course(190)), "NOT DECIDED, 5 to 9 parts had a refused step");
  assert.equal(says("C 1", first(20), course(150)), "PART OF THE REASON ONLY");
  assert.match(says("C 1", first(20), course(118)), /^REFUTED, without new Runs/u);
  assert.match(says("C 1", first(4), course(190)), /^REFUTED, fewer than 5 parts/u);
  assert.match(says("C 1", course(200, { partsWithARefusedStep: 20 }), course(200)), /^NOT DECIDED, the course of trial T/u);
});
test("C 2: few places help, or not", () => {
  assert.equal(says("C 2", course(240), course(48)), "FEW PLACES HELP");
  assert.equal(says("C 2", course(100), course(48)), "FEW PLACES DO NOT HELP ENOUGH");
  assert.match(says("C 2", course(240), course(230)), /^NOT DECIDED/u);
});
test("C 3: the small share is the reason, or not", () => {
  assert.equal(says("C 3", course(200), course(200)), "THE SMALL SHARE MAKES THE COLLAPSE");
  assert.equal(says("C 3", course(48), course(200)), "THE SHARE IS NOT THE REASON");
  assert.match(says("C 3", course(48), course(60)), /^NOT DECIDED/u);
});
test("C 4: with two Workers few places help, do not help enough, or harm", () => {
  assert.equal(says("C 4", course(200), course(48)), "FEW PLACES HELP WITH TWO WORKERS");
  assert.equal(says("C 4", course(100), course(105)), "FEW PLACES DO NOT HELP ENOUGH WITH TWO WORKERS");
  assert.equal(says("C 4", course(100), course(120)), "FEW PLACES HARM WITH TWO WORKERS");
  assert.match(says("C 4", course(200), course(210)), /^NOT DECIDED/u);
});
test("each rival is named where its sign is there, and none where it is not", () => {
  assert.deepEqual(rivalsOf(quiet), []);
  assert.deepEqual(rivalsOf({ ...quiet, longestLine: 50 }), ["instances that wait for their rebuild fill the places"]);
  assert.deepEqual(rivalsOf({ ...quiet, tooLate: 20, rebuilt: 1 }), ["a step's time runs out although nothing is rebuilt"]);
  assert.deepEqual(rivalsOf({ ...quiet, tooLate: 20, rebuilt: 2 }), []);
  assert.deepEqual(rivalsOf({ ...quiet, cacheFull: 20 }), ["the cache is too small"]);
  assert.deepEqual(rivalsOf({ ...quiet, asked: 51 }), ["questions take the places"]);
});
test("the signs are summed over Workers, minutes and kinds, and the line at the gate is read from the instances' half alone", () => {
  const minute = (line: number, turns: number) => ({ line, kinds: { one: { turns, asked: 1, rebuilt: 2, dropped: { "cache full": 3, ended: 9 } }, other: { turns: 1, asked: 0, rebuilt: 0, dropped: {} } } });
  const withAHole = [minute(4, 10), , minute(7, 20)] as unknown as readonly ReturnType<typeof minute>[];
  assert.deepEqual(stepsOf({ "worker-1 q": withAHole, "worker-2 q intake": [minute(60, 5)] }, [[{ "too late": 2, done: 5 }, {}], [{ "too late": 1 }]]),
    { longestLine: 7, tooLate: 3, rebuilt: 6, cacheFull: 9, turns: 38, asked: 3 });
});

const at = (seconds: number, event: Omit<StepEvent, "eventTime">): StepEvent => ({ eventTime: { seconds, nanos: 0 }, ...event });
const done = (seconds: number, identity = "worker-1"): StepEvent => at(seconds, { workflowTaskCompletedEventAttributes: { identity } });
test("a step that another Worker did than the one before it has moved, and the first of a Run has not", () => {
  assert.deepEqual(movedIn([[done(90), done(101, "worker-2"), done(102, "worker-2"), done(103)], [done(104, "worker-2")]], 100_000), { done: 4, moved: 2 });
  assert.deepEqual(movedIn([[done(90), done(101)]], 100_000), { done: 1, moved: 0 });
});

const [asked, scheduled, started, late] = [at(100, { workflowExecutionSignaledEventAttributes: {} }), (attempt: number) => at(100, { workflowTaskScheduledEventAttributes: { attempt } }),
  (seconds: number) => at(seconds, { workflowTaskStartedEventAttributes: {} }), (seconds: number, timeoutType: number) => at(seconds, { workflowTaskTimedOutEventAttributes: { timeoutType } })];
test("a shard is back with the first step that is done behind the question; a step that nobody took is not one that took too long", () => {
  assert.deepEqual(returnOf([done(50), asked, scheduled(1), late(110, 2), scheduled(1), started(111), done(114)], 0), { isUp: true, tooLate: 0, attempt: 1, upMs: 14_000, stepMs: 3_000 });
  // The server writes the first attempt and the last one alone.
  assert.deepEqual(returnOf([asked, scheduled(1), started(101), late(111, 1), scheduled(4), started(140), done(149)], 0), { isUp: true, tooLate: 3, attempt: 4, upMs: 49_000, stepMs: 9_000 });
  assert.deepEqual(returnOf([done(50), asked, scheduled(1), started(101), late(111, 1)], 9), { isUp: false, tooLate: 8, attempt: 9, upMs: null, stepMs: null });
});
test("the weakness of today's shard holds if it never comes back, and is refuted if it is back within its first step each time", () => {
  const one = (isUp: boolean, tooLate: number, events = 3_850, share = 1 / 8): Try => ({ events, share, isUp, tooLate, attempt: tooLate + 1, upMs: null, stepMs: null });
  const others = [one(true, 0, 1_000), one(true, 0, 3_850, 1 / 3)];
  assert.match(shardWord([...others, one(false, 9), one(false, 9), one(false, 8)]), /^HOLDS/u);
  assert.match(shardWord([...others, one(true, 0), one(true, 0), one(true, 0)]), /^REFUTED/u);
  assert.equal(shardWord([...others, one(true, 0), one(true, 3), one(false, 9)]), "IN PART, 1 of 3 within the first step, 2 within 100 s");
  assert.equal(shardWord([...others, one(false, 9)]), "NOT MEASURED, 1 of 3 tries");
});
