/** What the pages say of a timer, for somebody who knows the process and not the engine. */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { PublicTimerStart, PublicTimerStartNotMade } from "@bpmn-lean/platform-contracts";

import {
  ageText, byHandText, changeQuestion, changedText, doneText, nextText, notMadeText, passedDateText, pausedText, requestedText, scheduleText, sourceText, startBesideTimerText, stateText, zonedDate,
} from "../src/timer-start-texts.ts";

const berlin = "Europe/Berlin";
const at = "2026-12-29T02:00:00.000Z";
const later = "2026-12-29T23:30:00.000Z";
const timer: PublicTimerStart = {
  processId: "Nightly", version: 4, startEventId: "S", schedule: { kind: "cycle", periodMs: 3_600_000, repetitions: null }, state: "active", revision: 1, pending: false,
  engineLacks: null, readAt: at, setBy: { by: "inherited", actorId: null, fromVersion: 3, at }, nextDueAt: at, startingDueAt: null, lastStart: null, lastStartByHand: null, notMade: [],
};
const skipped: PublicTimerStartNotMade = { reason: "skipped", refusal: null, count: 3, atLeast: false, firstDueAt: at, lastDueAt: later, done: null };

test("a date is told in UTC and in the zone of the reader, with its day where that is another", () => {
  assert.equal(zonedDate(at, berlin), "29 December 2026, 02:00 UTC (03:00 Europe/Berlin)");
  assert.equal(zonedDate(later, berlin), "29 December 2026, 23:30 UTC (30 December 2026, 00:30 Europe/Berlin)");
  assert.equal(zonedDate("2026-12-29T02:00:05.000Z", "UTC"), "29 December 2026, 02:00:05 UTC");
});

test("a state that the engine has not confirmed is never told as if it held already", () => {
  assert.equal(stateText({ state: "held", pending: false, engineLacks: null }), "Automatic starts are paused. Starts by hand are available.");
  assert.match(stateText({ state: "held", pending: true, engineLacks: null }), /not confirmed it yet, so an instance can still start by itself\.$/u);
  assert.match(stateText({ state: "active", pending: true, engineLacks: null }), /not confirmed it yet, so a start may not come\.$/u);
  for (const state of ["finished", "replaced", "stopped"] as const) assert.notEqual(stateText({ state, pending: false, engineLacks: null }), pausedText);
});

test("where the engine lost a version, nobody is told that a timer goes on or that a start by hand is available", () => {
  for (const state of ["active", "held"] as const) for (const pending of [false, true]) {
    assert.match(stateText({ state, pending, engineLacks: "version" }), /starts nothing by itself until the process is deployed again\.$/u);
  }
  assert.match(stateText({ state: "held", pending: false, engineLacks: "laterVersion" }), /^Held, .* Nothing starts by itself until the process is deployed again\.$/u);
  assert.match(stateText({ state: "active", pending: true, engineLacks: "laterVersion" }), /can still start an instance by itself\.$/u);
  assert.equal(nextText({ ...timer, engineLacks: "version" }), "None until the process is deployed again");
});

test("from ten minutes on the page says how old its state is", () => {
  const readMs = Date.parse(at);
  assert.equal(ageText(timer, readMs + 599_999), null);
  assert.equal(ageText(timer, readMs + 600_000, "UTC"), "As it was on 29 December 2026, 02:00 UTC. The engine has told nothing newer of this timer since, so it may be different now.");
  assert.equal(ageText({ readAt: null }, readMs), null);
});

test("the source of a state names the version or the person it came from", () => {
  assert.equal(sourceText(timer), "Inherited from version 3");
  assert.equal(sourceText({ setBy: { by: "operator", actorId: "olga", fromVersion: null, at } }), "Set by olga");
  assert.equal(sourceText({ setBy: { by: "operator", actorId: null, fromVersion: null, at } }), "Set by an operator");
  const texts = (["default", "deployment", "engine", "update", "recovered"] as const).map((by) => sourceText({ setBy: { by, actorId: null, fromVersion: null, at } }));
  assert.equal(new Set(texts).size, 5);
});

test("the next date of a held timer is told as the one after a release", () => {
  assert.equal(nextText(timer, berlin), "29 December 2026, 02:00 UTC (03:00 Europe/Berlin)");
  assert.equal(nextText({ ...timer, state: "held" }, "UTC"), "None while it is held. Released now, it would start next on 29 December 2026, 02:00 UTC");
  assert.equal(nextText({ ...timer, nextDueAt: null }), "Not known yet");
  assert.equal(nextText({ ...timer, state: "finished", nextDueAt: null }), "None");
});

test("a requested start is not told as an instance", () => {
  assert.equal(requestedText(at, "UTC"), "Start requested for 29 December 2026, 02:00 UTC. No instance is confirmed yet.");
  const byHand = { state: "requested", processInstanceId: "i", actorId: "olga", at } as const;
  assert.equal(byHandText(byHand, "UTC"), "Start by hand requested by olga on 29 December 2026, 02:00 UTC. No instance is confirmed yet.");
  assert.equal(byHandText({ ...byHand, state: "started" }, "UTC"), "Started by hand by olga on 29 December 2026, 02:00 UTC");
});

test("each reason of a date without an instance says what became of it, and who is done with how many", () => {
  assert.equal(notMadeText(skipped, "UTC"),
    "No instance started at 3 dates, from 29 December 2026, 02:00 UTC to 29 December 2026, 23:30 UTC, because another date was late or its start still under way. These dates are not made up.");
  assert.match(notMadeText({ ...skipped, reason: "refused", refusal: "some-code", count: 1, atLeast: true }, "UTC"), /^The engine refused to start the process at at least 1 date, on .* some-code\.$/u);
  assert.match(notMadeText({ ...skipped, reason: "answerLost" }), /not known, because the answer was lost\. Look for it under Process instances before you start one by hand\.$/u);
  assert.equal(doneText(skipped), null);
  const done = { count: 2, actorId: "olga", at };
  assert.equal(doneText({ ...skipped, done }, "UTC"), "2 dates marked as done by olga on 29 December 2026, 02:00 UTC, 1 since");
  assert.equal(doneText({ ...skipped, done: { ...done, count: 3 } }, "UTC"), "Marked as done by olga on 29 December 2026, 02:00 UTC");
});

test("a schedule is told in words", () => {
  assert.equal(scheduleText(timer.schedule), "Every 1 hour");
  assert.equal(scheduleText({ kind: "cycle", periodMs: 93_600_000, repetitions: 3 }), "Every 1 day and 2 hours, 3 times in all");
  assert.equal(scheduleText({ kind: "date", at }, "UTC"), "Once, on 29 December 2026, 02:00 UTC");
  assert.equal(scheduleText({ kind: "duration", ms: 0 }), "Once, at its beginning");
  assert.equal(scheduleText({ kind: "cron", expression: "0 0 6 * * ?" }), "By the rule 0 0 6 * * ?");
});

test("before a change somebody reads what it does and what it does not", () => {
  const hold = changeQuestion({ ...timer, startingDueAt: at }, "held", "UTC");
  assert.equal(hold.title, "Hold the timer of Nightly, version 4?");
  assert.deepEqual([hold.consequences.length, hold.consequences.at(-1)], [3, "The start for 29 December 2026, 02:00 UTC is already requested, so its instance can still begin."]);
  assert.equal(changeQuestion(timer, "held").consequences.length, 2);
  assert.match(changeQuestion(timer, "active").consequences.join(" "), /first date after the release\. Dates that passed while the timer was held are not made up\./u);
  assert.match(changedText({ ...timer, state: "held" }, [5]), /paused.* Version 5, which waits for the engine, is held as well\.$/u);
});

test("no text names the software that hosts the engine", () => {
  const texts = [
    pausedText, passedDateText, startBesideTimerText, changedText(timer, [5, 6]), notMadeText(skipped), scheduleText(null),
    ...(["default", "deployment", "engine", "update", "recovered"] as const).map((by) => sourceText({ setBy: { by, actorId: null, fromVersion: null, at } })),
    ...(["active", "held", "finished", "replaced", "stopped"] as const).map((state) => stateText({ state, pending: true })),
  ];
  for (const text of texts) assert.doesNotMatch(text, /Temporal|Workflow|population|Schedule\b/u);
});
