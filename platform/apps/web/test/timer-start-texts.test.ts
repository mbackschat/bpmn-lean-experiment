/** What the pages say of a timer, for somebody who knows the process and not the engine. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { CompletionRefusalReason } from "@bpmn-lean/platform-contracts";
import type { PublicTimerStart, PublicTimerStartNotMade } from "@bpmn-lean/platform-contracts";

import {
  ageText, byHandText, changeQuestion, changedText, choiceText, doneActionName, doneText, nextText, notMadeText, notStartedAsChosenText, pausedText, requestedText, scheduleText, sinceText,
  sourceText, startBesideTimerText, stateText, zonedDate,
} from "../src/timer-start-texts.ts";

const berlin = "Europe/Berlin";
const readMs = Date.parse("2026-12-29T01:00:00.000Z");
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
  assert.match(stateText({ state: "held", pending: true, engineLacks: null }), /^Held\. The engine has not confirmed it yet; until then an instance can still start by itself, of this version if it already runs, or of a version before it\.$/u);
  assert.match(stateText({ state: "active", pending: true, engineLacks: null }), /not confirmed it yet, so a start may not come\. Until then a version before it goes on starting instances if its timer is active\.$/u);
  for (const state of ["finished", "replaced", "stopped"] as const) assert.notEqual(stateText({ state, pending: false, engineLacks: null }), pausedText);
});

test("where the engine lost a version, nobody is told that a timer goes on or that a start by hand is available", () => {
  for (const state of ["active", "held"] as const) for (const pending of [false, true]) {
    assert.match(stateText({ state, pending, engineLacks: "version" }), /starts nothing by itself until the process is deployed again\.$/u);
  }
  assert.match(stateText({ state: "held", pending: false, engineLacks: "laterVersion" }), /^Held, .* Nothing starts by itself until the process is deployed again\.$/u);
  assert.match(stateText({ state: "active", pending: true, engineLacks: "laterVersion" }), /can still start an instance by itself\.$/u);
  assert.equal(nextText({ ...timer, engineLacks: "version" }, readMs), "None until the process is deployed again");
});

test("from ten minutes on the page says how old its state is", () => {
  const toldMs = Date.parse(at);
  assert.equal(ageText(timer, toldMs + 599_999), null);
  assert.equal(ageText(timer, toldMs + 600_000, "UTC"), "As it was on 29 December 2026, 02:00 UTC. The engine has told nothing newer of this timer since, so it may be different now.");
  assert.equal(ageText({ readAt: null }, toldMs), null);
});

test("the source of a state names the version or the person it came from", () => {
  assert.equal(sourceText(timer), "Inherited from version 3");
  assert.equal(sourceText({ setBy: { by: "operator", actorId: "olga", fromVersion: null, at } }), "Set by olga");
  assert.equal(sourceText({ setBy: { by: "operator", actorId: null, fromVersion: null, at } }), "Set by an operator");
  const texts = (["default", "deployment", "engine", "update", "recovered"] as const).map((by) => sourceText({ setBy: { by, actorId: null, fromVersion: null, at } }));
  assert.equal(new Set(texts).size, 5);
  assert.equal(sourceText({ setBy: { by: "engine", actorId: null, fromVersion: 3, at } }), "Held because the version before it was held in the engine");
});

const endless = [{ kind: "cycle", periodMs: 60_000, repetitions: null }, { kind: "cron", expression: "0 0 6 * * ?" }] as const;
const ending = [{ kind: "cycle", periodMs: 60_000, repetitions: 3 }, { kind: "date", at }, { kind: "duration", ms: 60_000 }, null] as const;

test("the next date of a held timer is told as the one after a release", () => {
  assert.equal(nextText(timer, readMs, berlin), "29 December 2026, 02:00 UTC (03:00 Europe/Berlin)");
  assert.equal(nextText({ ...timer, state: "held" }, readMs, "UTC"), "None while it is held. Released now, it would start next on 29 December 2026, 02:00 UTC");
  for (const schedule of ending) {
    assert.equal(nextText({ ...timer, state: "held", nextDueAt: null, schedule }, readMs), "None while it is held. No further date is known.");
  }
  for (const schedule of endless) {
    assert.equal(nextText({ ...timer, state: "held", nextDueAt: null, schedule }, readMs), "None while it is held. Released, it goes on with its next date.");
  }
  assert.equal(nextText({ ...timer, nextDueAt: null }, readMs), "Not known yet");
  assert.equal(nextText({ ...timer, state: "finished", nextDueAt: null }, readMs), "None");
});

test("a date that passed by more than a minute is not told as a next one", () => {
  const dueMs = Date.parse(at);
  assert.equal(nextText(timer, dueMs + 60_000, "UTC"), "29 December 2026, 02:00 UTC");
  assert.equal(nextText(timer, dueMs + 60_001, "UTC"), "Was due on 29 December 2026, 02:00 UTC; the engine has not told what became of it");
});

test("since when a timer is active or held is told only where it follows what is wanted", () => {
  assert.equal(sinceText(timer, "UTC"), "Active since 29 December 2026, 02:00 UTC");
  assert.equal(sinceText({ ...timer, state: "held" }, "UTC"), "Held since 29 December 2026, 02:00 UTC");
  assert.match(sinceText({ ...timer, state: "held", pending: true }) ?? "", /^Held as asked for on .* not confirmed by the engine yet$/u);
  assert.equal(sinceText({ ...timer, state: "finished" }), null);
  assert.equal(sinceText({ ...timer, state: "held", engineLacks: "laterVersion" }), null);
});

test("a requested start is not told as an instance", () => {
  assert.equal(requestedText(at, "UTC"), "Start requested for 29 December 2026, 02:00 UTC. No instance is confirmed yet.");
  const byHand = { state: "requested", processInstanceId: "i", actorId: "olga", at } as const;
  assert.equal(byHandText(byHand, "UTC"), "Start by hand requested by olga on 29 December 2026, 02:00 UTC. No instance is confirmed yet.");
  assert.equal(byHandText({ ...byHand, state: "started" }, "UTC"), "Started by hand by olga on 29 December 2026, 02:00 UTC");
});

test("each reason of a date without an instance says what became of it, and who is done with how many", () => {
  assert.equal(notMadeText(skipped, "UTC"),
    "The timer started no instance at 3 dates, from 29 December 2026, 02:00 UTC to 29 December 2026, 23:30 UTC, because another date was late or its start still under way. These dates are not made up.");
  assert.match(notMadeText({ ...skipped, reason: "refused", refusal: "some-code", count: 1, atLeast: true }, "UTC"), /^The engine refused to start the process at 1 date or more, on 29 December 2026, 23:30 UTC\. Tell whoever maintains the process model, with the code some-code\.$/u);
  assert.doesNotMatch(notMadeText({ ...skipped, reason: "refused", refusal: "timer-start-superseded" }, "UTC"), /Plan a date/u);
  assert.match(notMadeText({ ...skipped, reason: "refused", refusal: "host.capacity.pendingTimers", refusalReason: CompletionRefusalReason.TooManyTimers }, "UTC"),
    /UTC\. The Process instance would wait for more Timers at once than the engine can keep\. A start at a date brings no values, .* the code host\.capacity\.pendingTimers\.$/u);
  assert.match(notMadeText({ ...skipped, reason: "answerLost" }), /not known, because the answer was lost\. Look for it under Process instances before you start one by hand\.$/u);
  assert.equal(doneText(skipped), null);
  const done = { count: 2, actorId: "olga", at };
  assert.equal(doneText({ ...skipped, done }, "UTC"), "2 dates marked as done by olga on 29 December 2026, 02:00 UTC, 1 since");
  assert.equal(doneText({ ...skipped, done: { ...done, count: 3 } }, "UTC"), "Marked as done by olga on 29 December 2026, 02:00 UTC");
});

test("a schedule is told in words", () => {
  assert.equal(scheduleText(timer.schedule), "Every hour");
  assert.equal(scheduleText({ kind: "cycle", periodMs: 93_600_000, repetitions: 3 }), "Every 1 day and 2 hours, 3 times in all");
  assert.equal(scheduleText({ kind: "date", at }, "UTC"), "Once, on 29 December 2026, 02:00 UTC");
  assert.equal(scheduleText({ kind: "duration", ms: 0 }), "Once, as soon as the version was deployed");
  assert.equal(scheduleText({ kind: "duration", ms: 60_000 }), "Once, 1 minute after the version was deployed");
  assert.equal(scheduleText({ kind: "cron", expression: "0 0 6 * * ?" }), "By the rule 0 0 6 * * ?");
});

test("before a change somebody reads what it does and what it does not", () => {
  const hold = changeQuestion({ ...timer, startingDueAt: at }, "held", "UTC");
  assert.equal(hold.title, "Hold the timer of Nightly, version 4?");
  assert.deepEqual([hold.consequences.length, hold.consequences.at(-1)], [3, "The start for 29 December 2026, 02:00 UTC is already requested, so its instance can still begin."]);
  assert.equal(changeQuestion(timer, "held").consequences.length, 2);
  assert.match(changeQuestion(timer, "active").consequences.join(" "), /first date after the release\. Dates that passed while the timer was held are not made up\./u);
  const first = (schedule: PublicTimerStart["schedule"]) => changeQuestion({ ...timer, state: "held", nextDueAt: null, schedule }, "active").consequences[0];
  for (const schedule of ending) assert.equal(first(schedule), "The page knows no further date of this timer. If its last date has passed, nothing will start.");
  for (const schedule of endless) assert.equal(first(schedule), "The process starts instances by itself again, from the first date after the release.");
  assert.match(changedText({ ...timer, state: "held" }, [5]), /paused.* Version 5, which waits for the engine, is held as well\.$/u);
});

test("a change that the engine has not confirmed begins with what is not so yet", () => {
  assert.match(changedText({ ...timer, state: "held", pending: true }, [5]), /^Not held yet\. The engine has not confirmed the hold of Nightly, version 4; .* can still start by itself\. Version 5, which waits/u);
  assert.match(changedText({ ...timer, pending: true }, []), /^Not active yet\. .* a start may not come\.$/u);
  assert.match(changedText({ ...timer, state: "held", pending: true, engineLacks: "version" }, []), /has lost this version/u);
});

test("the choice at a deployment says of an inherited hold that it stays, and of a passed date that it starts one instance", () => {
  assert.match(choiceText(null), /^A held timer stays held\. The timer of a new process is active, unless this installation holds new timers\. An active timer whose date has passed starts one instance at once\.$/u);
  assert.match(choiceText("active"), /date has already passed, one instance starts at once/u);
  assert.match(choiceText("held"), /starts no instance until somebody releases it/u);
});

test("each entry of a timer has a name of its own for what is marked as done", () => {
  const refused = { ...skipped, reason: "refused", refusal: "some-code" } as const;
  const names = [skipped, refused, { ...refused, refusal: "other-code" }, { ...skipped, reason: "answerLost" } as const].map((entry) => doneActionName(timer, entry));
  assert.equal(names[0], "Mark as done: skipped dates of Nightly, version 4");
  assert.equal(new Set(names).size, 4);
});

test("no text names the software that hosts the engine", () => {
  const texts = [
    pausedText, choiceText(null), choiceText("active"), choiceText("held"), startBesideTimerText, notStartedAsChosenText, changedText(timer, [5, 6]), changedText({ ...timer, pending: true }, []), notMadeText(skipped), scheduleText(null),
    ...(["default", "deployment", "engine", "update", "recovered"] as const).map((by) => sourceText({ setBy: { by, actorId: null, fromVersion: null, at } })),
    ...(["active", "held", "finished", "replaced", "stopped"] as const).map((state) => stateText({ state, pending: true, engineLacks: null })),
  ];
  for (const text of texts) assert.doesNotMatch(text, /Temporal|Workflow|population|Schedule\b/u);
});
