import assert from "node:assert/strict";
import { test } from "node:test";

import { fullWord, heardOf, killedWord, messagesWord, mostWithin, nameWord, partPhase, sentOf, stopWord, unansweredOf, type Ended, type Filled, type Kept, type Killed, type PartPhase, type Stop, type Told } from "./full-rows.ts";
import { gapsOf, runOf } from "./task-rows.ts";

const data = (value: unknown) => ({ payloads: [{ data: new TextEncoder().encode(JSON.stringify(value)) }] });
const at = (ms: number) => ({ seconds: Math.floor(ms / 1_000), nanos: ms % 1_000 * 1e6 });

const phase: PartPhase = { longestMs: 4_900, lostTasks: 0, attemptsWithoutEvents: 0, changes: 50, refusedChanges: 5, mostEvents: 300, entries: 6_000, wordMedianMs: 100, wordP95Ms: 1_900, wordMaxMs: 4_900 };
const filled: Filled = { before: [81, 89], during: 86, processors: 1, machinePercent: 62 };
const kept: Kept = { wordless: 0, holds: 120, shouldHold: 120 };
test("each limit of the table refutes alone, and a Worker that is not full, or has no processor of its own, says nothing", () => {
  const word = (more: Partial<PartPhase> = {}, its: Partial<Filled> = {}, left: Partial<Kept> = {}) => fullWord({ ...phase, ...more }, 6_000, { ...filled, ...its }, { ...kept, ...left }).word;
  assert.equal(word(), "NOT REFUTED");
  for (const more of [{ longestMs: 5_001 }, { lostTasks: 1 }, { wordP95Ms: 2_001 }, { wordP95Ms: null }, { wordMaxMs: 5_001 }, { mostEvents: 701 }]) assert.equal(word(more), "REFUTED", JSON.stringify(more));
  for (const left of [{ wordless: 1 }, { holds: 119 }, { holds: null }]) assert.equal(word({}, {}, left), "REFUTED", JSON.stringify(left));
  for (const more of [{ changes: 19 }, { entries: 5_000 }]) assert.equal(word(more), "SAYS NOTHING", JSON.stringify(more));
  for (const its of [{ before: [79, 85] }, { before: [85] }, { before: [85, 91] }, { during: 93 }, { during: 79 }, { during: Number.NaN }, { processors: 2 }, { machinePercent: 76 }]) assert.equal(word({ longestMs: 9_000 }, its), "SAYS NOTHING", JSON.stringify(its));
  assert.match(fullWord({ ...phase, refusedChanges: 0 }, 6_000, filled, kept).why[0] ?? "", /never tried/u);
});

test("one name that is not divided has the limits of a busy part, and one for the looks that Messages bring", () => {
  const word = (more: Partial<PartPhase> = {}, looks: { readonly n: number; readonly p95Ms: number | null; readonly unanswered: number } = { n: 6_000, p95Ms: 200, unanswered: 0 }, left: Partial<Kept> = {}, machine = 60) => nameWord({ ...phase, ...more }, 6_000, { ...kept, ...left }, looks, machine).word;
  assert.equal(word(), "NOT REFUTED");
  for (const more of [{ longestMs: 5_001 }, { lostTasks: 1 }, { wordP95Ms: 2_001 }, { wordMaxMs: 5_001 }, { mostEvents: 701 }]) assert.equal(word(more), "REFUTED", JSON.stringify(more));
  assert.equal(word({}, { n: 6_000, p95Ms: 1_001, unanswered: 0 }), "REFUTED");
  assert.equal(word({}, { n: 5_999, p95Ms: 200, unanswered: 1 }), "REFUTED");
  assert.equal(word({}, undefined, { wordless: 1 }), "REFUTED");
  for (const [more, looks, machine] of [[{ entries: 5_399 }, undefined, 60], [{}, { n: 5_399, p95Ms: 200, unanswered: 0 }, 60], [{}, undefined, 76]] as const) assert.equal(word(more, looks, {}, machine), "SAYS NOTHING");
});

test("the Messages beside it have limits of their own", () => {
  const told: Told = { n: 1_200, p95Ms: 4_000, lost: 0, foundNobody: 0, finishedAMinute: 118 };
  const word = (more: Partial<Told> = {}, its: Partial<Filled> = {}) => messagesWord({ ...told, ...more }, 120, 10, { ...filled, ...its }).word;
  assert.equal(word(), "NOT REFUTED");
  for (const more of [{ p95Ms: 5_001 }, { lost: 1 }, { foundNobody: 1 }, { finishedAMinute: 107 }]) assert.equal(word(more), "REFUTED", JSON.stringify(more));
  assert.equal(word({ n: 1_000 }), "SAYS NOTHING");
  assert.equal(word({ lost: 1 }, { during: 50 }), "SAYS NOTHING");
});

const ended = (length: number, kind: string | null, code: string | null = null): Ended[] => Array.from({ length }, (_, each) => ({ id: String(each), kind, code, silent: null }));
test("a stop is withstood if nothing was refused or lost, and says nothing where the clock of a really silent instance did not run", () => {
  const stop: Stop = { toTake: ended(60, "committed"), behind: ended(5, "noMatch"), instancesEnded: 60, control: { id: "c", kind: "refused", code: "no-answer", silent: "S" }, controlS: 170, controlFromTo: [150, 245], stoodS: 480, leastStoodS: 470 };
  const word = (more: Partial<Stop>) => stopWord({ ...stop, ...more }).word;
  assert.equal(word({}), "NOT REFUTED");
  for (const more of [{ toTake: [...ended(59, "committed"), ...ended(1, "refused", "no-answer")] }, { toTake: [...ended(59, "committed"), ...ended(1, null)] }, { toTake: [...ended(59, "committed"), ...ended(1, "noMatch")] },
    { behind: ended(5, "refused") }, { behind: ended(5, "committed") }, { behind: ended(5, null) }, { instancesEnded: 59 }]) assert.equal(word(more), "REFUTED", JSON.stringify(more).slice(0, 200));
  for (const more of [{ control: { ...stop.control, kind: null, code: null } }, { controlS: 20 }, { controlS: 300 }, { controlS: null }, { stoodS: 100 }, { toTake: ended(49, "committed") }]) assert.equal(word(more), "SAYS NOTHING", JSON.stringify(more).slice(0, 200));
});

test("a dead Worker's parts answer in time, and nobody is refused meanwhile", () => {
  const killed: Killed = { held: 300, answeredS: [1, 149], messages: ended(200, "noMatch"), lostTasks: 0, entriesMissing: 0 };
  const word = (more: Partial<Killed>) => killedWord({ ...killed, ...more }).word;
  assert.equal(word({}), "NOT REFUTED");
  for (const more of [{ answeredS: [151] }, { answeredS: [null] }, { messages: [...ended(200, "noMatch"), ...ended(1, "refused")] }, { messages: [...ended(200, "noMatch"), ...ended(1, null)] }, { lostTasks: 1 }, { entriesMissing: 1 }]) assert.equal(word(more), "REFUTED");
  for (const more of [{ held: 249 }, { messages: ended(99, "noMatch") }]) assert.equal(word(more), "SAYS NOTHING");
});

test("the time of a word runs from the first Signal of its entry in the sender's history to the word in its listener's", () => {
  const says = (ms: number, message: unknown) => ({ eventTime: at(ms), signalExternalWorkflowExecutionInitiatedEventAttributes: { input: data(message) } });
  const sender = sentOf([says(1_000, { puts: [{ id: 7, entry: { instance: "A" } }], removals: [] }), { eventTime: at(1_500), signalExternalWorkflowExecutionFailedEventAttributes: {} }, says(2_500, { puts: [{ id: 7, entry: { instance: "A" } }], removals: [] }),
    says(3_000, { puts: [], removals: [{ instance: "A" }] }), says(4_000, { puts: [{ id: 8, entry: { instance: "B" } }], removals: [] })] as never);
  assert.deepEqual([[...sender.putMs], [...sender.back], [...sender.instances], sender.givenUp], [[[7, 1_000], [8, 4_000]], ["A"], ["A", "B"], 1]);
  const heard = heardOf([{ eventTime: at(3_200), workflowExecutionSignaledEventAttributes: { input: data([7]) } }, { eventTime: at(4_100), workflowExecutionSignaledEventAttributes: { input: data([7, 8]) } }] as never);
  assert.deepEqual([...heard], [[7, 3_200], [8, 4_100]]);
  // Two Runs, each with one Task; the second one's Task ends 2.5 s after the first one's.
  const task = (id: number, ms: number) => [{ eventId: id, eventTime: at(ms), workflowTaskScheduledEventAttributes: { attempt: 1 } }, { eventId: id + 1, eventTime: at(ms), workflowTaskStartedEventAttributes: {} }, { eventId: id + 2, eventTime: at(ms + 100), workflowTaskCompletedEventAttributes: {} }];
  const runs = [runOf("one", [{ eventId: 1, eventTime: at(900), workflowExecutionStartedEventAttributes: {} }, ...task(2, 1_000)] as never), runOf("two", [{ eventId: 1, eventTime: at(1_100), workflowExecutionStartedEventAttributes: {} }, ...task(2, 3_500)] as never)];
  const gaps = gapsOf(runs, { atMs: 9_000, attempt: 0 });
  const of = (fromMs: number, toMs: number) => { const { changes, longestMs, entries, wordMaxMs } = partPhase(runs, gaps, 250, sender.putMs, heard, fromMs, toMs); return [changes, longestMs, entries, wordMaxMs]; };
  assert.deepEqual(of(0, 9_000), [1, 2_500, 2, 2_200]);
  assert.deepEqual(of(3_700, 9_000), [0, 0, 1, 100], "what lies before the phase is no part of it");
});

test("questions that nobody answered are read from the Workers' own lines and counted in any span", () => {
  const said = unansweredOf("x INTAKE silent-0-w did not answer a command, 1000\nINTAKE silent-0-w did not answer its room, 2000\nINTAKE a Query without an answer, attempt 1");
  assert.deepEqual(said, [{ instance: "silent-0-w", byRoom: false, atMs: 1_000 }, { instance: "silent-0-w", byRoom: true, atMs: 2_000 }]);
  assert.equal(mostWithin([0, 10, 19, 20, 50], 20), 3);
  assert.equal(mostWithin([], 20), 0);
});
