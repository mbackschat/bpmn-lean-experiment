import assert from "node:assert/strict";
import { test } from "node:test";

import { End, carryWord, changesOf, cureWord, elsewhere, gapsOf, hypothesisWord, runOf, shortWord, tasksIn, type Change } from "./task-rows.ts";

/** Events from short words, each `after` seconds behind the one before. */
function history(...steps: readonly (readonly [after: number, kind: string, attempt?: number])[]) {
  let [at, eventId] = [1_000, 0];
  return steps.map(([after, kind, attempt = 1]) => {
    at += after;
    eventId += 1;
    const attributes = kind === "begin" ? { workflowExecutionStartedEventAttributes: { workflowTaskTimeout: { seconds: 10 } } } : kind === "task" ? { workflowTaskScheduledEventAttributes: { attempt } }
      : kind === "start" || kind === "suggest" ? { workflowTaskStartedEventAttributes: { identity: "worker-1", suggestContinueAsNew: kind === "suggest" } } : kind === "done" ? { workflowTaskCompletedEventAttributes: {} }
      : kind === "late" ? { workflowTaskTimedOutEventAttributes: { timeoutType: 1 } } : kind === "away" ? { workflowTaskTimedOutEventAttributes: { timeoutType: 2 } }
      : kind === "refused" ? { workflowTaskFailedEventAttributes: { cause: 1 } } : { workflowExecutionSignaledEventAttributes: {} };
    return { eventId, eventTime: { seconds: at, nanos: 0 }, ...attributes };
  }) as unknown as Parameters<typeof runOf>[1];
}

/** The history was read so many seconds after it began, and the server says at which attempt the Task under way is, `0` for none. */
const readAt = (second: number, attempt = 0) => ({ atMs: (1_000 + second) * 1_000, attempt });

const first = history([0, "begin"], [0, "task"], [0, "start"], [0, "done"], [1, "signal"], [0, "task"], [0, "suggest"], [0, "refused"], [0, "task"], [0, "start"], [10, "late"], [0, "signal"], [0, "task", 4], [20, "start"], [1, "done"], [0, "end"]);

test("a refused change with lost Tasks is read from Event History, those without Events included", () => {
  const runs = [runOf("one", first), runOf("two", history([32, "begin"], [0, "task"], [0, "start"], [1, "done"]))];
  assert.deepEqual([runs[0]!.taskS, runs[0]!.events, runs[0]!.tasks.map(({ end }) => end)], [10, 16, [End.Completed, End.Refused, End.Late, End.Completed]]);
  const gaps = gapsOf(runs, readAt(73));
  assert.deepEqual(gaps.map(({ ms, refused, late, hidden, crosses }) => [ms, refused, late, hidden, crosses]), [[32_000, 1, 1, 2, false], [1_000, 0, 0, 0, true]]);
  const changes = changesOf(runs, gaps, null);
  assert.deepEqual(changes, [{ run: 0, events: 16, standstillMs: 32_000, refused: 1, lost: 1, hidden: 2, inARow: 4 }]);
  assert.deepEqual(elsewhere(gaps, changes, runs, null, 5_000), []);
});

test("a long time before the end is due, or behind an ended Worker, belongs to no change", () => {
  const runs = [runOf("one", history([0, "begin"], [0, "task"], [0, "start"], [0, "done"], [0, "task"], [10, "away"], [0, "task"], [0, "start"], [6, "done"]))];
  const gaps = gapsOf(runs, readAt(60));
  assert.deepEqual(elsewhere(gaps, changesOf(runs, gaps, 1_000), runs, 1_000, 5_000).map(({ ms, notFetched, late }) => [ms, notFetched, late]), [[16_000, 1, 0]]);
});

test("a standstill that still lasts as the history is read counts with its time so far and every attempt that came to nothing", () => {
  const quick = [[0, "begin"], [0, "task"], [0, "start"], [0, "done"], [1, "signal"], [0, "task"], [0, "start"], [0, "done"]] as const;
  const open = [[1, "signal"], [0, "task"], [0, "start"], [10, "late"]] as const;
  // The server writes no Event of the attempts behind the first lost one: that the fourth is under way, it tells alone.
  const gaps = gapsOf([runOf("one", history(...quick, ...open))], readAt(41, 4));
  assert.deepEqual(gaps.map(({ ms, late, hidden, isOpen }) => [ms, late, hidden, isOpen]), [[1_000, 0, 0, false], [40_000, 1, 2, true]]);
  assert.deepEqual(gapsOf([runOf("one", history(...quick, [1, "signal"], [0, "task"]))], readAt(30, 1)).at(-1), { run: 0, event: 10, fromMs: 1_001_000, ms: 29_000, crosses: false, refused: 0, late: 0, notFetched: 0, failed: 0, hidden: 0, isOpen: true });
  assert.equal(gapsOf([runOf("one", history(...quick))], readAt(90)).length, 1, "nothing is due, so nothing stands still");
  assert.deepEqual(gapsOf([runOf("one", history([0, "begin"], [0, "task"], [0, "start"], [10, "late"]))], readAt(60, 2)).map(({ fromMs, ms, late }) => [fromMs, ms, late]), [[1_000_000, 60_000, 1]], "no Task was ever completed");
});

test("a change of Run that still stands as the history is read is one of the changes", () => {
  const due = runOf("one", history([0, "begin"], [0, "task"], [0, "start"], [0, "done"], [1, "signal"], [0, "task"], [0, "suggest"], [0, "refused"], [0, "task"], [0, "start"], [10, "late"]));
  const gaps = gapsOf([due], readAt(49, 3));
  const standing = { run: 0, events: 11, standstillMs: 49_000, refused: 1, lost: 1, hidden: 1, inARow: 3 };
  assert.deepEqual(changesOf([due], gaps, null), [standing]);
  assert.deepEqual(elsewhere(gaps, [standing], [due], null, 5_000), []);
  assert.equal(cureWord([...Array.from({ length: 40 }, () => ({ ...standing, events: 1_020, standstillMs: 300, lost: 0, hidden: 0 })), standing], 0).word, "REFUTED");
  // The next Run is there, and its first Task was never completed.
  const ended = runOf("one", history([0, "begin"], [0, "task"], [0, "start"], [0, "done"], [0, "signal"]));
  const next = runOf("two", history([1, "begin"], [0, "task"], [0, "start"], [10, "late"]));
  const crossing = gapsOf([ended, next], readAt(49, 2));
  assert.deepEqual(crossing.map(({ run, ms, crosses, late, isOpen }) => [run, ms, crosses, late, isOpen]), [[0, 49_000, true, 1, true]]);
  assert.deepEqual(changesOf([ended, next], crossing, null).map(({ run, standstillMs: ms, lost }) => [run, ms, lost]), [[0, 49_000, 1]]);
  // A Task that only happens to be under way is no change that stands.
  const calm = runOf("one", history([0, "begin"], [0, "task"], [0, "start"], [0, "done"], [1, "signal"], [0, "task"], [0, "suggest"]));
  assert.deepEqual(changesOf([calm], gapsOf([calm], readAt(3, 1)), null), []);
});

test("the words follow the limits", () => {
  const change = (more: Partial<Change> = {}): Change => ({ run: 0, events: 4_100, standstillMs: 300, refused: 0, lost: 0, hidden: 0, inARow: 0, ...more });
  const many = (count: number, more: Partial<Change> = {}) => Array.from({ length: count }, () => change(more));
  const fault = { standstillMs: 60_000, refused: 1, lost: 4 };
  assert.equal(hypothesisWord(many(5, fault)).word, "SAYS NOTHING");
  assert.equal(hypothesisWord([...many(8), ...many(2, fault)]).word, "NOT REFUTED");
  assert.equal(hypothesisWord([...many(7), ...many(3, { refused: 1 })]).word, "REFUTED", "refused and harmless");
  assert.equal(hypothesisWord([...many(8), ...many(2, { refused: 1 })]).word, "SAYS NOTHING");
  assert.equal(hypothesisWord([...many(8), ...many(2, { standstillMs: 60_000, lost: 4 })]).word, "REFUTED", "without a refused completion");
  const short = { events: 1_020 };
  assert.equal(cureWord(many(19, short), 0).word, "SAYS NOTHING");
  assert.match(cureWord(many(40, short), 0).why, /never tried/u);
  assert.deepEqual(cureWord([...many(39, short), change({ ...short, refused: 1, standstillMs: 2_000 })], 0), { word: "NOT REFUTED", why: "" });
  for (const bad of [{ lost: 1 }, { standstillMs: 10_000 }, { events: 2_001 }]) assert.equal(cureWord([...many(39, short), change({ ...short, ...bad })], 0).word, "REFUTED");
  assert.equal(cureWord(many(40, short), 1).word, "REFUTED");
});

test("what a Run passes on as it ends is read from its last Event", () => {
  const ends = (input: unknown) => [...history([0, "begin"], [0, "task"], [0, "start"], [0, "done"]), { eventId: 5, eventTime: { seconds: 1_001, nanos: 0 },
    workflowExecutionContinuedAsNewEventAttributes: { newExecutionRunId: "two", input: { payloads: [{ data: new TextEncoder().encode(JSON.stringify(input)) }] } } }] as unknown as Parameters<typeof runOf>[1];
  assert.deepEqual(runOf("one", ends({ owed: { words: [["order-1", [4, 5]], ["order-2", [6]]], passes: [] } })).carried, { receivers: 2, words: 3 });
  assert.deepEqual(runOf("one", ends({ entries: [] })).carried, { receivers: 0, words: 0 }, "the arms that carry nothing");
  assert.equal(runOf("one", first).carried, null, "it has not ended");
});

test("the Tasks of a standstill are told one by one, of many the first and the last", () => {
  const runs = [runOf("one", history([0, "begin"], [0, "task"], [0, "start"], [0, "done"], ...Array.from({ length: 12 }, () => [[1, "signal"], [0, "task"], [0, "start"], [10, "late"]] as const).flat(), [0, "signal"], [0, "task"], [0, "start"], [3, "done"], [1, "task"], [0, "start"], [0, "done"]))];
  const [gap] = gapsOf(runs, readAt(200));
  const rows = tasksIn(runs, gap!);
  assert.deepEqual([rows.length, rows[0], rows.at(-1)], [9, { run: 1, event: 6, attempt: 1, end: "late", seconds: 10, why: "" }, { run: 1, event: 54, attempt: 1, end: "completed", seconds: 3, why: "" }]);
});

test("the arm that carries words is judged by the limits of the cure, and by what the part holds", () => {
  const change: Change = { run: 0, events: 1_020, standstillMs: 300, refused: 0, lost: 0, hidden: 0, inARow: 0 };
  const many = (count: number, more: Partial<Change> = {}) => Array.from({ length: count }, () => ({ ...change, ...more }));
  const told = { wordless: 0, carried: 7, holds: 100, shouldHold: 100 };
  assert.deepEqual(carryWord(many(20), told), { word: "NOT REFUTED", why: "" });
  assert.equal(carryWord(many(19), told).word, "SAYS NOTHING");
  assert.match(carryWord(many(20), { ...told, carried: 0 }).why, /never tried/u);
  assert.equal(carryWord([...many(19), { ...change, standstillMs: 10_000 }], told).word, "REFUTED");
  assert.equal(carryWord(many(3, { lost: 1 }), told).word, "REFUTED", "a fault needs no twenty changes");
  assert.equal(carryWord(many(20), { ...told, wordless: 1 }).word, "REFUTED");
  for (const holds of [99, 101]) assert.match(carryWord(many(20), { ...told, holds }).why, /holds/u);
  assert.match(carryWord(many(20), { ...told, holds: null }).why, /does not say/u);
  assert.equal(carryWord(many(20), { ...told, shouldHold: null }).word, "NOT REFUTED", "a Signal that was sent again may come behind its removal, so the number says nothing");
});

test("what kept a refused Task back is the Event directly behind the refusal", () => {
  assert.deepEqual(runOf("one", first).refusedBy, ["workflowTaskScheduled"]);
  assert.deepEqual(runOf("one", history([0, "begin"], [0, "task"], [0, "start"], [0, "refused"], [0, "signal"], [0, "task"], [0, "start"], [1, "done"])).refusedBy, ["workflowExecutionSignaled"]);
});

test("the arm with short Runs is refuted by each of its own limits, and by those of the arm before it", () => {
  const change: Change = { run: 0, events: 280, standstillMs: 1_900, refused: 1, lost: 0, hidden: 0, inARow: 1 };
  const many = Array.from({ length: 30 }, () => change);
  const [told, times] = [{ wordless: 0, carried: 0, holds: 100, shouldHold: 100 }, { longestMs: 4_900, p95Ms: 1_900, maxMs: 4_900, mostEvents: 700 }];
  assert.deepEqual(shortWord(many, told, times), { word: "NOT REFUTED", why: "" });
  for (const wrong of [{ longestMs: 5_001 }, { p95Ms: 2_001 }, { p95Ms: null }, { maxMs: 5_001 }, { mostEvents: 279 }]) assert.equal(shortWord(many, told, { ...times, ...wrong }).word, "REFUTED", JSON.stringify(wrong));
  assert.equal(shortWord([...many, { ...change, lost: 1 }], told, times).word, "REFUTED");
  assert.match(shortWord(many.map((each) => ({ ...each, refused: 0 })), told, times).why, /no change was refused/u);
  assert.equal(shortWord(many.slice(0, 5), told, times).word, "SAYS NOTHING");
});
