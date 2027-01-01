import assert from "node:assert/strict";
import { test } from "node:test";

import { End, changesOf, cureWord, elsewhere, gapsOf, hypothesisWord, runOf, type Change } from "./task-rows.ts";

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

const first = history([0, "begin"], [0, "task"], [0, "start"], [0, "done"], [1, "signal"], [0, "task"], [0, "suggest"], [0, "refused"], [0, "task"], [0, "start"], [10, "late"], [0, "signal"], [0, "task", 4], [20, "start"], [1, "done"], [0, "end"]);

test("a refused change with lost Tasks is read from Event History, those without Events included", () => {
  const runs = [runOf("one", first), runOf("two", history([32, "begin"], [0, "task"], [0, "start"], [1, "done"]))];
  assert.deepEqual([runs[0]!.taskS, runs[0]!.events, runs[0]!.tasks.map(({ end }) => end)], [10, 16, [End.Completed, End.Refused, End.Late, End.Completed]]);
  const gaps = gapsOf(runs);
  assert.deepEqual(gaps.map(({ ms, refused, late, hidden, crosses }) => [ms, refused, late, hidden, crosses]), [[32_000, 1, 1, 2, false], [1_000, 0, 0, 0, true]]);
  const changes = changesOf(runs, gaps, null);
  assert.deepEqual(changes, [{ run: 0, events: 16, standstillMs: 32_000, refused: 1, lost: 1, hidden: 2, inARow: 4 }]);
  assert.deepEqual(elsewhere(gaps, changes, runs, null, 5_000), []);
});

test("a long time before the end is due, or behind an ended Worker, belongs to no change", () => {
  const runs = [runOf("one", history([0, "begin"], [0, "task"], [0, "start"], [0, "done"], [0, "task"], [10, "away"], [0, "task"], [0, "start"], [6, "done"]))];
  const gaps = gapsOf(runs);
  assert.deepEqual(elsewhere(gaps, changesOf(runs, gaps, 1_000), runs, 1_000, 5_000).map(({ ms, notFetched, late }) => [ms, notFetched, late]), [[16_000, 1, 0]]);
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
