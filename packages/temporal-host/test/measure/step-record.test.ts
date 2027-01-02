/** PROBE, never merged: the rules by which the trial of `INTAKE-13-COLLAPSE.md` counts steps, minutes and places. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { wasFull } from "./costs-rows.ts";
import { endingsOf, minutesOf, placesIn, refusedIn, type StepEvent } from "./step-record.ts";
import { fullnessOf } from "./throughput-parts.ts";

const at = (seconds: number, event: Omit<StepEvent, "eventTime">): StepEvent => ({ eventTime: { seconds, nanos: 0 }, ...event });

test("counts how the server ended the steps of a history in each minute after the return, and nothing before it", () => {
  const history = [at(90, { workflowTaskCompletedEventAttributes: {} }), at(100, { workflowTaskCompletedEventAttributes: {} }), at(110, { workflowTaskFailedEventAttributes: { cause: 1 } }),
    at(111, { workflowTaskStartedEventAttributes: {} }), at(165, { workflowTaskTimedOutEventAttributes: { timeoutType: 1 } }), at(166, { workflowTaskTimedOutEventAttributes: { timeoutType: 2 } }),
    at(167, { workflowTaskFailedEventAttributes: { cause: 14 } }), at(168, { workflowTaskFailedEventAttributes: { cause: 99 } }), at(300, { workflowExecutionContinuedAsNewEventAttributes: {} })];
  assert.deepEqual(endingsOf([history, [at(101, { workflowTaskCompletedEventAttributes: {} })]], 100_000),
    [{ done: 2, "something came": 1 }, { "too late": 1, "not taken": 1, "step failed": 1, "failed 99": 1 }, {}, { "began anew": 1 }]);
});

test("names each part once whose step the server refused after the return, in whichever of its Runs", () => {
  const run = (workflowId: string, ...events: StepEvent[]): readonly StepEvent[] => [at(1, { workflowExecutionStartedEventAttributes: { workflowId } }), ...events];
  const refused = (seconds: number, cause = 1): StepEvent => at(seconds, { workflowTaskFailedEventAttributes: { cause } });
  assert.deepEqual(refusedIn([run("a", refused(120)), run("a", refused(130)), run("b", refused(99)), run("c", refused(120, 14)), run("d", refused(101))], 100_000), ["a", "d"]);
});

const line = (atMs: number, turns: number, longestMs: number, dropped: Record<string, number>, held = 3): string => `STEPS ${JSON.stringify({ worker: "intake", atMs, turnsAtOnce: held, line: held, kinds: { runIntakePart: { turns, longestMs, dropped } } })}`;
test("adds the lines of a Worker up to minutes, and keeps the largest of what is a maximum", () => {
  const log = [line(99_000, 1, 1, {}), "another word", line(115_000, 2, 9, { "something came": 1 }, 7), line(130_000, 3, 4, { "something came": 2, ended: 1 }), line(175_000, 5, 5, {})].join("\n");
  const [first, second] = minutesOf(log, 100_000)["intake"]!;
  assert.deepEqual(first, { worker: "intake", atMs: 130_000, turnsAtOnce: 7, line: 7, kinds: { runIntakePart: { turns: 5, longestMs: 9, dropped: { "something came": 3, ended: 1 } } } });
  assert.deepEqual(second!.kinds["runIntakePart"], { turns: 5, longestMs: 5, dropped: {} });
});

test("reads the places for steps of each queue from the SDK's own counts, and no others", () => {
  assert.deepEqual(placesIn([
    "# TYPE temporal_worker_task_slots_used gauge",
    'temporal_worker_task_slots_used{namespace="n",task_queue="q",worker_type="WorkflowWorker"} 41',
    'temporal_worker_task_slots_used{namespace="n",task_queue="q",worker_type="ActivityWorker"} 99',
    'temporal_worker_task_slots_available{namespace="n",task_queue="q",worker_type="WorkflowWorker"} 59',
    'temporal_worker_task_slots_used{namespace="n",task_queue="q intake",worker_type="WorkflowWorker"} 7',
  ].join("\n")), { q: 41, "q intake": 7 });
});

const sample = (atMs: number, cpuS: number, periods: number, fullPeriods: number) => ({ atMs, used: new Map([["worker-1", { cpuS, heldBackS: 0, memoryMiB: 1, periods, fullPeriods }]]), machine: { busy: 0, disk: 0, taken: 0, all: 1 }, loop: { idle: 0, active: 0, utilization: 0 }, ownS: 0 });
test("a Worker with a third of a processor is full by what it used before and after the stop, not by its share", () => {
  assert.deepEqual(fullnessOf(sample(0, 10, 100, 10), sample(20_000, 16, 1_100, 910), "worker-1", 1 / 3), { usedPercent: 90, fullPeriodsPercent: 90 });
  // Trial T above capacity, and at 85 % the nearer of the two.
  assert.deepEqual([wasFull(89.2, 92.2), wasFull(87.2, 91), wasFull(82.9, 97.4)], [true, true, false]);
});

test("reads what a Worker tells of its steps, by kind: steps, repetitions, questions, rebuilds, the line and why Runs were dropped", async (context) => {
  process.env["INTAKE_TELLS"] = "1";
  const { StepMinutes } = await import(new URL("../../dist/step-minutes.js", import.meta.url).href) as typeof import("../../src/step-minutes.ts");
  const lines: string[] = [];
  context.mock.method(console, "log", (text: string) => { lines.push(text); });
  const stopping = new AbortController();
  const steps = new StepMinutes("intake", stopping.signal);
  const fromMs = Date.now() - 1_000;
  steps.names("run-1", "runIntakePart");
  const quick = async (): Promise<string> => "done";
  assert.equal(await steps.turn("run-1", "step", Date.now() - 500, quick), "done");
  await steps.turn("run-1", "repetition", Date.now() - 500, quick);
  await steps.turn("run-1", "question", null, quick);
  await assert.rejects(steps.turn("run-1", "step", Date.now() - 2_000, async () => { throw new Error("given back"); }), /given back/u);
  steps.passes("run-1", "waits" as never, true);
  steps.passes("run-1", "passed" as never, false);
  steps.rebuilt("run-1", 40);
  steps.rebuilt("run-1", 99);
  steps.dropped("run-1", 7);
  stopping.abort();
  const [minute] = minutesOf(lines.join("\n"), fromMs)["intake"]!;
  const { turns, replayed, asked, lives, rebuilt, rebuildMs, gate, dropped, oldestMs, waitedMs } = minute!.kinds["runIntakePart"]!;
  assert.deepEqual({ turns, replayed, asked, lives, rebuilt, rebuildMs, gate, dropped, line: minute!.line, turnsAtOnce: minute!.turnsAtOnce },
    { turns: 4, replayed: 1, asked: 1, lives: 2, rebuilt: 1, rebuildMs: 40, gate: { waits: 1, passed: 1 }, dropped: { "something came": 1 }, line: 1, turnsAtOnce: 1 });
  assert.ok(Number(oldestMs) >= 2_000 && Number(oldestMs) < 4_000 && Number(waitedMs) >= 2_500, JSON.stringify(minute));
});
