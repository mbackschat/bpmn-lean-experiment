/** PROBE, never merged: the rules by which the trial of `INTAKE-13-COLLAPSE.md` counts steps, minutes and places. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { wasFull } from "./costs-rows.ts";
import { endingsOf, minutesOf, placesIn, type StepEvent } from "./step-record.ts";
import { fullnessOf } from "./throughput-parts.ts";

const at = (seconds: number, event: Omit<StepEvent, "eventTime">): StepEvent => ({ eventTime: { seconds, nanos: 0 }, ...event });

test("counts how the server ended the steps of a history in each minute after the return, and nothing before it", () => {
  const history = [at(90, { workflowTaskCompletedEventAttributes: {} }), at(100, { workflowTaskCompletedEventAttributes: {} }), at(110, { workflowTaskFailedEventAttributes: { cause: 1 } }),
    at(111, { workflowTaskStartedEventAttributes: {} }), at(165, { workflowTaskTimedOutEventAttributes: { timeoutType: 1 } }), at(166, { workflowTaskTimedOutEventAttributes: { timeoutType: 2 } }),
    at(167, { workflowTaskFailedEventAttributes: { cause: 14 } }), at(168, { workflowTaskFailedEventAttributes: { cause: 99 } }), at(300, { workflowExecutionContinuedAsNewEventAttributes: {} })];
  assert.deepEqual(endingsOf([history, [at(101, { workflowTaskCompletedEventAttributes: {} })]], 100_000),
    [{ done: 2, "something came": 1 }, { "too late": 1, "not taken": 1, "step failed": 1, "failed 99": 1 }, {}, { "began anew": 1 }]);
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
