/**
 * The one-shot Schedule assessment: the immutable stored firing action and occurrence against what the caller expects,
 * then the single action's phase from the Schedule's counters.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { ExpectedSchedule, StoredSchedule } from "../src/schedules.ts";

const schedules = await import(new URL("../dist/schedules.js", import.meta.url).href) as
  typeof import("../src/schedules.ts");
const { ScheduleHold, SchedulePhase, assessSchedule, scheduleActionAtMs, scheduleCatchupWindowMs, scheduleHold } = schedules;

const due = Date.UTC(2026, 10, 9, 12, 0, 0);

const expected: ExpectedSchedule = {
  scheduleId: "schedule-1",
  dueAtEpochMs: due,
  workflowIdBase: "process-1",
  taskQueue: "queue",
  memo: { intent: { sha256: "abc" } },
};

const pending: StoredSchedule = {
  scheduleId: "schedule-1",
  workflowType: "runTimerStartFiring",
  taskQueue: "queue",
  workflowId: "process-1",
  memo: { intent: { sha256: "abc" } },
  startAtEpochMs: due,
  endAtEpochMs: due,
  overlapSkip: true,
  catchupWindowMs: scheduleCatchupWindowMs,
  paused: false,
  remainingActions: 1,
  actionsTaken: 0,
  actionsMissed: 0,
  actionsSkipped: 0,
  nextActionEpochMs: [due],
  recentWorkflowIds: [],
  runningWorkflowIds: [],
  createdAtEpochMs: due - 2_000,
  observedAtEpochMs: due - 1_000,
};

const started: StoredSchedule = {
  ...pending,
  remainingActions: 0,
  actionsTaken: 1,
  nextActionEpochMs: [],
  recentWorkflowIds: ["process-1-2026-11-09T12:00:00Z"],
  runningWorkflowIds: ["process-1-2026-11-09T12:00:00Z"],
};

test("a Schedule before its due instant is pending, with its paused state", () => {
  assert.deepEqual(assessSchedule(pending, expected), { phase: SchedulePhase.Pending, paused: false });
  assert.deepEqual(assessSchedule({ ...pending, paused: true }, expected), { phase: SchedulePhase.Pending, paused: true });
});

test("an occurrence due within a second fires at the first whole UTC second not before it", () => {
  assert.equal(scheduleActionAtMs(due), due, "a whole-second occurrence fires at its due instant");
  assert.equal(scheduleActionAtMs(due + 1), due + 1_000);
  assert.equal(scheduleActionAtMs(due + 999), due + 1_000);
  const occurrence = due - 250;
  assert.deepEqual(assessSchedule(pending, { ...expected, dueAtEpochMs: occurrence }), { phase: SchedulePhase.Pending, paused: false });
  assert.equal(assessSchedule({ ...pending, startAtEpochMs: occurrence, endAtEpochMs: occurrence, nextActionEpochMs: [occurrence] },
    { ...expected, dueAtEpochMs: occurrence }).phase, SchedulePhase.Drift);
});

test("a Schedule whose one action ran names the one Workflow it started", () => {
  assert.deepEqual(assessSchedule(started, expected), {
    phase: SchedulePhase.Started,
    paused: false,
    workflowId: "process-1-2026-11-09T12:00:00Z",
  });
});

test("a Schedule read while its action runs is firing until its start can no longer be under way, and then tells nothing of the date", () => {
  // Temporal has spent the remaining action and not yet counted it as taken.
  const takenUp: StoredSchedule = { ...pending, remainingActions: 0, nextActionEpochMs: [], observedAtEpochMs: due + 200 };
  assert.deepEqual(assessSchedule(takenUp, expected), { phase: SchedulePhase.Firing, paused: false });
  assert.deepEqual(assessSchedule({ ...takenUp, paused: true }, expected), { phase: SchedulePhase.Firing, paused: true });
  const last = due + 2 * scheduleCatchupWindowMs;
  assert.equal(assessSchedule({ ...takenUp, observedAtEpochMs: last }, expected).phase, SchedulePhase.Firing);
  for (const paused of [false, true]) {
    assert.equal(assessSchedule({ ...takenUp, paused, observedAtEpochMs: last + 1 }, expected).phase, SchedulePhase.Unrecorded);
  }
  assert.equal(assessSchedule({ ...takenUp, actionsSkipped: 1 }, expected).phase, SchedulePhase.InvalidPhase);
});

test("two different started Workflows are an invalid phase, never a choice", () => {
  const assessment = assessSchedule({ ...started, runningWorkflowIds: ["other"] }, expected);
  assert.equal(assessment.phase, SchedulePhase.InvalidPhase);
});

test("an action that missed the catch-up window is missed", () => {
  const missed = { ...pending, actionsMissed: 1, nextActionEpochMs: [] };
  assert.deepEqual(assessSchedule(missed, expected), { phase: SchedulePhase.Missed, paused: false });
});

test("an instant the service passed without taking or missing the action has lapsed", () => {
  const lapsed = { ...pending, nextActionEpochMs: [] };
  assert.deepEqual(assessSchedule(lapsed, expected), { phase: SchedulePhase.Lapsed, paused: false });
  assert.deepEqual(assessSchedule({ ...lapsed, paused: true }, expected), { phase: SchedulePhase.Lapsed, paused: true });
  assert.equal(assessSchedule({ ...lapsed, actionsMissed: 2 }, expected).phase, SchedulePhase.InvalidPhase);
});

test("a Schedule created once Temporal may have forgotten an earlier one witnesses nothing about it", () => {
  const forgotten = due + 7 * 24 * 3_600_000;
  const lapsed = { ...pending, nextActionEpochMs: [], observedAtEpochMs: forgotten + 1_000 };
  assert.equal(assessSchedule({ ...lapsed, createdAtEpochMs: forgotten - 1 }, expected).phase, SchedulePhase.Lapsed);
  for (const paused of [false, true]) {
    assert.deepEqual(assessSchedule({ ...lapsed, paused, createdAtEpochMs: forgotten }, expected), { phase: SchedulePhase.Unwitnessed, paused });
  }
});

test("a stopped Schedule holds its identifier until the service passed the instant by its own account", () => {
  const stopped = { ...pending, paused: true };
  const released = due + 2 * scheduleCatchupWindowMs + 1;
  assert.equal(scheduleHold(stopped), ScheduleHold.Unreached);
  assert.equal(scheduleHold({ ...stopped, nextActionEpochMs: [], observedAtEpochMs: released - 1 }), ScheduleHold.Unreached);
  assert.equal(scheduleHold({ ...stopped, observedAtEpochMs: released }), ScheduleHold.Unprocessed);
  assert.equal(scheduleHold({ ...stopped, nextActionEpochMs: [], observedAtEpochMs: released }), ScheduleHold.None);
  assert.equal(scheduleHold({ ...started, paused: true }), ScheduleHold.None, "paused by its failed firing, not by a cancellation");
  assert.equal(scheduleHold(pending), ScheduleHold.None);
});

test("a stored action, occurrence or policy other than expected is drift, whatever the phase", () => {
  for (const drifted of [
    { ...pending, memo: { intent: { sha256: "other" } } },
    { ...pending, workflowType: "otherWorkflow" },
    { ...pending, workflowType: "runProcess" },
    { ...pending, startAtEpochMs: due + 1_000 },
    { ...pending, overlapSkip: false },
    { ...started, workflowId: "process-2" },
  ]) {
    assert.equal(assessSchedule(drifted, expected).phase, SchedulePhase.Drift);
  }
});

test("a Schedule on another Task Queue is another installation's, whatever else of it differs", () => {
  for (const other of [{ ...pending, taskQueue: "elsewhere" }, { ...started, taskQueue: "elsewhere", memo: {}, startAtEpochMs: due + 1_000 }]) {
    assert.deepEqual(assessSchedule(other, expected), { phase: SchedulePhase.Foreign });
  }
});
