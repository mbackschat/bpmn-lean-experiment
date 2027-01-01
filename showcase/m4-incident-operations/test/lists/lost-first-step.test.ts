import assert from "node:assert/strict";
import { test } from "node:test";

import { lostFirstStep, othersWentOn } from "./lost-first-step.ts";

// As the hosted run 53170590932 printed them on 2027-01-01.
const begun = ["2027-01-01T17:07:36.315Z workflowExecutionStarted", "2027-01-01T17:07:36.315Z workflowTaskScheduled", "2027-01-01T17:07:36.501Z workflowTaskStarted"];
const timedOut = [...begun, "2027-01-01T17:08:06.503Z workflowTaskTimedOut", "2027-01-01T17:08:06.503Z workflowTaskScheduled", "2027-01-01T17:08:06.506Z workflowTaskStarted"];
const lost = { beganMs: Date.parse("2027-01-01T17:07:36.501Z"), endedMs: Date.parse("2027-01-01T17:08:06.503Z") };

test("only a first step whose time ran out once counts as lost", () => {
  assert.deepEqual(lostFirstStep([...timedOut, "2027-01-01T17:08:06.533Z workflowTaskCompleted"]), lost);
  assert.equal(lostFirstStep([...timedOut, "2027-01-01T17:08:36.533Z workflowTaskTimedOut"]), null);
  assert.equal(lostFirstStep(timedOut), null);
  assert.equal(lostFirstStep([...begun, "2027-01-01T17:08:06.503Z workflowTaskCompleted"]), null);
  assert.equal(lostFirstStep(["unknown: no answer"]), null);
});

test("a step is not lost by Temporal alone where no other start was answered meanwhile, as when a Worker hangs", () => {
  assert.ok(othersWentOn(lost, [lost.beganMs + 10_000]));
  assert.ok(!othersWentOn(lost, []));
  assert.ok(!othersWentOn(lost, [lost.beganMs - 1, lost.beganMs + 500, lost.endedMs + 1]));
});
