import assert from "node:assert/strict";
import { test } from "node:test";

import { areOfOneStandstill, lostFirstStepMs } from "./lists/lost-first-step.ts";

// As the hosted run 53170590932 printed them on 2027-01-01.
const begun = ["2027-01-01T17:07:36.315Z workflowExecutionStarted", "2027-01-01T17:07:36.315Z workflowTaskScheduled", "2027-01-01T17:07:36.501Z workflowTaskStarted"];

test("only a first step whose time ran out counts as lost by Temporal", () => {
  assert.equal(lostFirstStepMs([...begun, "2027-01-01T17:08:06.503Z workflowTaskTimedOut", "2027-01-01T17:08:06.503Z workflowTaskScheduled"]), Date.parse("2027-01-01T17:07:36.501Z"));
  for (const next of [[], ["2027-01-01T17:08:06.503Z workflowTaskCompleted"], ["2027-01-01T17:08:06.503Z workflowTaskFailed"]]) assert.equal(lostFirstStepMs([...begun, ...next]), null);
  assert.equal(lostFirstStepMs(["unknown: no answer"]), null);
});

test("steps lost in one standstill began within a second", () => {
  assert.ok(areOfOneStandstill([]));
  assert.ok(areOfOneStandstill([501, 485, 507]));
  assert.ok(!areOfOneStandstill([501, 1_502]));
});
