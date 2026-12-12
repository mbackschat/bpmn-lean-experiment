import assert from "node:assert/strict";
import { test } from "node:test";

import { timeBudgetTitle } from "./kernel-build-budget.ts";
import { latestCompletedRuns, timeBudgetMessages } from "./time-budget-warnings.ts";
import type { RunSummary } from "./time-budget-warnings.ts";

const run = (databaseId: number, workflowName: string, status: string, conclusion: string): RunSummary =>
  ({ databaseId, workflowName, status, conclusion, createdAt: "2026-12-12T00:00:00Z" });

test("each workflow's warnings are read from its latest completed run, past a superseded or running one", () => {
  const runs = [run(5, "Verify", "in_progress", ""), run(4, "Verify", "completed", "cancelled"), run(3, "UI", "completed", "failure"),
    run(2, "Verify", "completed", "success"), run(1, "Verify", "completed", "failure")];
  assert.deepEqual(latestCompletedRuns(runs).map(({ databaseId }) => databaseId), [3, 2]);
});

test("only annotations under the time-budget title count", () => {
  assert.deepEqual(timeBudgetMessages([
    { title: timeBudgetTitle, message: "G15 kernel clean build: 269.0 s, above the 260 s bound" },
    { title: null, message: "Node.js 20 actions are deprecated" },
    { title: "time budgets", message: "near miss" },
  ]), ["G15 kernel clean build: 269.0 s, above the 260 s bound"]);
});
