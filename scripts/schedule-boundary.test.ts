/**
 * K3's schedule boundary: a closure's schedule is a parameter of the specification `settle` (Lean's `settleUnder`), never
 * a host input, so no host runs a schedule but the kernel's own. Only K3's sweep and the schedule oracle, which runs every
 * order of a closure's units to check admission's order-invariance refusals, name a `choose` schedule or its entries
 * outside the kernel's definitions of them, and only the specification and the laws name Lean's.
 */
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import test from "node:test";

type Source = Readonly<{ path: string; text: string }>;

const sweep = "packages/differential/test/schedule-sweep.integration-test.ts";
const oracle = "packages/differential/test/schedule-oracle.ts";
/** The checked-cache build replaces the kernel's `step.js` whole, so it forwards `stepUnder` without running a schedule. */
const checkedStep = "packages/differential/test/checked-cache-step.ts";

/** Each marker of a non-default schedule and the files that may name it. */
const markers: ReadonlyArray<readonly [RegExp, (path: string) => boolean]> = [
  [/\brunHostViewScheduled\b/u, (path) => path === "packages/kernel/src/run.ts" || path === sweep],
  [/\brunStepScheduled\b/u, (path) => path === "packages/kernel/src/run.ts" || path === oracle],
  [/\bScheduleTag\b/u, (path) => ["packages/kernel/src/step/order.ts", "packages/kernel/src/run.ts", sweep, oracle].includes(path)],
  [/\b(?:settleUnder|stepUnder|chosenUnit|Schedule\.choose)\b/u, (path) =>
    path === "Kernel/Step.lean" || path === "Kernel/Step/Order.lean" || path.startsWith("Kernel/Laws/")
      || path.startsWith("Kernel/Proofs/") || path.startsWith("packages/kernel/src/") || path === checkedStep],
];

/** One finding per source that names a marker outside the files allowed it, and one when no source names any. */
export function scheduleBoundaryFindings(sources: readonly Source[]): string[] {
  const findings: string[] = [];
  let named = false;
  for (const { path, text } of sources) {
    for (const [marker, allowed] of markers) {
      if (!marker.test(text)) continue;
      named = true;
      if (!allowed(path)) findings.push(`${path}: names ${marker.source}, a non-default closure schedule outside K3's sweep and oracle`);
    }
  }
  if (!named) findings.push("no source names a closure schedule: the scan read nothing");
  return findings;
}

function trackedSources(): Source[] {
  return execFileSync("git", ["ls-files", "--cached", "--others", "--exclude-standard"], { encoding: "utf8" })
    .split("\n")
    .filter((path) => /\.(?:ts|lean)$/u.test(path) && !path.includes("/dist/") && path !== "scripts/schedule-boundary.test.ts")
    .map((path) => ({ path, text: readFileSync(path, "utf8") }));
}

test("only K3's sweep and the schedule oracle run a closure schedule other than the kernel's own", () => {
  assert.deepEqual(scheduleBoundaryFindings(trackedSources()), []);
});

test("the schedule boundary reports a host that names a schedule, and an empty scan", () => {
  assert.deepEqual(scheduleBoundaryFindings([
    { path: sweep, text: "runHostViewScheduled(program, document, { tag: ScheduleTag.Choose, pick })" },
    { path: oracle, text: "runStepScheduled(program, state, input, firing, { tag: ScheduleTag.Choose, pick })" },
    { path: "packages/temporal-host/src/workflow.ts", text: "import { runHostViewScheduled } from \"@bpmn-lean/kernel/testing\";" },
    { path: "packages/differential/test/schedule-oracle-gate.ts", text: "import { runStepScheduled } from \"@bpmn-lean/kernel/testing\";" },
    { path: "Kernel/Run.lean", text: "Step.settleUnder hooks ctx (.choose pick) none" },
  ]), [
    "packages/temporal-host/src/workflow.ts: names \\brunHostViewScheduled\\b, a non-default closure schedule outside K3's sweep and oracle",
    "packages/differential/test/schedule-oracle-gate.ts: names \\brunStepScheduled\\b, a non-default closure schedule outside K3's sweep and oracle",
    "Kernel/Run.lean: names \\b(?:settleUnder|stepUnder|chosenUnit|Schedule\\.choose)\\b, a non-default closure schedule outside K3's sweep and oracle",
  ]);
  assert.deepEqual(scheduleBoundaryFindings([]), ["no source names a closure schedule: the scan read nothing"]);
});
