/**
 * Guard 15's time bounds: the overrun rule, the stage budgets and clean-build bound, the measured and hosted lanes'
 * calibration and CPU readings, and the kernel test groups (`kernel-build-budget.ts`).
 */
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdirSync, mkdtempSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { test } from "node:test";

import {
  budgetSeconds, buildFindings, buildHost, failingOverrun, overrun, calibration, childCpuTicks, cleanBoundFindings, cleanBuildBound, copiedLines, copyFindings, moduleTimes, referenceCpuVariable, runnerScale, typeScriptFindings,
  kernelTestGroupFindings, stageBudgetFindings, stageBudgets, stealTicks,
} from "./kernel-build-budget.ts";
import { repositoryRoot } from "./kernel-guard-scan.ts";

// Verify run 48896973004 failed at 246.4 s against 245 s, 0.6% over (owner, 2026-12-12: only half again over a bound breaks the build).
test("a time bound warns within half again its value and blocks only past it", () => {
  assert.equal(failingOverrun, 1.5);
  assert.deepEqual(overrun("t", 245, 245), []);
  assert.deepEqual(overrun("t", 246.4, 245), [{ warning: "t" }]);
  assert.deepEqual(overrun("t", 367.5, 245), [{ warning: "t" }]);
  assert.deepEqual(overrun("t", 367.6, 245), ["t"]);
  assert.deepEqual(overrun("t", 1e9, Number.POSITIVE_INFINITY), []);
});

// Verify run 47531521624 read one commit at 201.7 s and 185.3 s: one reference build per job carries about 3% noise.
test("guard 15 holds the run's mean calibrated clean build to the stage bound, never a single reading", () => {
  assert.deepEqual(cleanBoundFindings([201.7, 185.3], 200), []);
  assert.deepEqual(cleanBoundFindings([205, 201], 200), [{ warning: "G15 kernel clean build: the mean of 2 calibrated readings, 203.0 s, is above the 200 s bound" }]);
  assert.deepEqual(cleanBoundFindings([305, 301], 200), ["G15 kernel clean build: the mean of 2 calibrated readings, 303.0 s, is above the 200 s bound"]);
  assert.match(cleanBoundFindings([], 200).join("\n"), /G23 kernel clean build: no calibrated reading/u);
  assert.match(cleanBoundFindings([Number.NaN, 190], 200).join("\n"), /G23 kernel clean build: a reading is not a finite number of seconds/u);
});

test("the measured lane parses module timings, enforces its bounds and rejects an unread timing", () => {
  const output = "✔ [2/108] Built Kernel.IL.Types (1.6s)\n✔ [3/108] Built Kernel.IL.Query (341ms)\n✔ [4/108] Built Kernel.IL.Types:c.o (2.1s)\n";
  assert.deepEqual(moduleTimes(output), [{ module: "Kernel.IL.Types", seconds: 1.6 }, { module: "Kernel.IL.Query", seconds: 0.341 }]);
  assert.deepEqual(buildFindings("clean", 200, 180, [{ module: "Kernel.Step", seconds: 46 }]), [
    { warning: "G15 clean: 200.0 s, above the 180 s bound" },
    "G15 clean: Kernel.Step took 46.0 s, above 30 s",
  ]);
  assert.match(buildFindings("clean", 1, 180, []).join("\n"), /read no module timings/u);
});

// Verify runs 48312965173 and 48339039922 read the kernel tests at 34.6 s and 60.6 s: runners of one image differ in speed.
test("guard 15 holds the kernel tests to their bound in seconds on the reference runner, as it holds the Lean builds", () => {
  assert.deepEqual(typeScriptFindings("kernel tests", 60.6, 60, 0.5), []);
  assert.deepEqual(typeScriptFindings("kernel tests", 60.6, 60, 1.2), [
    { warning: "G15 kernel tests: 72.7 s on the reference runner (60.6 s here), above the 60 s bound" },
  ]);
  assert.deepEqual(typeScriptFindings("kernel tests", 91, 60), ["G15 kernel tests: 91.0 s, above the 60 s bound"]);
});

test("guard 15 times every kernel test file in exactly one group, and every group runs a file", () => {
  assert.deepEqual(kernelTestGroupFindings(readdirSync(path.join(repositoryRoot, "packages/kernel/test"))), []);
  assert.deepEqual(kernelTestGroupFindings(["a.test.ts", "b.capacity-test.ts", "lean-paired.ts"]), []);
  assert.deepEqual(kernelTestGroupFindings(["a.test.ts", "b.capacity-test.ts", "c.slow-test.ts"]), [
    "G15 packages/kernel/test/c.slow-test.ts: in 0 timed test groups, not 1",
  ]);
  assert.deepEqual(kernelTestGroupFindings(["a.test.ts"]), ["G23: no kernel test file is in the kernel capacity tests group (*.capacity-test.ts)"]);
});

test("the growth probe holds the copies' build to its bound per 1,000 copied lines and its modules to guard 15's", () => {
  // 86afaddc5's copies cost (211.7 - 181.3) / 3 = 10.1 s each on the reference runner (hosted run 46871279475), over about 8,150 lines.
  const timings = [{ module: "Kernel.FeatureCopy2.Flow", seconds: 4 }];
  assert.deepEqual(copyFindings(30.4, 3, 8150, timings), []);
  assert.deepEqual(copyFindings(30.4, 3, 8150, timings, 1.5), [
    { warning: "G22 fourfold kernel: each of the 3 copies built in 15.2 s on the reference runner (10.1 s here), 1.87 s per 1,000 of its 8150 lines, above the 1.3 s bound" },
  ]);
  assert.deepEqual(copyFindings(30.4, 3, 8150, timings, 2.5), [
    "G22 fourfold kernel: each of the 3 copies built in 25.3 s on the reference runner (10.1 s here), 3.11 s per 1,000 of its 8150 lines, above the 1.3 s bound",
  ]);
  assert.match(copyFindings(30.4, 3, 8150, [{ module: "Kernel.FeatureCopy2.Flow", seconds: 46 }]).join("\n"), /FeatureCopy2\.Flow took 46\.0 s, above 30 s/u);
  assert.match(copyFindings(30.4, 3, 8150, []).join("\n"), /read no module timings/u);
});

test("the growth probe's bound follows the features' size, not their number", () => {
  const timings = [{ module: "Kernel.FeatureCopy2.Flow", seconds: 4 }];
  assert.deepEqual(copyFindings(60.8, 3, 16300, timings), copyFindings(30.4, 3, 8150, timings));
  assert.equal(copyFindings(60.8, 3, 8150, timings).length, 1);
  assert.deepEqual(copyFindings(30.4, 3, 0, timings), ["G23: the growth probe counted no feature or admission line"]);
});

test("the growth probe counts every line of the feature and admission modules and nothing else", () => {
  const kernel = mkdtempSync(path.join(tmpdir(), "growth-lines-"));
  try {
    for (const [file, text] of [["Feature/A.lean", "a\n\nb\n"], ["Admission/Flow/B.lean", "c\n"], ["Laws/C.lean", "d\n"], ["Feature/notes.md", "e\n"]] as const) {
      mkdirSync(path.dirname(path.join(kernel, file)), { recursive: true });
      writeFileSync(path.join(kernel, file), text);
    }
    assert.equal(copiedLines(kernel), 4);
  } finally {
    rmSync(kernel, { recursive: true, force: true });
  }
});

test("guard 15's clean-build bound is the open stage's baseline plus its approved budget, from a well-formed table", () => {
  assert.deepEqual(stageBudgetFindings(stageBudgets), []);
  // The open row is stage C's: K5b's 245 s plus 55 s, the owner's decision of 2026-12-19 (O-C-2), which raised O-C-1's 15 s.
  assert.equal(cleanBuildBound(), 300);
  const [open] = stageBudgets;
  assert.ok(open !== undefined);
  const next = { ...open, stage: "K1", approved: "2026-12-20", baselineRun: 1, baselineSeconds: 190.4, budgetSeconds: 21.3 };
  assert.equal(cleanBuildBound([open, next]), 211.7);
  assert.match(stageBudgetFindings([]).join("\n"), /names no stage/u);
  assert.match(stageBudgetFindings([open, { ...next, stage: open.stage }]).join("\n"), /K0 has two rows/u);
  assert.match(stageBudgetFindings([open, { ...next, approved: "2026-12-01" }]).join("\n"), /K1 was approved before K0/u);
  assert.match(stageBudgetFindings([{ ...open, approved: "2 December" }]).join("\n"), /approval date 2 December/u);
  assert.match(stageBudgetFindings([{ ...open, budgetSeconds: 3.9 }]).join("\n"), /below the 4 s noise allowance/u);
  assert.match(stageBudgetFindings([{ ...open, baselineRun: 0 }]).join("\n"), /no hosted baseline run/u);
  assert.match(stageBudgetFindings([{ ...open, baselineSeconds: 0 }]).join("\n"), /no baseline seconds/u);
  assert.match(stageBudgetFindings([{ ...open, baselineSeconds: Number.POSITIVE_INFINITY }]).join("\n"), /no baseline seconds/u);
  assert.match(stageBudgetFindings([{ ...open, budgetSeconds: Number.POSITIVE_INFINITY }]).join("\n"), /not a finite number of seconds/u);
  assert.match(stageBudgetFindings([{ ...open, approved: "2026-13-45" }]).join("\n"), /approval date 2026-13-45/u);
});

test("the measured lane holds its Lean timings to the bounds in seconds on the reference runner", () => {
  const timings = [{ module: "Kernel.Step", seconds: 4 }];
  const at = (referenceCpu: number): number => runnerScale({ [referenceCpuVariable]: String(referenceCpu) }).factor;
  assert.equal(at(calibration.referenceCpuSeconds), 1);
  // A 200 s bound, held apart from the stage table so the scaling stays the subject. A runner twice as fast as the
  // reference: 120 s here is 240 s there, so it fails a bound its own seconds pass.
  assert.deepEqual(buildFindings("kernel clean build", 160, 200, timings, at(calibration.referenceCpuSeconds / 2)), [
    "G15 kernel clean build: 320.0 s on the reference runner (160.0 s here), above the 200 s bound",
  ]);
  // A slower runner: 210 s here is about 193 s there, within the bound its own seconds breach.
  assert.deepEqual(buildFindings("kernel clean build", 210, 200, timings, at(60)), []);
  assert.match(buildFindings("edit", 20, budgetSeconds.edit, [{ module: "Kernel.Step", seconds: 23 }], 2).join("\n"), /Kernel\.Step took 46\.0 s on the reference runner/u);
});

test("the hosted lane fails uncalibrated, while a run without /proc stays in its own seconds", () => {
  assert.equal(runnerScale({ GITHUB_ACTIONS: "true" }).findings.length, 1);
  assert.match(runnerScale({ GITHUB_ACTIONS: "true", [referenceCpuVariable]: "" }).findings.join("\n"), /no reference build CPU time/u);
  assert.deepEqual(runnerScale({}), { factor: 1, findings: [] });
  assert.deepEqual(runnerScale({ [referenceCpuVariable]: "garbage" }), { factor: 1, findings: [] });
});

test("the calibration reference is a commit of the checked-out history, so the lane's clone of HEAD holds it", () => {
  execFileSync("git", ["merge-base", "--is-ancestor", calibration.commit, "HEAD"], { cwd: repositoryRoot });
});

test("the measured lane names the CPU it timed on, so a hosted bound breach can be attributed to the runner", () => {
  const host = buildHost();
  assert.ok(host.cpuModel.length > 0);
  assert.ok(Number.isInteger(host.nproc) && host.nproc > 0 && host.nproc <= host.cpus);
  assert.equal(host.loadAverage.length, 3);
});

test("the measured lane reads its builds' CPU time and the host's steal time, so a slow timing names its cause", () => {
  // `/proc/self/stat` counts from its command name, which may hold spaces and parentheses: the waited-for children's
  // cutime and cstime are fields 16 and 17; `/proc/stat`'s `cpu` line holds steal eighth.
  const stat = "4242 (node (x) y) S 1 2 3 4 5 6 7 8 9 10 11 12 3000 500 7 8 9";
  assert.equal(childCpuTicks(stat), 3500);
  assert.equal(stealTicks("cpu  10 20 30 40 50 60 70 1234 0 0\ncpu0 1 2 3 4 5 6 7 8 0 0\n"), 1234);
  assert.equal(childCpuTicks("garbage"), null);
  assert.equal(stealTicks("intr 1 2 3\n"), null);
});
