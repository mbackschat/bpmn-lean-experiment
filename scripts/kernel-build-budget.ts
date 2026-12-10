/**
 * The measured half of guard 15 and the growth probe of guard 22
 * (docs/kernel/ARCHITECTURE-SPEC.md#guardrails-against-degradation), for the hosted lanes.
 *
 * `lean` builds a fresh clone of HEAD and fails on a clean executable build above the open stage's bound (`cleanBuildBound`), a body or interface edit of
 * the largest feature or admission module above 30 seconds, or any single module above 30 seconds. It also proves
 * `scripts/kernel-dispatch.lean` against a seeded violation (guard 23), which only a built kernel can show.
 * `growth` builds the single kernel clean, then copies every feature and admission module three times under renamed
 * namespaces and holds the copies' build to a bound per copy (`budgetSeconds.featureCopy`) and the fourfold kernel to the
 * same edit and module bounds: build cost that grows with the features fails here, while the code is still small.
 * `typescript` needs `node_modules`, which the hosted Lean lane does not install, so the runtime lane runs it.
 * `calibrate` builds a pinned reference and prints its CPU seconds, so `lean`, `growth` and `typescript` hold their timings
 * to the bounds in seconds on the reference runner (`calibration`): hosted runners of one image differ in speed by up to 1.7x.
 *
 * Scope: reads the repository and writes only inside one temporary clone, removed on exit; never a repository file.
 * Effect: none on the working tree. Bounds change only by owner decision.
 */
import { spawnSync } from "node:child_process";
import { appendFileSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { availableParallelism, cpus, loadavg, tmpdir } from "node:os";
import path from "node:path";
import { performance } from "node:perf_hooks";
import { fileURLToPath } from "node:url";

import { loadTree, repositoryRoot } from "./kernel-guard-scan.ts";
import { branchCommits, reportLines } from "./kernel-guard-report.ts";

/**
 * Guard 15's fixed bounds, and guard 22's bound on the build of one feature copy (`featureCopy`), which the owner set on
 * 2026-12-02 after DC21's laws took the fourfold kernel to 211.7 s on the reference runner (hosted run 46871279475, AMD
 * EPYC 7763) against an absolute 210 s, while one copy of every feature and admission module still cost 10.1 s: the
 * growth was shared law volume, which an absolute fourfold bound charged twice, and the probe now bounds what grows with
 * the features. The clean build's bound is the open stage's (`cleanBuildBound`).
 */
export const budgetSeconds = { featureCopy: 15, edit: 30, singleModule: 30, typeCheck: 10, tests: 60, capacityTests: 30 } as const;

/** One stage's clean-build budget: its baseline, a hosted calibrated clean build, and the seconds the owner approved on top. */
export type StageBudget = Readonly<{
  stage: string;
  /** The owner's approval, `YYYY-MM-DD`. */
  approved: string;
  /** The hosted Verify run whose calibrated clean build is the baseline. */
  baselineRun: number;
  baselineSeconds: number;
  budgetSeconds: number;
  note: string;
}>;

/** The run-to-run noise every budget includes: about 2% of the clean build (2026-12-04, hosted calibrated runs). */
export const noiseAllowanceSeconds = 4;

/**
 * Guard 15's clean-build budget per stage, the open stage last (owner, 2026-12-04). Planned proof volume outgrows any one
 * absolute ceiling (K5 alone about 31,000 lines, at 0.3-1.0 s per 100 lines), so each stage's budget is priced from the
 * last calibrated seconds per proof line when the stage starts and approved by the owner before it is added; an overrun
 * is a missed budget, reported at once and resolved by restructuring, less proof volume or the owner's decision, never by
 * a row the owner did not approve. K0's row restates the 200 s the owner set on 2026-12-02.
 */
export const stageBudgets: readonly StageBudget[] = [
  {
    stage: "K0", approved: "2026-12-02", baselineRun: 46871279475, baselineSeconds: 181.3, budgetSeconds: 18.7,
    note: "DC21's indexes are bounded by this row's calibrated seconds alone, which replaced their paired-instruction cap (owner, 2026-12-06): hosted readings put the cap's seconds per G 3-9x too high, and one whole-library pair's noise (about 3 G) matched a unit's cost",
  },
  {
    stage: "A2", approved: "2026-12-07", baselineRun: 47759832526, baselineSeconds: 200, budgetSeconds: 15,
    note: "the owner set 200 s plus 15 s, the baseline at K0's bound rather than A1's closing run (196.0 and 196.7 s): five A2 heads within 0.5% more Lean lines read means of 192.1-202.2 s, a mean of two readings spreading about 3.9 s, so A1 and A2 never had a row of their own and K0's bound failed on noise",
  },
  {
    stage: "K5a", approved: "2026-12-09", baselineRun: 47965579826, baselineSeconds: 215, budgetSeconds: 15,
    note: "the owner set A2's bound plus 15 s (O-K5a-1), the baseline at A2's bound as A2's row took K0's: K5a's proofs read hosted means of 209.6-219.7 s and A4's heads 215.8-221.7 s against 215 s, at about 1.5-2.2 s per 1,000 net Lean lines, with a flat module profile, so no restructuring recovers it",
  },
  {
    stage: "K5b", approved: "2026-12-10", baselineRun: 48484936270, baselineSeconds: 230, budgetSeconds: 15,
    note: "the owner set K5a's bound plus 15 s (O-K5b-1), the baseline at K5a's bound as K5a's row took A2's: J's head read 229.1 and 222.7 s and K5b's keyed completions with the retained-record index 229.6 and 232.6 s, 2,848 net Lean lines for about 5.2 s, inside K5a's 1.5-2.2 s per 1,000 lines, with no module above the 30 s bound, so no restructuring recovers it; K5b's footprint, U1, E-unit and settle-agreement volume reprices this row when K5b re-takes its unit count",
  },
];

/** The clean-build bound of the open stage of `budgets`: its baseline plus its budget, in reference-runner seconds. */
export function cleanBuildBound(budgets: readonly StageBudget[] = stageBudgets): number {
  const open = budgets.at(-1);
  if (open === undefined) throw new Error("G15: the stage budget table names no stage");
  return Math.round((open.baselineSeconds + open.budgetSeconds) * 10) / 10;
}

/**
 * Guard 15's clean-build bound over one Verify run: the mean of its calibrated clean builds (the Lean checks job's and
 * the growth probe's), since one reading carries its reference build's noise. Verify run 47531521624 read one commit at
 * 201.7 s and 185.3 s, with the same build CPU as the run before; eight readings of one kernel shape spread 182-202 s
 * (2026-12-05). The bound and its noise allowance are unchanged.
 */
export function cleanBoundFindings(readings: readonly number[], bound: number = cleanBuildBound()): string[] {
  if (readings.length === 0) return ["G23 kernel clean build: no calibrated reading reached the bound"];
  if (!readings.every(Number.isFinite)) return ["G23 kernel clean build: a reading is not a finite number of seconds"];
  const mean = readings.reduce((sum, reading) => sum + reading, 0) / readings.length;
  return mean > bound ? [`G15 kernel clean build: the mean of ${readings.length} calibrated readings, ${mean.toFixed(1)} s, is above the ${bound} s bound`] : [];
}

/**
 * Where a lane records its calibrated clean build for the run's bound: the step's GitHub output (`clean`), read by the
 * `verify_lean_bound` job, and a local `verify.sh all`'s record file. With neither, the lane bounds its own reading.
 */
function recordCleanBuild(seconds: number): boolean {
  const targets = [process.env.GITHUB_OUTPUT, process.env[cleanRecordVariable]].filter((target): target is string => target !== undefined && target !== "");
  for (const target of targets) appendFileSync(target, target === process.env.GITHUB_OUTPUT ? `clean=${seconds.toFixed(1)}\n` : `${seconds.toFixed(1)}\n`);
  return targets.length > 0;
}

/** The environment variable naming a local `verify.sh all`'s record file of calibrated clean builds. */
export const cleanRecordVariable = "KERNEL_BUILD_CLEAN_RECORD";

/** Whether `text` is a `YYYY-MM-DD` date that exists in the calendar. */
function isCalendarDate(text: string): boolean {
  if (!/^\d{4}-\d{2}-\d{2}$/u.test(text)) return false;
  const date = new Date(`${text}T00:00:00Z`);
  return !Number.isNaN(date.getTime()) && date.toISOString().startsWith(text);
}

/** What makes `budgets` unfit to bound the build: no row, a stage twice, approval out of order, a malformed row. */
export function stageBudgetFindings(budgets: readonly StageBudget[]): string[] {
  if (budgets.length === 0) return ["G15: the stage budget table names no stage"];
  return budgets.flatMap((row, index) => {
    const earlier = budgets.slice(0, index);
    const previous = earlier.at(-1);
    return [
      ...(earlier.some((other) => other.stage === row.stage) ? [`G15: stage ${row.stage} has two rows`] : []),
      ...(isCalendarDate(row.approved) ? [] : [`G15: stage ${row.stage} has the approval date ${row.approved}, not a YYYY-MM-DD calendar date`]),
      ...(previous !== undefined && row.approved < previous.approved ? [`G15: stage ${row.stage} was approved before ${previous.stage}, the row above it`] : []),
      ...(Number.isSafeInteger(row.baselineRun) && row.baselineRun > 0 ? [] : [`G15: stage ${row.stage} names no hosted baseline run`]),
      ...(Number.isFinite(row.baselineSeconds) && row.baselineSeconds > 0 ? [] : [`G15: stage ${row.stage} has no baseline seconds`]),
      ...(!Number.isFinite(row.budgetSeconds)
        ? [`G15: stage ${row.stage}'s budget ${row.budgetSeconds} is not a finite number of seconds`]
        : row.budgetSeconds >= noiseAllowanceSeconds ? [] : [`G15: stage ${row.stage}'s budget ${row.budgetSeconds} s is below the ${noiseAllowanceSeconds} s noise allowance`]),
    ];
  });
}

/**
 * The reference build that turns a hosted Lean timing into seconds on the reference runner, the AMD EPYC 7763 on which
 * the owner set the bounds: main's `Kernel.Proofs.Frame` at a pinned commit, built clean in the same job, whose CPU time
 * there is `referenceCpuSeconds` (median of five 7763 runners). Hosted runners differ in CPU speed, not load (host steal 0
 * on every sampled run): on eight runners of four CPU models (2026-11-30, study run 46434819688) one kernel built in
 * 94.7-162.3 s, a coefficient of variation of 18.9%, and in 151.5-161.8 s calibrated, 2.0%. The reference adds 18-33 s;
 * main's whole kernel calibrated to 1.6% but added 60-107 s, beyond the Lean job's 10 minutes. The reference pins the
 * toolchain's speed too, so `referenceCpuSeconds` is measured again with every toolchain change.
 */
export const calibration = {
  commit: "c1c4eccfc22e01ab586547788985dfadb9d8292e",
  targets: ["Kernel.Proofs.Frame"],
  referenceCpuSeconds: 55.2,
} as const;

/** The environment variable through which the `calibrate` mode's reference CPU seconds reach `lean`, `growth` and `typescript`. */
export const referenceCpuVariable = "KERNEL_BUILD_REFERENCE_CPU";

/**
 * The factor that turns this runner's seconds into reference-runner seconds, read from the reference build's CPU time.
 * The hosted lane must be calibrated; elsewhere (no `/proc` on macOS) timings stay this machine's, and say so.
 */
export function runnerScale(env: Readonly<Record<string, string | undefined>>): { factor: number; findings: string[] } {
  const referenceCpu = Number(env[referenceCpuVariable] ?? "");
  if (Number.isFinite(referenceCpu) && referenceCpu > 0) return { factor: calibration.referenceCpuSeconds / referenceCpu, findings: [] };
  if (env.GITHUB_ACTIONS === "true") return { factor: 1, findings: [`G15: no reference build CPU time in ${referenceCpuVariable}; the hosted lane runs \`calibrate\` first`] };
  return { factor: 1, findings: [] };
}

/** A timing as the guard reads it: on the reference runner when calibrated, with this runner's own seconds beside it. */
function timing(seconds: number, factor: number): string {
  return factor === 1 ? `${seconds.toFixed(1)} s` : `${(seconds * factor).toFixed(1)} s on the reference runner (${seconds.toFixed(1)} s here)`;
}

export type ModuleTime = Readonly<{ module: string; seconds: number }>;

/** Per-module durations from Lake's `Built <module> (<time>)` lines. */
export function moduleTimes(output: string): ModuleTime[] {
  return [...output.matchAll(/Built (Kernel[\w.]*)(?::\w+)? \((\d+(?:\.\d+)?)(ms|s)\)/gu)].map((match) => ({
    module: match[1] ?? "",
    seconds: Number(match[2]) / (match[3] === "ms" ? 1000 : 1),
  }));
}

/**
 * Guard 15: the findings of one build's wall clock and module times, each scaled by `factor` to the reference runner
 * (`runnerScale`) before it meets its bound. A build that printed no timing fails (guard 23).
 */
export function buildFindings(label: string, seconds: number, limit: number, modules: readonly ModuleTime[], factor = 1): string[] {
  const findings: string[] = [];
  if (seconds * factor > limit) findings.push(`G15 ${label}: ${timing(seconds, factor)}, above the ${limit} s bound`);
  if (modules.length === 0) findings.push(`G23 ${label}: read no module timings from the build output`);
  for (const { module, seconds: moduleSeconds } of modules) {
    if (moduleSeconds * factor > budgetSeconds.singleModule) findings.push(`G15 ${label}: ${module} took ${timing(moduleSeconds, factor)}, above ${budgetSeconds.singleModule} s`);
  }
  return findings;
}

/**
 * The CPU time, in clock ticks, of this process's waited-for children (`cutime` and `cstime`, fields 16 and 17 of
 * `/proc/self/stat`, counted from the command name, which may hold spaces and parentheses); `null` when unreadable.
 */
export function childCpuTicks(stat: string): number | null {
  const fields = stat.slice(stat.lastIndexOf(")") + 2).split(" ");
  const [user, system] = [Number(fields[13]), Number(fields[14])];
  return stat.includes(")") && Number.isFinite(user) && Number.isFinite(system) ? user + system : null;
}

/** The host's steal time, in clock ticks: the eighth value of `/proc/stat`'s `cpu` line; `null` when absent. */
export function stealTicks(stat: string): number | null {
  const line = stat.split("\n").find((candidate) => candidate.startsWith("cpu "));
  const steal = Number(line?.trim().split(/\s+/u)[8]);
  return Number.isFinite(steal) ? steal : null;
}

/** Linux reports `/proc` times in USER_HZ, 100 per second on every architecture the hosted lane runs. */
const ticksPerSecond = 100;

function procTicks(): { cpu: number | null; steal: number | null } {
  const read = (file: string): string => { try { return readFileSync(file, "utf8"); } catch { return ""; } };
  return { cpu: childCpuTicks(read("/proc/self/stat")), steal: stealTicks(read("/proc/stat")) };
}

/**
 * A Lean command's wall time, and on Linux its CPU time and the host's steal time over it: identical code built in
 * 162.5-179.7 s on one hosted CPU model (2026-11-30), so each timing says whether its build or its host took the time.
 */
type Lean = (args: readonly string[]) => { status: number; output: string; seconds: number; cpuSeconds: number | null; stealSeconds: number | null };

function leanIn(directory: string): Lean {
  return (args) => {
    const [started, before] = [performance.now(), procTicks()];
    const result = spawnSync("./scripts/lake.sh", [...args], { cwd: directory, encoding: "utf8", maxBuffer: 256 * 1024 * 1024 });
    const after = procTicks();
    const delta = (from: number | null, to: number | null): number | null => from === null || to === null ? null : (to - from) / ticksPerSecond;
    return {
      status: result.status ?? 1, output: `${result.stdout}${result.stderr}`, seconds: (performance.now() - started) / 1000,
      cpuSeconds: delta(before.cpu, after.cpu), stealSeconds: delta(before.steal, after.steal),
    };
  };
}

function clone(): string {
  const directory = mkdtempSync(path.join(tmpdir(), "kernel-build-budget-"));
  const result = spawnSync("git", ["clone", "--quiet", "--no-hardlinks", repositoryRoot, directory], { encoding: "utf8" });
  if (result.status !== 0) throw new Error(`clone failed: ${result.stderr}`);
  return directory;
}

function leanFiles(directory: string): string[] {
  return readdirSync(directory, { withFileTypes: true, recursive: true })
    .filter((entry) => entry.isFile() && entry.name.endsWith(".lean"))
    .map((entry) => path.join(entry.parentPath, entry.name));
}

/** The largest feature or admission source, the module whose edits are the slowest to re-elaborate. */
export function worstModule(directory: string): string {
  const candidates = ["Feature", "Admission"].flatMap((layer) => leanFiles(path.join(directory, "Kernel", layer)));
  if (candidates.length === 0) throw new Error("G23: no feature or admission module to edit");
  const size = (file: string): number => readFileSync(file, "utf8").split("\n").filter((line) => line.trim() !== "").length;
  return candidates.reduce((best, file) => (size(file) > size(best) ? file : best));
}

function edited(file: string, addition: string, action: () => void): void {
  const original = readFileSync(file, "utf8");
  writeFileSync(file, `${original}\n${addition}\n`);
  try {
    action();
  } finally {
    writeFileSync(file, original);
  }
}

const kernelTargets = ["build", "Kernel", "kernelRun"] as const;
// A private declaration leaves the module's public interface unchanged, so only that module rebuilds.
const bodyEdit = "private def kernelBudgetProbeBody : Nat := 1";
const interfaceEdit = "def kernelBudgetProbeInterface : Nat := 1";

function measureEdits(lean: Lean, directory: string, label: string, factor: number): string[] {
  const file = worstModule(directory);
  const findings: string[] = [];
  for (const [kind, addition] of [["body", bodyEdit], ["interface", interfaceEdit]] as const) {
    edited(file, addition, () => {
      const build = lean(kernelTargets);
      if (build.status !== 0) findings.push(`G15 ${label}: ${kind} edit of ${path.basename(file)} failed to build\n${build.output}`);
      console.log(`${label} ${kind} edit of ${path.relative(directory, file)}: ${timing(build.seconds, factor)}`);
      findings.push(...buildFindings(`${label} ${kind} edit`, build.seconds, budgetSeconds.edit, moduleTimes(build.output), factor));
    });
  }
  return findings;
}

/**
 * Guard 22: the findings of the copies' build on top of the built single kernel, its seconds per copy scaled by
 * `factor` to the reference runner, and each copied module held to guard 15's module bound. A build that printed no
 * timing fails (guard 23).
 */
export function copyFindings(seconds: number, copies: number, modules: readonly ModuleTime[], factor = 1): string[] {
  const perCopy = seconds / copies;
  const findings = perCopy * factor > budgetSeconds.featureCopy
    ? [`G22 fourfold kernel: each of the ${copies} copies built in ${timing(perCopy, factor)}, above the ${budgetSeconds.featureCopy} s bound`]
    : [];
  return [...findings, ...buildFindings("fourfold kernel copies build", seconds, Number.POSITIVE_INFINITY, modules, factor)];
}

/** The clean build's findings; its wall clock meets the bound here only when no record target defers it to the run. */
function cleanBuild(lean: Lean, label: string, bound: number, factor: number): string[] {
  const build = lean(kernelTargets);
  const host = build.cpuSeconds === null ? "" : `, CPU ${build.cpuSeconds.toFixed(1)} s, host steal ${build.stealSeconds?.toFixed(1) ?? "unknown"} s`;
  console.log(`${label} clean build: ${timing(build.seconds, factor)}, ${moduleTimes(build.output).length} modules${host}`);
  if (build.status !== 0) return [`G15 ${label}: clean build failed\n${build.output}`];
  const deferred = recordCleanBuild(build.seconds * factor);
  return buildFindings(`${label} clean build`, build.seconds, deferred ? Number.POSITIVE_INFINITY : bound, moduleTimes(build.output), factor);
}

/** `bound <seconds>...`: the run's calibrated clean builds against the open stage's bound. */
function boundRun(): string[] {
  const readings = process.argv.slice(3).map(Number);
  console.log(`kernel clean build readings: ${process.argv.slice(3).join(", ") || "none"}; bound ${cleanBuildBound()} s`);
  return cleanBoundFindings(readings);
}

/** Guard 23: the dispatch scan rejects a match on a guarded type in a module that does not own it, a `Laws` module
 * matching another family's type included, and a hand-written match in the `Laws` module of the type's defining
 * module, whose exemption covers only the lemmas the compiler generates there, and a guarded type matched inside an
 * `Option` outside its owner; it accepts one in a codec submodule. A `Laws.Admission.<F>` module matches exactly what
 * its `Admission.<F>` module may: the scan accepts `Laws.Admission.Subscriptions` matching `Trigger` and rejects it
 * matching `ScopeKind`, and rejects `Laws.Admission.Profile` matching `Trigger`. It rejects a catch-all nested over a
 * guarded type in its owner and over the unowned `Value`, and accepts an exhaustive `Value` match in any module. Its guard 9 part
 * rejects a nested and a mutual inductive in an IL module, the OD2 (4) mark on a type other than `Value` with a field
 * nesting outside the admitted arms, and `Value` once its mark is gone, which it reads from the source, so that seed
 * needs no rebuild. */
function proveDispatchScan(lean: Lean, directory: string): string[] {
  const file = path.join(directory, "Kernel", "Feature", "Data.lean");
  // Fully qualified: the seed lands outside the module's namespace, where an unqualified `Element` auto-binds.
  const seeded = "def seededDispatchViolation : Kernel.Element → Nat\n  | .activity .. => 1\n  | _ => 0\n" +
    // `Value` has no owner, so any module may match it, but never with a catch-all, a nested one included.
    "def seededValueMatch : Kernel.Value → Nat\n  | .null _ => 0\n  | .bool _ | .int _ _ | .decimal _ _ | .double _ | .date _ | .string _ | .stringList _ | .list _ | .map _ => 1\n" +
    "def seededValueCatchAll : Option Kernel.Value → Nat\n  | some (.string _) => 1\n  | _ => 0\n" +
    // `Kernel.Feature.Data` owns `JuelUnary`, so only the catch-all nested inside the `Option` is a violation.
    "def seededGuardedCatchAll : Option Kernel.JuelUnary → Nat\n  | some .not => 1\n  | _ => 0\n" +
    // Exhaustive, so its only violation is matching `ScopeKind`, which `Kernel.Feature.Scopes` owns, below the top level.
    "def seededNestedDispatchViolation : Option Kernel.ScopeKind → Nat\n  | some .embedded => 1\n  | some (.transaction _) => 2\n" +
    "  | some (.eventSubProcess _ _) => 3\n  | none => 0";
  // A `Laws` module matches only its own family's guarded types: Flow's laws may match `GatewayKind`, never `ScopeKind`.
  const lawsFile = path.join(directory, "Kernel", "Laws", "Flow.lean");
  const seededLaws = "def seededLawsDispatchViolation : Kernel.ScopeKind → Nat\n  | .embedded => 1\n  | .transaction _ => 2\n  | .eventSubProcess _ _ => 3";
  // The IL defines `ScopeKind`, yet its `Laws` module may not match it by hand.
  const ilLawsFile = path.join(directory, "Kernel", "Laws", "IL.lean");
  const seededIlLaws = "def seededIlLawsDispatchViolation : Kernel.ScopeKind → Nat\n  | .embedded => 1\n  | .transaction _ => 2\n  | .eventSubProcess _ _ => 3";
  // `Laws.Admission.Subscriptions` may match `Trigger`, which `Admission.Subscriptions` owns, and nothing else.
  const admissionLawsFile = path.join(directory, "Kernel", "Laws", "Admission", "Subscriptions.lean");
  const seededAdmissionLaws = "def seededAdmissionLawsOwnMatch : Kernel.Trigger → Nat\n  | .timer _ => 1\n  | .message _ => 2\n" +
    "  | .signal _ => 3\n  | .condition _ => 4\n  | .error _ => 5\n  | .escalation _ => 6\n  | .compensation => 7\n" +
    "  | .cancel => 8\n  | .unlisted _ => 9\n" +
    "def seededAdmissionLawsDispatchViolation : Kernel.ScopeKind → Nat\n  | .embedded => 1\n  | .transaction _ => 2\n" +
    "  | .eventSubProcess _ _ => 3";
  // `Admission.Profile` owns no guarded type, so its `Laws.Admission` module may not match `Trigger` either.
  const profileLawsFile = path.join(directory, "Kernel", "Laws", "Admission", "Profile.lean");
  const seededProfileLaws = "def seededForeignAdmissionLawsMatch : Kernel.Trigger → Nat\n  | .timer _ => 1\n  | .message _ => 2\n" +
    "  | .signal _ => 3\n  | .condition _ => 4\n  | .error _ => 5\n  | .escalation _ => 6\n  | .compensation => 7\n" +
    "  | .cancel => 8\n  | .unlisted _ => 9";
  // Every codec module may match a guarded type, `Kernel.IL.Codec`'s submodules included.
  const codecFile = path.join(directory, "Kernel", "IL", "Codec", "Decision.lean");
  const seededCodec = "def seededCodecSubmoduleMatch : Kernel.ScopeKind → Nat\n  | .embedded => 1\n  | .transaction _ => 2\n  | .eventSubProcess _ _ => 3";
  // Guard 9's nesting rule covers every IL module, a codec's included: a nested, a marked non-`Value` and a mutual type.
  const seededNesting = [
    "inductive SeededNestedTree where\n  | leaf\n  | node (children : List SeededNestedTree)",
    "-- guard-exception(9): OD2 (4) seeded on a type the owner did not admit",
    "inductive SeededMarkedValue where\n  | list (items : List SeededMarkedValue)\n  | wrapped (inner : Option SeededMarkedValue)",
    "mutual\ninductive SeededEven where\n  | zero\n  | next (odd : SeededOdd)\ninductive SeededOdd where\n  | next (even : SeededEven)\nend",
  ].join("\n");
  const valueFile = path.join(directory, "Kernel", "IL", "Types", "Expression.lean");
  let findings: string[] = [];
  edited(file, seeded, () => edited(lawsFile, seededLaws, () => edited(ilLawsFile, seededIlLaws, () => edited(admissionLawsFile, seededAdmissionLaws, () =>
    edited(profileLawsFile, seededProfileLaws, () => edited(codecFile, `${seededCodec}\n${seededNesting}`, () => {
    const build = lean(kernelTargets);
    if (build.status !== 0) {
      findings = [`G23: the seeded dispatch violation did not compile\n${build.output}`];
      return;
    }
    const scan = lean(["run", "scripts/kernel-dispatch.lean"]);
    if (scan.status === 0 || !scan.output.includes("Kernel.Element")) findings = [`G23: kernel-dispatch.lean did not reject the seeded violation\n${scan.output}`];
    if (!/Kernel\.Laws\.Flow \S+: matches guarded Kernel\.ScopeKind/u.test(scan.output)) {
      findings.push(`G23: kernel-dispatch.lean did not reject the seeded Laws violation\n${scan.output}`);
    }
    if (!/Kernel\.Laws\.IL \S+: matches guarded Kernel\.ScopeKind/u.test(scan.output)) {
      findings.push(`G23: kernel-dispatch.lean did not reject the seeded IL Laws violation\n${scan.output}`);
    }
    if (!/seededValueCatchAll: catch-all alternative over Kernel\.Value/u.test(scan.output)) {
      findings.push(`G23: kernel-dispatch.lean did not reject the seeded nested catch-all over Value\n${scan.output}`);
    }
    if (!/seededNestedDispatchViolation: matches guarded Kernel\.ScopeKind outside its owner/u.test(scan.output)) {
      findings.push(`G23: kernel-dispatch.lean did not reject a guarded type matched inside an Option outside its owner\n${scan.output}`);
    }
    if (!/seededGuardedCatchAll: catch-all alternative over guarded Kernel\.JuelUnary/u.test(scan.output)) {
      findings.push(`G23: kernel-dispatch.lean did not reject the seeded nested catch-all over a guarded type\n${scan.output}`);
    }
    if (scan.output.includes("seededValueMatch")) {
      findings.push(`G23: kernel-dispatch.lean rejected an exhaustive match on the unowned Value\n${scan.output}`);
    }
    if (!/Kernel\.Laws\.Admission\.Subscriptions \S+: matches guarded Kernel\.ScopeKind/u.test(scan.output)) {
      findings.push(`G23: kernel-dispatch.lean did not reject a Laws.Admission module matching another family's type\n${scan.output}`);
    }
    if (!/Kernel\.Laws\.Admission\.Profile \S+: matches guarded Kernel\.Trigger/u.test(scan.output)) {
      findings.push(`G23: kernel-dispatch.lean did not reject a Laws.Admission module matching a type its admission module may not\n${scan.output}`);
    }
    if (scan.output.includes("seededAdmissionLawsOwnMatch")) {
      findings.push(`G23: kernel-dispatch.lean rejected a Laws.Admission module matching its admission module's type\n${scan.output}`);
    }
    if (scan.output.includes("seededCodecSubmoduleMatch")) {
      findings.push(`G23: kernel-dispatch.lean rejected a match in a codec submodule\n${scan.output}`);
    }
    for (const expected of [/SeededNestedTree: is a nested inductive/u, /SeededMarkedValue: carries the guard-exception\(9\): OD2 \(4\) mark/u,
      /SeededMarkedValue: SeededMarkedValue\.wrapped nests it through Option/u, /SeededEven: is a mutual inductive/u]) {
      if (!expected.test(scan.output)) findings.push(`G23: kernel-dispatch.lean did not report ${expected.source}\n${scan.output}`);
    }
    if (scan.output.includes("SeededMarkedValue.list")) {
      findings.push(`G23: kernel-dispatch.lean rejected a marked type's admitted list arm\n${scan.output}`);
    }
    // The mark is read from the source at scan time, so editing it needs no rebuild.
    const valueSource = readFileSync(valueFile, "utf8");
    try {
      writeFileSync(valueFile, valueSource.replace("guard-exception(9): OD2 (4)", "guard-exception(9): seeded removal"));
      const unmarked = lean(["run", "scripts/kernel-dispatch.lean"]);
      if (!/Kernel\.Value: is a nested inductive/u.test(unmarked.output)) {
        findings.push(`G23: kernel-dispatch.lean admitted Value without its OD2 (4) mark\n${unmarked.output}`);
      }
    } finally {
      writeFileSync(valueFile, valueSource);
    }
  }))))));
  return findings;
}

/**
 * The machine a measurement ran on: hosted runners of one image vary in speed (Verify 46372615079 breached the fourfold
 * bound on Lean identical to a green run, 2026-11-30), so each timing names its CPU, `nproc`'s count and starting load.
 */
export function buildHost(): { cpuModel: string; cpus: number; nproc: number; loadAverage: number[] } {
  const processors = cpus();
  return { cpuModel: processors[0]?.model.trim() ?? "", cpus: processors.length, nproc: availableParallelism(), loadAverage: loadavg() };
}

function identify(lean: Lean, directory: string): void {
  const manifest = JSON.parse(readFileSync(path.join(directory, "package.json"), "utf8")) as { config?: { leanBuildThreads?: string } };
  const commit = spawnSync("git", ["rev-parse", "HEAD"], { cwd: directory, encoding: "utf8" }).stdout.trim();
  const toolchain = lean(["env", "lean", "--version"]).output.trim();
  console.log(JSON.stringify({ commit, toolchain, leanBuildThreads: manifest.config?.leanBuildThreads ?? null, host: buildHost() }));
}

function inClone(body: (lean: Lean, directory: string) => string[]): string[] {
  const directory = clone();
  try {
    const lean = leanIn(directory);
    identify(lean, directory);
    return body(lean, directory);
  } finally {
    rmSync(directory, { recursive: true, force: true });
  }
}

/**
 * Build the calibration reference (`calibration`) in a fresh clone and print its CPU seconds alone on stdout, which
 * `verify.sh` hands to the timed mode its lane runs, `lean`, `growth` or `typescript` (`referenceCpuVariable`). Without
 * `/proc` it prints nothing; `runnerScale` then fails the hosted lane and leaves a local run uncalibrated.
 */
function calibrate(): string[] {
  const directory = clone();
  try {
    const checkout = spawnSync("git", ["checkout", "--quiet", calibration.commit], { cwd: directory, encoding: "utf8" });
    if (checkout.status !== 0) return [`G15 calibration: cannot check out ${calibration.commit}\n${checkout.stderr}`];
    const build = leanIn(directory)(["build", ...calibration.targets]);
    console.error(`calibration reference ${calibration.targets.join(" ")} at ${calibration.commit.slice(0, 9)}: ${build.seconds.toFixed(1)} s, CPU ${build.cpuSeconds?.toFixed(1) ?? "unknown"} s, host steal ${build.stealSeconds?.toFixed(1) ?? "unknown"} s`);
    if (build.status !== 0) return [`G15 calibration: the reference build failed\n${build.output}`];
    if (build.cpuSeconds !== null && build.cpuSeconds > 0) console.log(build.cpuSeconds.toFixed(2));
    return [];
  } finally {
    rmSync(directory, { recursive: true, force: true });
  }
}

function measureLean(): string[] {
  console.log(reportLines(loadTree(), branchCommits()).join("\n"));
  const scale = runnerScale(process.env);
  return [...scale.findings, ...inClone((lean, directory) => {
    const findings = [...cleanBuild(lean, "kernel", cleanBuildBound(), scale.factor), ...measureEdits(lean, directory, "kernel", scale.factor)];
    return [...findings, ...proveDispatchScan(lean, directory)];
  })];
}

/** Copy every module of a layer `count` times under renamed module and namespace paths; returns the new module names. */
export function inflateLayer(kernelDirectory: string, layer: string, copies: readonly number[]): string[] {
  const base = path.join(kernelDirectory, layer);
  const files = leanFiles(base);
  const prefix = `Kernel.${layer}.`;
  const moduleOf = (file: string): readonly string[] => path.relative(base, file).slice(0, -".lean".length).split(path.sep);
  const created: string[] = [];
  for (const copy of copies) {
    const rename = (segments: readonly string[]): readonly string[] => [`${segments[0] ?? ""}Copy${copy}`, ...segments.slice(1)];
    for (const file of files) {
      let text = readFileSync(file, "utf8");
      for (const other of files) {
        const original = moduleOf(other);
        text = text.replace(new RegExp(`${(prefix + original.join(".")).replace(/\./gu, "\\.")}\\b`, "gu"), prefix + rename(original).join("."));
      }
      const target = path.join(base, `${rename(moduleOf(file)).join(path.sep)}.lean`);
      mkdirSync(path.dirname(target), { recursive: true });
      writeFileSync(target, text);
      created.push(prefix + rename(moduleOf(file)).join("."));
    }
  }
  return created;
}

function growthProbe(): string[] {
  const scale = runnerScale(process.env);
  return [...scale.findings, ...inClone((lean, directory) => {
    // The copies build on top of the built single kernel, so their build holds only their own cost: two clean builds,
    // subtracted, read it from 3.5 s to 12.1 s per copy on one machine and commit (2026-12-02), and a second clean build
    // would not fit the job's 10 minutes.
    const single = cleanBuild(lean, "kernel", cleanBuildBound(), scale.factor);
    if (single.some((finding) => finding.startsWith("G15 kernel: clean build failed"))) return single;
    const copies = [2, 3, 4];
    const kernel = path.join(directory, "Kernel");
    const created = ["Feature", "Admission"].flatMap((layer) => inflateLayer(kernel, layer, copies));
    if (created.length === 0) return [...single, "G23: the growth probe copied no feature or admission module"];
    const rootFile = path.join(directory, "Kernel.lean");
    const root = readFileSync(rootFile, "utf8");
    writeFileSync(rootFile, root.replace("module\n", `module\n\n${created.map((module) => `public import ${module}`).join("\n")}`));
    const build = lean(kernelTargets);
    console.log(`fourfold kernel copies build: ${timing(build.seconds, scale.factor)}, ${timing(build.seconds / copies.length, scale.factor)} per copy, ${moduleTimes(build.output).length} modules`);
    if (build.status !== 0) return [...single, `G22 fourfold kernel: the copies' build failed\n${build.output}`];
    return [...single, ...copyFindings(build.seconds, copies.length, moduleTimes(build.output), scale.factor), ...measureEdits(lean, directory, "fourfold kernel", scale.factor)];
  })];
}

/** Guard 15 on a TypeScript timing: its wall clock scaled by `factor` to the reference runner, as `buildFindings` does. */
export function typeScriptFindings(label: string, seconds: number, limit: number, factor = 1): string[] {
  return seconds * factor > limit ? [`G15 ${label}: ${timing(seconds, factor)}, above the ${limit} s bound`] : [];
}

/**
 * Guard 15's timed kernel test groups, by file suffix under `packages/kernel/test`: the routine suite, and the capacity
 * witnesses, each running a kernel capacity bound such as `Step.closureBound` to its end, so their cost follows the
 * bound and not the suite (owner decision 2026-12-09, when two cascade-bound witnesses took about 17 s of the suite's
 * 60.8 s on the reference runner, Verify run 48352734923).
 */
export const kernelTestGroups = [
  { label: "kernel tests", suffix: ".test.ts", limit: budgetSeconds.tests },
  { label: "kernel capacity tests", suffix: ".capacity-test.ts", limit: budgetSeconds.capacityTests },
] as const;

/** Guard 15: every file of `files` named as a test is in exactly one timed group, and every group has a file (guard 23). */
export function kernelTestGroupFindings(files: readonly string[]): string[] {
  const tests = files.filter((file) => file.endsWith("test.ts"));
  const findings = tests.flatMap((file) => {
    const groups = kernelTestGroups.filter(({ suffix }) => file.endsWith(suffix)).length;
    return groups === 1 ? [] : [`G15 packages/kernel/test/${file}: in ${String(groups)} timed test groups, not 1`];
  });
  for (const { label, suffix } of kernelTestGroups) {
    if (!tests.some((file) => file.endsWith(suffix))) findings.push(`G23: no kernel test file is in the ${label} group (*${suffix})`);
  }
  return findings;
}

function measureTypeScript(): string[] {
  const scale = runnerScale(process.env);
  const run = (command: string, args: readonly string[], label: string, limit: number): string[] => {
    const started = performance.now();
    const result = spawnSync(command, [...args], { cwd: repositoryRoot, encoding: "utf8", maxBuffer: 256 * 1024 * 1024 });
    const seconds = (performance.now() - started) / 1000;
    console.log(`${label}: ${timing(seconds, scale.factor)}`);
    if (result.status !== 0) return [`G15 ${label} failed\n${result.stdout}${result.stderr}`];
    return typeScriptFindings(label, seconds, limit, scale.factor);
  };
  return [
    ...scale.findings,
    ...run("./node_modules/.bin/tsc", ["-p", "packages/kernel/tsconfig.json", "--noEmit"], "kernel type check", budgetSeconds.typeCheck),
    ...kernelTestGroupFindings(readdirSync(path.join(repositoryRoot, "packages/kernel/test"))),
    // Node expands the glob itself; a file list here would be a census guard 14 forbids.
    ...kernelTestGroups.flatMap(({ label, suffix, limit }) =>
      run("node", ["--import", "./scripts/deep-assert-budget.ts", "--test", "--test-concurrency=1", `packages/kernel/test/*${suffix}`], label, limit)),
  ];
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const modes: Readonly<Record<string, () => string[]>> = { calibrate, lean: measureLean, growth: growthProbe, bound: boundRun, typescript: measureTypeScript };
  const mode = modes[process.argv[2] ?? ""];
  if (mode === undefined) {
    console.error("usage: node scripts/kernel-build-budget.ts calibrate|lean|growth|bound <seconds>...|typescript");
    process.exit(2);
  }
  const findings = mode();
  for (const line of findings) console.error(line);
  process.exitCode = findings.length === 0 ? 0 : 1;
}
