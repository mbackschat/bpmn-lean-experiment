/**
 * The measured half of guard 15 and the growth probe of guard 22
 * (docs/kernel/ARCHITECTURE-SPEC.md#guardrails-against-degradation), for the hosted lanes.
 *
 * `clean` builds a fresh clone of HEAD and records its clean executable build as one reading of the run's mean
 * (`cleanBoundFindings`), or, with no record target, holds it to the open stage's bound (`cleanBuildBound`).
 * `increments` measures what builds on a built kernel, in a clone of HEAD given this checkout's built `.lake`: a body or
 * interface edit of the largest feature or admission module to 30 seconds; then it copies every feature and admission
 * module three times under renamed namespaces and holds the copies' build to a bound per 1,000 copied lines
 * (`budgetSeconds.featureThousandLines`) and the fourfold kernel to the same edit bounds: build cost that grows with the features
 * fails here, while the code is still small.
 * Every Lean build holds any single module to 30 seconds, and every time bound warns within `failingOverrun` times its
 * value and blocks past it.
 * `typescript` needs `node_modules`, which the hosted Lean lane does not install, so the runtime lane runs it.
 * `calibrate` builds a pinned reference and prints its CPU seconds, so `clean`, `increments` and `typescript` hold their
 * timings to the bounds in seconds on the reference runner (`calibration`): hosted runners of one image differ in speed by
 * up to 1.7x.
 *
 * Scope: reads the repository and its `.lake`, and writes only inside temporary clones, each removed on exit; never a
 * repository file. Effect: none on the working tree. Bounds change only by owner decision.
 */
import { spawnSync } from "node:child_process";
import { appendFileSync, existsSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { availableParallelism, cpus, loadavg, tmpdir } from "node:os";
import path from "node:path";
import { performance } from "node:perf_hooks";
import { fileURLToPath } from "node:url";

import { loadTree, repositoryRoot } from "./kernel-guard-scan.ts";
import { branchCommits, reportLines } from "./kernel-guard-report.ts";

/**
 * Guard 15's fixed bounds, and guard 22's bound on the build of 1,000 lines of a feature copy (`featureThousandLines`),
 * which the owner set on 2026-12-26 in place of 15 s for a whole copy (2026-12-02). A whole copy's cost rises with every
 * feature however well it is built: the copied lines grew by 62% from 2 to 26 December and the copy from 10.1 s to 14.9 s,
 * while 1,000 lines fell from 1.24 s to 1.03-1.20 s (45 hosted readings, 22 to 26 December). The bound sits above those
 * readings and still catches a cost per line that rises with the features. The clean build's bound is the open stage's
 * (`cleanBuildBound`).
 */
export const budgetSeconds = { featureThousandLines: 1.3, edit: 30, singleModule: 30, typeCheck: 10, tests: 60, capacityTests: 30 } as const;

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
 * A time bound blocks only past `failingOverrun` times its value (owner, 2026-12-12): a build or test a few percent over
 * its budget is a missed budget whose root cause is resolved, not a broken build, so within that band its finding is a
 * `Warning`, which the lane prints as a GitHub annotation and passes; every other finding blocks.
 */
export const failingOverrun = 1.5;

/** The annotation title of every time-budget warning, which `scripts/time-budget-warnings.ts` reads back. */
export const timeBudgetTitle = "time budget";

export type Warning = Readonly<{ warning: string }>;
export type Finding = string | Warning;

/** The finding `text` of `seconds` against `bound`: none within it, a warning up to `failingOverrun` times it, else blocking. */
export function overrun(text: string, seconds: number, bound: number): Finding[] {
  if (!(seconds > bound)) return [];
  return seconds > bound * failingOverrun ? [text] : [{ warning: text }];
}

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
  {
    stage: "C", approved: "2026-12-19", baselineRun: 48896973004, baselineSeconds: 245, budgetSeconds: 55,
    note: "the owner raised the budget to 55 s (O-C-2, 2026-12-19): at 091b75863 the hosted mean read 285.5 s (Verify 50408177858) after 31,123 net Lean lines since bfd0b8a04, about 1.3 s per 1,000 lines, inside K5a's rate, with a 57 s longest chain in about 400 s of local module time and no module above 13 s, so the overrun is the stage's volume and restructuring recovers under 5%; the 55 s covers that reading plus 8-22 s for the stage's remaining rows at 1.3-2.2 s per 1,000 lines. Before that, the owner set K5b's bound plus 15 s (O-C-1), the baseline at K5b's bound as K5b's row took K5a's: stage C's shapes, charged to K5b's row, read 247.3 and 245.6 s at bfd0b8a04 (this row's run), about 15 s over 2,202 net Lean lines since K5b's baseline, near 7 s per 1,000 lines against K5a's 1.5-2.2 s within the noise of a mean of two readings, with no module above the 30 s bound and the build bound by its total module time rather than its longest chain (a local profile read a 90 s chain in 675 s), so no restructuring recovers it; a spike on what the slowest proofs shed reprices this row",
  },
];

/** The clean-build bound of the open stage of `budgets`: its baseline plus its budget, in reference-runner seconds. */
export function cleanBuildBound(budgets: readonly StageBudget[] = stageBudgets): number {
  const open = budgets.at(-1);
  if (open === undefined) throw new Error("G15: the stage budget table names no stage");
  return Math.round((open.baselineSeconds + open.budgetSeconds) * 10) / 10;
}

/**
 * Guard 15's clean-build bound over one Verify run: the mean of its calibrated clean builds (one from each of the two
 * clean-build jobs), since one reading carries its reference build's noise. Verify run 47531521624 read one commit at
 * 201.7 s and 185.3 s, with the same build CPU as the run before; eight readings of one kernel shape spread 182-202 s
 * (2026-12-05). The bound and its noise allowance are unchanged.
 */
export function cleanBoundFindings(readings: readonly number[], bound: number = cleanBuildBound()): Finding[] {
  if (readings.length === 0) return ["G23 kernel clean build: no calibrated reading reached the bound"];
  if (!readings.every(Number.isFinite)) return ["G23 kernel clean build: a reading is not a finite number of seconds"];
  const mean = readings.reduce((sum, reading) => sum + reading, 0) / readings.length;
  return overrun(`G15 kernel clean build: the mean of ${readings.length} calibrated readings, ${mean.toFixed(1)} s, is above the ${bound} s bound`, mean, bound);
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

/** The environment variable through which the `calibrate` mode's reference CPU seconds reach `clean`, `increments` and `typescript`. */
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
export function buildFindings(label: string, seconds: number, limit: number, modules: readonly ModuleTime[], factor = 1): Finding[] {
  const findings: Finding[] = [...overrun(`G15 ${label}: ${timing(seconds, factor)}, above the ${limit} s bound`, seconds * factor, limit)];
  if (modules.length === 0) findings.push(`G23 ${label}: read no module timings from the build output`);
  for (const { module, seconds: moduleSeconds } of modules) {
    findings.push(...overrun(`G15 ${label}: ${module} took ${timing(moduleSeconds, factor)}, above ${budgetSeconds.singleModule} s`, moduleSeconds * factor, budgetSeconds.singleModule));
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
export type Lean = (args: readonly string[]) => { status: number; output: string; seconds: number; cpuSeconds: number | null; stealSeconds: number | null };

export function leanIn(directory: string): Lean {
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

export function clone(): string {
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

/** The layers guard 22's probe copies: the ones every feature adds to. */
const copiedLayers = ["Feature", "Admission"] as const;

/** The lines, blank ones included, of the modules one copy of `kernelDirectory`'s feature and admission layers holds. */
export function copiedLines(kernelDirectory: string): number {
  return copiedLayers
    .flatMap((layer) => leanFiles(path.join(kernelDirectory, layer)))
    .reduce((lines, file) => lines + (readFileSync(file, "utf8").match(/\n/gu)?.length ?? 0), 0);
}

/** The largest feature or admission source, the module whose edits are the slowest to re-elaborate. */
export function worstModule(directory: string): string {
  const candidates = copiedLayers.flatMap((layer) => leanFiles(path.join(directory, "Kernel", layer)));
  if (candidates.length === 0) throw new Error("G23: no feature or admission module to edit");
  const size = (file: string): number => readFileSync(file, "utf8").split("\n").filter((line) => line.trim() !== "").length;
  return candidates.reduce((best, file) => (size(file) > size(best) ? file : best));
}

export function edited(file: string, addition: string, action: () => void): void {
  const original = readFileSync(file, "utf8");
  writeFileSync(file, `${original}\n${addition}\n`);
  try {
    action();
  } finally {
    writeFileSync(file, original);
  }
}

export const kernelTargets = ["build", "Kernel", "kernelRun"] as const;
// A private declaration leaves the module's public interface unchanged, so only that module rebuilds.
const bodyEdit = "private def kernelBudgetProbeBody : Nat := 1";
const interfaceEdit = "def kernelBudgetProbeInterface : Nat := 1";

function measureEdits(lean: Lean, directory: string, label: string, factor: number): Finding[] {
  const file = worstModule(directory);
  const findings: Finding[] = [];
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
 * Guard 22: the findings of the copies' build on top of the built single kernel, its seconds per 1,000 of the `lines` one
 * copy holds scaled by `factor` to the reference runner, and each copied module held to guard 15's module bound. A build
 * that printed no timing, or copies without a line, fail (guard 23).
 */
export function copyFindings(seconds: number, copies: number, lines: number, modules: readonly ModuleTime[], factor = 1): Finding[] {
  if (lines === 0) return ["G23: the growth probe counted no feature or admission line"];
  const perCopy = seconds / copies;
  const perThousandLines = perCopy * factor * 1000 / lines;
  const findings = overrun(`G22 fourfold kernel: each of the ${copies} copies built in ${timing(perCopy, factor)}, ${perThousandLines.toFixed(2)} s per 1,000 of its ${lines} lines, above the ${budgetSeconds.featureThousandLines} s bound`,
    perThousandLines, budgetSeconds.featureThousandLines);
  return [...findings, ...buildFindings("fourfold kernel copies build", seconds, Number.POSITIVE_INFINITY, modules, factor)];
}

/** The clean build's findings; its wall clock meets the bound here only when no record target defers it to the run. */
function cleanBuild(lean: Lean, label: string, bound: number, factor: number): Finding[] {
  const build = lean(kernelTargets);
  const host = build.cpuSeconds === null ? "" : `, CPU ${build.cpuSeconds.toFixed(1)} s, host steal ${build.stealSeconds?.toFixed(1) ?? "unknown"} s`;
  console.log(`${label} clean build: ${timing(build.seconds, factor)}, ${moduleTimes(build.output).length} modules${host}`);
  for (const { module, seconds } of moduleTimes(build.output)) console.log(`MODULE ${seconds} ${module}`);
  if (build.status !== 0) return [`G15 ${label}: clean build failed\n${build.output}`];
  const deferred = recordCleanBuild(build.seconds * factor);
  return buildFindings(`${label} clean build`, build.seconds, deferred ? Number.POSITIVE_INFINITY : bound, moduleTimes(build.output), factor);
}

/** The targets a Lake build ran rather than replayed: Lake prints a job it ran as `Built`, and a replayed one never so. */
export function builtTargets(output: string): string[] {
  return [...output.matchAll(/\[\d+\/\d+\] Built (\S+)/gu)].map((match) => match[1] ?? "");
}

/**
 * Give `directory`, a clone of HEAD, this checkout's built `.lake` and show it up to date. Lake v4.34.1 decides
 * freshness by a trace hash that mixes content hashes, the toolchain's commit, the platform and the build options, never
 * a path (`BuildTrace.mix` in Lake/Build/Trace.lean mixes hashes only, the paths stay in captions; `-I` and `-L` are
 * untraced `weakArgs` in Lake/Build/Common.lean), so HEAD's tree built elsewhere replays here. A target that builds
 * anyway would charge a base rebuild to the increments' timings, so it fails the probe instead (guard 23).
 */
function adoptBuiltTree(lean: Lean, directory: string): Finding[] {
  const source = path.join(repositoryRoot, ".lake");
  if (!existsSync(source)) return [`G23 increments: no built .lake in the checkout; the Lean library lane builds it first`];
  const target = path.join(directory, ".lake");
  mkdirSync(target, { recursive: true });
  const started = performance.now();
  const copy = spawnSync("cp", ["-a", `${source}/.`, target], { encoding: "utf8" });
  if (copy.status !== 0) return [`G23 increments: copying the built .lake failed\n${copy.stderr}`];
  const copied = (performance.now() - started) / 1000;
  const build = lean(kernelTargets);
  const rebuilt = builtTargets(build.output);
  console.log(`built tree: copied in ${copied.toFixed(1)} s; ${kernelTargets.slice(1).join(" ")} up to date in ${build.seconds.toFixed(1)} s, ${rebuilt.length} targets built`);
  if (build.status !== 0) return [`G23 increments: the built tree failed to build\n${build.output}`];
  if (rebuilt.length > 0) return [`G23 increments: the built tree is not up to date with HEAD, ${rebuilt.length} targets built (${rebuilt.slice(0, 10).join(", ")})`];
  return [];
}

/** `bound <seconds>...`: the run's calibrated clean builds against the open stage's bound. */
function boundRun(): Finding[] {
  const readings = process.argv.slice(3).map(Number);
  console.log(`kernel clean build readings: ${process.argv.slice(3).join(", ") || "none"}; bound ${cleanBuildBound()} s`);
  return cleanBoundFindings(readings);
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

function inClone(body: (lean: Lean, directory: string) => Finding[]): Finding[] {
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
 * `verify.sh` hands to the timed mode its lane runs, `clean`, `increments` or `typescript` (`referenceCpuVariable`). Without
 * `/proc` it prints nothing; `runnerScale` then fails the hosted lane and leaves a local run uncalibrated.
 */
function calibrate(): Finding[] {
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

function measureClean(): Finding[] {
  const scale = runnerScale(process.env);
  return [...scale.findings, ...inClone((lean) => cleanBuild(lean, "kernel", cleanBuildBound(), scale.factor))];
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

/** Guard 22's growth probe on the built single kernel in `directory`: the copies' build, then the fourfold kernel's edits. */
function growthProbe(lean: Lean, directory: string, factor: number): Finding[] {
  const copies = [2, 3, 4];
  const kernel = path.join(directory, "Kernel");
  const lines = copiedLines(kernel);
  const created = copiedLayers.flatMap((layer) => inflateLayer(kernel, layer, copies));
  if (created.length === 0) return ["G23: the growth probe copied no feature or admission module"];
  const rootFile = path.join(directory, "Kernel.lean");
  const root = readFileSync(rootFile, "utf8");
  writeFileSync(rootFile, root.replace("module\n", `module\n\n${created.map((module) => `public import ${module}`).join("\n")}`));
  const build = lean(kernelTargets);
  console.log(`fourfold kernel copies build: ${timing(build.seconds, factor)}, ${timing(build.seconds / copies.length, factor)} per copy of ${lines} lines, ${moduleTimes(build.output).length} modules`);
  if (build.status !== 0) return [`G22 fourfold kernel: the copies' build failed\n${build.output}`];
  return [...copyFindings(build.seconds, copies.length, lines, moduleTimes(build.output), factor), ...measureEdits(lean, directory, "fourfold kernel", factor)];
}

/**
 * `increments`: guard 15's edits of the single kernel and guard 22's growth probe, on the built tree `adoptBuiltTree`
 * shows up to date. The copies build on top of the built single kernel, so their build holds only their own cost: two
 * clean builds, subtracted, read it from 3.5 s to 12.1 s per copy on one machine and commit (2026-12-02).
 */
function measureIncrements(): Finding[] {
  console.log(reportLines(loadTree(), branchCommits()).join("\n"));
  const scale = runnerScale(process.env);
  return [...scale.findings, ...inClone((lean, directory) => {
    const adopted = adoptBuiltTree(lean, directory);
    if (adopted.length > 0) return adopted;
    const single = measureEdits(lean, directory, "kernel", scale.factor);
    // Reverting the interface edit leaves its cone to rebuild; built untimed here, the copies' build never absorbs it.
    const rebuild = lean(kernelTargets);
    console.log(`kernel rebuild after its edits, untimed: ${rebuild.seconds.toFixed(1)} s here`);
    if (rebuild.status !== 0) return [...single, `G15 kernel: the rebuild after its edits failed\n${rebuild.output}`];
    return [...single, ...growthProbe(lean, directory, scale.factor)];
  })];
}

/** Guard 15 on a TypeScript timing: its wall clock scaled by `factor` to the reference runner, as `buildFindings` does. */
export function typeScriptFindings(label: string, seconds: number, limit: number, factor = 1): Finding[] {
  return overrun(`G15 ${label}: ${timing(seconds, factor)}, above the ${limit} s bound`, seconds * factor, limit);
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

function measureTypeScript(): Finding[] {
  const scale = runnerScale(process.env);
  const run = (command: string, args: readonly string[], label: string, limit: number): Finding[] => {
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
    // One process for a group: a process per file loads the kernel again for each, 38 s of the suite's 52 s on 2026-12-17.
    // No kernel test keeps state another file reads; the pairing lane still runs the files in processes of their own.
    ...kernelTestGroups.flatMap(({ label, suffix, limit }) =>
      run("node", ["--import", "./scripts/deep-assert-budget.ts", "--test", "--test-isolation=none", `packages/kernel/test/*${suffix}`], label, limit)),
  ];
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const modes: Readonly<Record<string, () => Finding[]>> = { calibrate, clean: measureClean, increments: measureIncrements, bound: boundRun, typescript: measureTypeScript };
  const mode = modes[process.argv[2] ?? ""];
  if (mode === undefined) {
    console.error("usage: node scripts/kernel-build-budget.ts calibrate|clean|increments|bound <seconds>...|typescript");
    process.exit(2);
  }
  const findings = mode();
  const warnings = findings.flatMap((finding) => typeof finding === "string" ? [] : [finding.warning]);
  const blocking = findings.filter((finding) => typeof finding === "string");
  // A warning is never dropped: the annotation marks the run, and the step summary lists it for the root-cause fix.
  for (const line of warnings) console.log(`::warning title=${timeBudgetTitle}::${line.replaceAll("\n", "%0A")}`);
  if (warnings.length > 0 && process.env.GITHUB_STEP_SUMMARY !== undefined) {
    appendFileSync(process.env.GITHUB_STEP_SUMMARY, warnings.map((line) => `- time budget missed (within ${failingOverrun}x, not blocking): ${line}\n`).join(""));
  }
  for (const line of blocking) console.error(line);
  process.exitCode = blocking.length === 0 ? 0 : 1;
}
