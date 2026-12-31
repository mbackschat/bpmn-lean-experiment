/**
 * The check before a run on GitHub, and the way a run is started (2026-12-31: of 548 runs 92 were red).
 * It works on the committed HEAD of the current checkout's named branch.
 *
 *   hosted-start.ts test <files>      runs at most five test files and records the green ones with their content
 *   hosted-start.ts check [--cured <run>=<sha>[,<sha>][:<reason>]]...
 *   hosted-start.ts start <lanes>     pushes the checked commit and starts each lane once, the compile lane first
 *   hosted-start.ts start --evidence <run id>   delivers the CIB evidence that a green Verify run has replaced
 *   hosted-start.ts start --measure <workflow file>
 *
 * The lanes are showcase (the compile lane), verify, verify-cib, platform, postgresql, ui, walkthrough and dependencies.
 * `check` leaves a receipt for the commit; `start` refuses without one, and starts no other lane before the compile lane
 * is green for that very commit. Receipts and the records of `test` are kept for the computer, not for the checkout, in
 * `bpmn-lean-experiment/` below `$XDG_STATE_HOME`, else below `~/.local/state`. Which lanes have started is asked of
 * GitHub. Nothing is forced, and neither a tag nor `main` is pushed. Compiling is no part of `check`: a build of every
 * project runs only on GitHub.
 *
 * `--measure` takes a measure/*, trial/* or probe/* branch and a workflow that cannot publish, passes it no input, and
 * checks only what the push publishes.
 */
import { spawnSync } from "node:child_process";
import { appendFileSync, existsSync, mkdirSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { homedir } from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

import { requiresProduct1Verification } from "./ci-change-selection.ts";
import { pushFindings } from "./hosted-start-publication.ts";
import {
  GENERATORS, GITHUB_ONLY, NEEDS_A_LANE, RULE_TESTS, UNCHECKED_GENERATORS,
  compiledNeed, hostedWorkflow, isTestFile, ruleProcesses, unprovenTests,
} from "./hosted-start-tests.ts";
import { parsePushPathFilters } from "./pre-push-selection.ts";

const projectRoot = fileURLToPath(new URL("../", import.meta.url));

export const COMPILE_LANE = "showcase";
export const COMPILE_JOB = "showcase type compatibility";
export const COMPILE_STEP = "Compile every TypeScript project and check the lane policy";
const RUN_FIELDS = "databaseId,workflowName,headSha,headBranch,status,conclusion,event,createdAt";
/** A cancelled run says nothing: a newer push of its branch cancels it. */
const NOT_RED = new Set(["success", "skipped", "neutral", "cancelled"]);

export type Lane = Readonly<{ workflow: string; inputs: readonly string[] }>;
export const LANES: ReadonlyMap<string, Lane> = new Map([
  [COMPILE_LANE, { workflow: "showcase-quality.yml", inputs: [] }],
  ["verify", { workflow: "verify.yml", inputs: [] }],
  ["verify-cib", { workflow: "verify.yml", inputs: ["replace_cib_evidence=true"] }],
  ["platform", { workflow: "platform-quality.yml", inputs: [] }],
  ["postgresql", { workflow: "platform-postgresql-quality.yml", inputs: [] }],
  ["ui", { workflow: "ui-quality.yml", inputs: ["release_acceptance=true"] }],
  ["walkthrough", { workflow: "evaluation-distribution.yml", inputs: ["refresh_walkthrough_screenshots=true", "publish_images=false"] }],
  ["dependencies", { workflow: "dependency-security.yml", inputs: [] }],
]);

export type Run = Readonly<{ databaseId: number; workflowName: string; headSha: string; headBranch: string; status: string; conclusion: string; event: string; createdAt: string }>;
export type Job = Readonly<{ name: string; conclusion: string; steps?: ReadonlyArray<Readonly<{ name: string; conclusion: string }>> }>;
export type StartState = Readonly<{
  lanes: readonly string[];
  branch: string | null;
  receipt: boolean;
  compileGreen: boolean;
  compilesEverything: boolean;
  openPullRequest: boolean;
  /** For each named lane that has had its run for the commit, that run. */
  started: ReadonlyMap<string, Run>;
}>;
/** The commits named for a red run, and why they suffice where their number or their files do not show it. */
export type Cure = Readonly<{ commits: readonly string[]; reason: string | null }>;
export type Command =
  | Readonly<{ command: "test"; files: readonly string[] }>
  | Readonly<{ command: "check"; cures: ReadonlyMap<number, Cure> }>
  | Readonly<{ command: "start"; lanes: readonly string[] }>
  | Readonly<{ command: "measure"; lanes: readonly string[] }>
  | Readonly<{ command: "evidence"; run: number }>;

const isRed = ({ status, conclusion }: Run): boolean => status === "completed" && !NOT_RED.has(conclusion);

/** The jobs of a red run that failed; `verify-complete` only repeats them. */
export function failedJobs(jobs: readonly Job[]): string[] {
  return jobs.filter((job) => !NOT_RED.has(job.conclusion) && !job.name.includes("verify-complete")).map((job) => job.name);
}

/** Red runs of contained commits that no later green run of their workflow, on a commit that holds theirs, answers. */
export function unansweredRuns(runs: readonly Run[], contained: ReadonlySet<string>, isAncestor: (a: string, b: string) => boolean): Run[] {
  // A pull request's run can be green with its jobs skipped by path.
  const greens = runs.filter((run) => run.conclusion === "success" && run.event !== "pull_request" && contained.has(run.headSha));
  return runs.filter((red) => isRed(red) && contained.has(red.headSha) && !greens.some((green) =>
    green.workflowName === red.workflowName && green.createdAt > red.createdAt && isAncestor(red.headSha, green.headSha)
  )).toSorted((left, right) => left.databaseId - right.databaseId);
}

/**
 * Why the named commits do not cure a red run, or `null`. A run can hold several mistakes, so each failed job asks for a
 * commit of its own that touches what the run's workflow covers; fewer commits, or one outside, need a reason.
 */
export function cureGaps(red: Run, { commits, reason }: Cure, failedJobs: number, contained: ReadonlySet<string>, isAncestor: (a: string, b: string) => boolean, touches: (commit: string) => boolean): string | null {
  const named = [...new Set(commits)];
  if (named.length === 0) return `${String(failedJobs)} failed job(s) need a cure, none named`;
  for (const cure of named) {
    if (!contained.has(cure)) return `the cure ${cure.slice(0, 9)} is not contained in HEAD`;
    if (isAncestor(cure, red.headSha)) return `the cure ${cure.slice(0, 9)} was already part of the red commit`;
  }
  if (reason !== null) return null;
  const why = "say why (--cured <run>=<sha>:<reason>)";
  if (named.length < failedJobs) return `${String(failedJobs)} failed job(s), ${String(named.length)} curing commit(s): name one for each, or ${why}`;
  const outside = named.find((cure) => !touches(cure));
  return outside === undefined ? null : `the cure ${outside.slice(0, 9)} touches no file that ${red.workflowName} covers; ${why}`;
}

/** Where the records and receipts of this computer are kept; a relative `XDG_STATE_HOME` counts as unset. */
export function stateDirectory(env: Readonly<Record<string, string | undefined>>, home: string): string {
  const base = env.XDG_STATE_HOME ?? "";
  return path.join(path.isAbsolute(base) ? base : path.join(home, ".local", "state"), "bpmn-lean-experiment");
}

/** The files that make a tree unfit, from `git status --porcelain=v1 -z`: every one but an untracked one below `.claude/`. */
export function uncommitted(status: string): string[] {
  const entries = status.split("\0");
  const files: string[] = [];
  for (let index = 0; index < entries.length; index += 1) {
    const entry = entries[index] ?? "";
    if (entry === "") continue;
    const [code, file] = [entry.slice(0, 2), entry.slice(3)];
    // The next entry of a rename or a copy is the name it had.
    if (/[RC]/u.test(code)) index += 1;
    if (code !== "??" || !file.startsWith(".claude/")) files.push(file);
  }
  return files;
}

/** The job of verify.yml that replaces the CIB evidence, and so tells that lane's run from the plain one. */
const REPLACING_JOB = "replace CIB evidence";
const replacedEvidence = (jobs: readonly Job[]): boolean => jobs.some((job) => job.name.startsWith(REPLACING_JOB) && job.conclusion !== "skipped");

/** The run by which a lane has had its turn: any run of its workflow for the commit, but a finished one of a pull request. */
export function startedRun(lane: string, runs: readonly Run[], jobs: (run: number) => readonly Job[]): Run | null {
  const shared = lane === "verify" || lane === "verify-cib";
  const ofLane = (run: Run) => !shared || replacedEvidence(jobs(run.databaseId)) === (lane === "verify-cib");
  return runs.find((run) => run.status !== "completed" || (run.event !== "pull_request" && ofLane(run))) ?? null;
}

/** The workflow that commits the evidence of a Verify run to a branch of its own. */
export const EVIDENCE_WORKFLOW = "cib-evidence-branch.yml";
export type ShownRun = Readonly<{ workflowName: string; conclusion: string; headSha: string; headBranch: string; jobs: readonly Job[] }>;

/** Why the evidence of a run may not be asked for from here, or `null`. */
export function evidenceRefusal({ workflowName, conclusion, headSha, headBranch, jobs }: ShownRun, branch: string | null, tip: string): string | null {
  if (branch === null) return "HEAD is not on a named branch";
  if (workflowName !== "Verify" || conclusion !== "success") return "the run is not a green Verify run";
  if (headSha !== tip || headBranch !== branch) return `the run is of ${headBranch} at ${headSha.slice(0, 9)}, not of this branch's commit`;
  return replacedEvidence(jobs) ? null : `the run replaced no evidence: its job "${REPLACING_JOB}" did not run`;
}

export type Host = Readonly<{
  branchTip: () => string;
  push: (sha: string) => void;
  remoteTip: () => string;
  /** The dispatched runs of a workflow for the commit that is being started. */
  runs: (workflow: string) => readonly number[];
  run: (workflow: string, inputs: readonly string[]) => void;
  say: (line: string) => void;
}>;
export type Start = Readonly<{ lane: string; workflow: string; inputs: readonly string[] }>;

/** Pushes the checked commit to its branch and dispatches each workflow once; `false` if one of them has no run. */
export function hostedDispatch(host: Host, tip: string, starts: readonly Start[]): boolean {
  if (host.branchTip() !== tip) throw new Error(`the branch has moved from ${tip}; check what it holds now`);
  host.push(tip);
  let all = true;
  for (const { lane, workflow, inputs } of starts) {
    // A dispatch runs whatever the branch holds on GitHub at that moment.
    if (host.remoteTip() !== tip) throw new Error(`the branch on GitHub no longer holds ${tip}; nothing more is started`);
    const before = new Set(host.runs(workflow));
    try {
      host.run(workflow, inputs);
      host.say(`started ${lane}: ${workflow} for ${tip}`);
    } catch (error: unknown) {
      // An error does not say that no run was made, so GitHub is asked before anything else.
      const made = host.runs(workflow).filter((id) => !before.has(id));
      const answered = (error instanceof Error ? error.message : String(error)).split("\n")[0] ?? "";
      host.say(made.length > 0
        ? `${lane}: the dispatch answered an error, but run ${made.join(", ")} exists and counts as started (${answered})`
        : `${lane}: NOT started as far as GitHub lists (a run can take some seconds to appear); the dispatch answered: ${answered}`);
      all &&= made.length > 0;
    }
  }
  return all;
}

/** Whether a change of a file starts the jobs of a workflow; a workflow without path filters covers every file. */
export function workflowCovers(workflow: string, source: string | null, file: string): boolean {
  // verify.yml starts for every path and lets its jobs skip by the paths that changed.
  if (workflow === "verify.yml") return requiresProduct1Verification([file]);
  if (source === null || !/^ {4}paths:/mu.test(source)) return true;
  return parsePushPathFilters(source).some((filter) => path.matchesGlob(file, filter));
}

export function compiled(jobs: readonly Job[]): boolean {
  return jobs.some((job) => job.name === COMPILE_JOB && job.conclusion === "success" &&
    (job.steps ?? []).some((step) => step.name === COMPILE_STEP && step.conclusion === "success"));
}

function branchRefusal(branch: string | null): string | null {
  if (branch === null) return "HEAD is not on a named branch";
  if (branch === "main") return "main is never pushed from here";
  return branch.startsWith("tracks-") ? "a track branch is only fast-forwarded to a commit that is already green; start on another branch" : null;
}

const PULL_REQUEST = "the branch has an open pull request, where a push starts every lane at once";
const REPEAT = "repeat a red or cancelled run with `gh run rerun <id> --failed`, and let one that is under way finish";
const named = ({ databaseId, workflowName, status, conclusion }: Run): string => `run ${String(databaseId)} of ${workflowName}, ${status === "completed" ? conclusion : status}`;

export function startRefusal({ lanes, branch, receipt, compileGreen, compilesEverything, openPullRequest, started }: StartState): string | null {
  const onBranch = branchRefusal(branch);
  if (onBranch !== null) return onBranch;
  if (lanes.length === 0) return "the start names no lane";
  const unknown = lanes.filter((lane) => !LANES.has(lane));
  if (unknown.length > 0) return `unknown lane ${unknown.join(", ")}; known: ${[...LANES.keys()].join(", ")}`;
  // Two lanes of one workflow would cancel each other.
  if (new Set(lanes.map((lane) => LANES.get(lane)?.workflow)).size < lanes.length) return "a workflow is named twice";
  if (!receipt) return "this commit has no receipt; run `check` first";
  if (!compilesEverything) return "in this commit the compile lane does not compile everything: package.json has no check:all-types";
  if (openPullRequest) return PULL_REQUEST;
  if (lanes.includes(COMPILE_LANE) && lanes.length > 1) return `start the compile lane ${COMPILE_LANE} alone, and the others when it is green`;
  if (!compileGreen && !lanes.includes(COMPILE_LANE)) return `the compile lane ${COMPILE_LANE} is not green for this commit; it is the only one that may start`;
  const again = lanes.flatMap((lane) => {
    const run = started.get(lane);
    return run === undefined ? [] : [`${lane} (${named(run)})`];
  });
  return again.length === 0 ? null : `already started for this commit: ${again.join(", ")}; ${REPEAT}`;
}

/**
 * Whether a workflow holds a right to write, or a secret other than the run's own token. The right over the repository's
 * runs and caches is not one: verify.yml takes it to delete its staged caches.
 */
export function publishes(source: string): boolean {
  return /^[ \t]*(?:permissions:[ \t]*write-all|(?!actions:)[\w-]+:[ \t]*write)[ \t]*(?:#.*)?$/mu.test(source) || /\bsecrets\.(?!GITHUB_TOKEN\b)/u.test(source);
}

export function measureRefusal({ branch, targets, openPullRequest, sourceOf }: Readonly<{
  branch: string | null;
  targets: readonly string[];
  openPullRequest: boolean;
  /** The workflow file's text in the commit that would be pushed, or `null` if it has none. */
  sourceOf: (workflow: string) => string | null;
}>): string | null {
  if (branch === null || !/^(?:measure|trial|probe)\//u.test(branch)) return "--measure is for a measure/*, trial/* or probe/* branch only";
  const [target] = targets;
  if (target === undefined || targets.length > 1) return "--measure starts exactly one workflow";
  const source = /^[\w.-]+\.ya?ml$/u.test(target) ? sourceOf(target) : null;
  if (source === null) return `unknown workflow ${target}; name its file in .github/workflows`;
  if (publishes(source)) return `${target} could publish: --measure starts only a workflow that can read`;
  return openPullRequest ? PULL_REQUEST : null;
}

/** The remote on GitHub, from `git remote -v`: `origin` if it is one, else the only one. */
export function githubRemote(listing: string): Readonly<{ name: string; slug: string }> {
  const found = new Map(listing.split("\n").flatMap((line) => {
    const match = /^(\S+)\t(?:https:\/\/(?:[^@/\s]*@)?github\.com\/|git@github\.com:|ssh:\/\/git@github\.com(?::\d+)?\/)([^/\s]+\/[^/\s]+?)(?:\.git)?\/? \(push\)$/u.exec(line);
    return match === null ? [] : [[match[1] ?? "", match[2] ?? ""] as const];
  }));
  const name = found.has("origin") ? "origin" : found.size === 1 ? [...found.keys()][0] : undefined;
  if (name === undefined) throw new Error(found.size === 0 ? "this checkout has no remote on GitHub" : "more than one remote on GitHub and none is named origin");
  return { name, slug: found.get(name) ?? "" };
}

export function parseArguments(words: readonly string[]): Command {
  const [command, ...rest] = words;
  const refuse = (why: string): never => { throw new Error(`${why}; see the head of scripts/hosted-start.ts`); };
  const plain = (values: readonly string[]) => values.some((value) => value.startsWith("-")) ? refuse(`unknown option in ${values.join(" ")}`) : values;
  if (command === "test") {
    return rest.length >= 1 && rest.length <= 5 ? { command, files: plain(rest) } : refuse("test takes one to five files");
  }
  if (command === "check") {
    const cures = new Map<number, Cure>();
    for (let index = 0; index < rest.length; index += 1) {
      if (rest[index] === "--cured") {
        index += 1;
        const match = /^(\d+)=([0-9a-f]+(?:,[0-9a-f]+)*)(?::\s*(\S.*))?$/isu.exec(rest[index] ?? "") ?? refuse("--cured takes <run id>=<sha>[,<sha>][:<reason>]");
        const run = Number(match[1]);
        const earlier = cures.get(run);
        cures.set(run, { commits: [...earlier?.commits ?? [], ...(match[2] ?? "").split(",")], reason: match[3] ?? earlier?.reason ?? null });
      } else refuse(`unknown option ${String(rest[index])}`);
    }
    return { command, cures };
  }
  if (command === "start" && rest[0] === "--measure") return { command: "measure", lanes: plain(rest.slice(1)) };
  if (command === "start" && rest[0] === "--evidence") {
    return rest.length === 2 && /^\d+$/u.test(rest[1] ?? "") ? { command: "evidence", run: Number(rest[1]) } : refuse("--evidence takes one run id");
  }
  return command === "start" ? { command, lanes: plain(rest) } : refuse("the commands are test, check and start");
}

function execute(program: string, args: readonly string[], input?: string): string {
  const result = spawnSync(program, args, { cwd: projectRoot, encoding: "utf8", input, maxBuffer: 1 << 29, timeout: 300_000 });
  if (result.status !== 0) throw new Error(`${program} ${args.slice(0, 3).join(" ")} failed: ${result.error?.message ?? result.stderr.trim()}`);
  return result.stdout;
}
const gitText = (...args: string[]): string => execute("git", args);
const git = (...args: string[]): string => gitText(...args).trim();
const gh = <Answer>(slug: string, ...args: string[]): Answer => JSON.parse(execute("gh", [...args, "--repo", slug])) as Answer;
const say = (line: string): void => { process.stdout.write(`${line}\n`); };
const present = (file: string): boolean => existsSync(path.join(projectRoot, file));
const remote = () => githubRemote(execute("git", ["remote", "-v"]));
const head = (): string => git("rev-parse", "--verify", "HEAD^{commit}");
const changes = (): string[] => uncommitted(gitText("status", "--porcelain=v1", "-z", "--untracked-files=all"));
const currentBranch = (): string | null => {
  const result = spawnSync("git", ["symbolic-ref", "--quiet", "--short", "HEAD"], { cwd: projectRoot, encoding: "utf8" });
  return result.status === 0 ? result.stdout.trim() : null;
};
const lines = (file: string): string[] => existsSync(file) ? readFileSync(file, "utf8").split("\n").filter(Boolean) : [];
/** A file of this script's own, where every checkout of the computer finds it. */
function kept(name: string): string {
  const file = path.join(stateDirectory(process.env, homedir()), name);
  mkdirSync(path.dirname(file), { recursive: true });
  return file;
}
const jobsOf = (slug: string, run: number): readonly Job[] => gh<{ jobs: Job[] }>(slug, "run", "view", String(run), "--json", "jobs").jobs;
const isAncestor = (a: string, b: string): boolean => spawnSync("git", ["merge-base", "--is-ancestor", a, b], { cwd: projectRoot }).status === 0;

/** The workflows of this checkout by the name that their runs carry. */
function workflows(): ReadonlyMap<string, Readonly<{ file: string; source: string }>> {
  const directory = path.join(projectRoot, ".github/workflows");
  return new Map(readdirSync(directory).map((file) => {
    const source = readFileSync(path.join(directory, file), "utf8");
    return [/^name:[ \t]*(.+?)[ \t]*$/mu.exec(source)?.[1] ?? file, { file, source }];
  }));
}

function openFailures(slug: string, cures: ReadonlyMap<number, Cure>, contained: ReadonlySet<string>): string[] {
  const runs = gh<Run[]>(slug, "run", "list", "--limit", "1000", "--json", RUN_FIELDS);
  const known = workflows();
  return unansweredRuns(runs, contained, isAncestor).flatMap((red) => {
    const cure = cures.get(red.databaseId) ?? { commits: [], reason: null };
    const commits = cure.commits.map((commit) => git("rev-parse", "--verify", `${commit}^{commit}`));
    const failed = failedJobs(jobsOf(slug, red.databaseId));
    const workflow = known.get(red.workflowName);
    // Against its first parent, so that a merge that brings a cure counts with everything that it brings.
    const touches = (commit: string): boolean => git("diff", "--name-only", "--no-renames", `${commit}^1`, commit)
      .split("\n").some((file) => workflowCovers(workflow?.file ?? "", workflow?.source ?? null, file));
    const gap = cureGaps(red, { commits, reason: cure.reason }, failed.length, contained, isAncestor, touches);
    const shown = `${String(red.databaseId)}  ${red.workflowName}  ${red.headBranch}  ${red.headSha.slice(0, 9)}  ${red.createdAt}  [${failed.join(", ")}]`;
    if (gap === null) say(`   cured  ${shown}${cure.reason === null ? "" : `  (${cure.reason})`}`);
    return gap === null ? [] : [`OPEN  ${shown}: ${gap}`];
  });
}

/** How GitHub starts tests: those of the engine with the deep-assertion budget, all others without it. */
const testRunner = (ofEngine: boolean): string[] => [...(ofEngine ? ["--import", "./scripts/deep-assert-budget.ts", "--test"] : ["--test"]), "--test-concurrency=1"];

/** Runs the rule tests and names those that ran green in `ranNow`. */
function runRules(ranNow: Set<string>): string[] {
  return ruleProcesses(RULE_TESTS, present).flatMap((files) => {
    const started = Date.now();
    const result = spawnSync(process.execPath, [...testRunner(false), ...files], { cwd: projectRoot, encoding: "utf8", maxBuffer: 1 << 29 });
    say(`   exit ${String(result.status)}, ${String(Math.round((Date.now() - started) / 1000))} s: ${files.join(" ")}`);
    if (result.status === 0) {
      for (const file of files) ranNow.add(file);
      return [];
    }
    say(`${result.stdout}${result.stderr}`);
    return [`red: ${files.join(" ")}`];
  });
}

function staleGenerated(): string[] {
  say(`   not run here: ${UNCHECKED_GENERATORS}`);
  return GENERATORS.flatMap((command) => {
    const result = spawnSync(process.execPath, command, { cwd: projectRoot, encoding: "utf8" });
    return result.status === 0 ? [] : [`${command.join(" ")}: ${(result.stderr.trim() || result.stdout.trim()).split("\n")[0] ?? ""}`];
  });
}

/** Why a test file cannot run without a build here, by the list made by hand or by what it imports. */
function buildNeeds(): (file: string) => string | null {
  const manifests = git("ls-files", "-z", "--", "*package.json").split("\0").filter(Boolean)
    .map((file) => JSON.parse(readFileSync(path.join(projectRoot, file), "utf8")) as { name?: string; exports?: object });
  const packages = new Map(manifests.map(({ name, exports }) => [name ?? "", exports ?? {}]));
  const sources = new Map<string, string | null>();
  const read = (file: string): string | null => {
    if (!sources.has(file)) sources.set(file, /\.[cm]?tsx?$/u.test(file) && present(file) ? readFileSync(path.join(projectRoot, file), "utf8") : null);
    return sources.get(file) ?? null;
  };
  return (file) => GITHUB_ONLY.get(file) ?? compiledNeed(file, read, packages);
}

function localTests(name: string, slug: string, contained: ReadonlySet<string>, ranNow: ReadonlySet<string>): string[] {
  // What the remote's mainline and track branches hold was green when it got there.
  const integrated = git("for-each-ref", "--format=%(refname)", `refs/remotes/${name}/main`, `refs/remotes/${name}/tracks-*`).split("\n").filter(Boolean);
  if (integrated.length === 0) throw new Error(`no main or track branch of ${name} is known here; run \`git fetch ${name}\``);
  const base = git("merge-base", "HEAD", ...integrated);
  const changed = git("diff", "--name-only", "--no-renames", "--diff-filter=ACMR", base, "HEAD").split("\n").filter(isTestFile);
  const records = lines(kept("tests.tsv")).map((line) => {
    const [blob = "", file = ""] = line.split("\t");
    return { blob, file };
  });
  const hosted = new Map([...new Set(changed.map(hostedWorkflow))].flatMap((workflow) => workflow === null ? [] : [[
    workflow,
    [...new Set(gh<Run[]>(slug, "run", "list", "--workflow", workflow, "--status", "success", "--limit", "200", "--json", "headSha,event")
      .filter((run) => run.event === "workflow_dispatch" || run.event === "schedule").map((run) => run.headSha).filter((sha) => contained.has(sha)))],
  ] as const]));
  const tip = head();
  const commits = new Set([tip, ...[...hosted.values()].flat()]);
  const names = [...commits].flatMap((commit) => changed.map((file) => `${commit}:${file}`));
  const objects = names.length === 0 ? [] : execute("git", ["cat-file", "--batch-check=%(objectname)"], `${names.join("\n")}\n`).split("\n");
  const blobs = new Map(names.map((name, index) => [name, objects[index]?.endsWith(" missing") === false ? objects[index] : null]));
  const unproven = unprovenTests({ changed, head: tip, contained, blobAt: (commit, file) => blobs.get(`${commit}:${file}`) ?? null, records, hosted, ranNow, buildNeed: buildNeeds() });
  say(`   ${String(changed.length)} test files changed since ${base.slice(0, 9)}; only GitHub runs ${String(unproven.githubOnly.length)}:`);
  for (const [file, reason] of unproven.githubOnly) say(`     ${file}: ${reason}`);
  return unproven.missing.map((file) => `never green in this content, here (\`test\`) or on GitHub: ${file}`);
}

function check(cures: ReadonlyMap<number, Cure>): boolean {
  const tip = head();
  const receipt = kept(`receipts/${tip}.json`);
  rmSync(receipt, { force: true });
  const failed: string[] = [];
  const step = (name: string, findings: () => readonly string[]): void => {
    let found: readonly string[];
    try {
      found = findings();
    } catch (error: unknown) {
      // One sentence says why a step could not run; a stack or a command's whole output does not belong here.
      found = [(error instanceof Error ? error.message : String(error)).split("\n")[0] ?? ""];
    }
    say(`== ${name}: ${found.length === 0 ? "ok" : "NOT OK"}`);
    for (const line of found) say(`   ${line}`);
    if (found.length > 0) failed.push(name);
  };
  const contained = new Set(git("rev-list", "HEAD").split("\n"));
  const branch = currentBranch();
  step("clean tree and named branch", () => [
    ...changes().map((file) => `not committed: ${file}`),
    ...(branch === null ? ["HEAD is not on a named branch"] : []),
  ]);
  step("what the push publishes", () => pushFindings(gitText, remote().name, homedir()));
  step("known red runs", () => openFailures(remote().slug, cures, contained));
  const ranNow = new Set<string>();
  step("rules", () => runRules(ranNow));
  step("generators", staleGenerated);
  step("changed tests", () => {
    const { name, slug } = remote();
    return localTests(name, slug, contained, ranNow);
  });
  step("HEAD unchanged", () => head() === tip ? [] : ["HEAD moved while the check ran"]);
  if (failed.length > 0) say(`NOT READY ${tip}: ${failed.join(", ")}`);
  else {
    writeFileSync(receipt, `${JSON.stringify({ sha: tip, branch, at: new Date().toISOString(), cures: Object.fromEntries(cures) })}\n`);
    say(`READY ${tip}; compiling is checked by \`start ${COMPILE_LANE}\``);
  }
  return failed.length === 0;
}

function testFiles(files: readonly string[]): boolean {
  for (const file of files) {
    if (!present(file)) throw new Error(`no such test file: ${file}`);
    if (!isTestFile(file) || NEEDS_A_LANE.test(file)) throw new Error(`not a test that runs here: ${file}`);
  }
  const committed = changes().length === 0;
  // What ran: a file that changes under the run leaves no record.
  const contents = () => files.map((file) => `${git("hash-object", "--", file)}\t${file}`);
  const ran = contents();
  const packageOf = (file: string): string => {
    let directory = path.dirname(file);
    while (directory !== "." && !present(path.join(directory, "package.json"))) directory = path.dirname(directory);
    return directory;
  };
  // As GitHub runs them: a platform test from its package, an engine test from the root with the deep-assertion budget.
  const groups = Map.groupBy(files, (file) => file.startsWith("platform/") ? packageOf(file) : file.startsWith("packages/") ? "packages" : ".");
  let green = true;
  for (const [key, group] of groups) {
    const engine = key === "packages";
    const directory = engine ? "." : key;
    const result = spawnSync(process.execPath, [...testRunner(engine), ...group.map((file) => path.relative(directory, file))], {
      cwd: path.join(projectRoot, directory), stdio: "inherit",
    });
    green &&= result.status === 0;
  }
  if (!green) return false;
  if (!committed || changes().length > 0 || contents().join() !== ran.join()) say("not recorded: the tree is not clean, so the run may rest on what is never committed");
  else {
    const records = kept("tests.tsv");
    const known = new Set(lines(records));
    appendFileSync(records, ran.filter((record) => !known.has(record)).map((record) => `${record}\n`).join(""));
    say(`recorded ${String(files.length)} test file(s) as green in their present content`);
  }
  return true;
}

/** The host of a start: the push is never forced and takes no tag. */
function hostFor(name: string, slug: string, branch: string, tip: string): Host {
  return {
    branchTip: () => git("rev-parse", "--verify", `refs/heads/${branch}`),
    push: (sha) => void execute("git", ["push", "--no-follow-tags", name, `${sha}:refs/heads/${branch}`]),
    remoteTip: () => git("ls-remote", name, `refs/heads/${branch}`).split("\t")[0] ?? "",
    runs: (workflow) => gh<Run[]>(slug, "run", "list", "--workflow", workflow, "--commit", tip, "--event", "workflow_dispatch", "--json", "databaseId").map((run) => run.databaseId),
    run: (workflow, inputs) => void execute("gh", ["workflow", "run", workflow, "--repo", slug, "--ref", branch, ...inputs.flatMap((input) => ["-f", input])]),
    say,
  };
}
const seeRuns = (slug: string, tip: string): void => say(`see the runs: gh run list --repo ${slug} --commit ${tip} --event workflow_dispatch`);
const hasPullRequest = (slug: string, branch: string): boolean => gh<unknown[]>(slug, "pr", "list", "--head", branch, "--state", "open", "--json", "number").length > 0;
/** The named branch and its commit, read once: what is checked, pushed and started is this commit. */
function target(): Readonly<{ branch: string | null; tip: string }> {
  const branch = currentBranch();
  return { branch, tip: branch === null ? head() : git("rev-parse", "--verify", `refs/heads/${branch}`) };
}

const runsOfCommit = (slug: string, tip: string, workflow: string, ...filter: string[]) =>
  gh<Run[]>(slug, "run", "list", "--workflow", workflow, "--commit", tip, ...filter, "--json", RUN_FIELDS);

function start(lanes: readonly string[]): boolean {
  const { branch, tip } = target();
  const { name, slug } = remote();
  const runsOf = (workflow: string, ...filter: string[]) => runsOfCommit(slug, tip, workflow, ...filter);
  const manifest = JSON.parse(git("show", `${tip}:package.json`)) as { scripts?: Record<string, string> };
  const compileWorkflow = LANES.get(COMPILE_LANE)?.workflow ?? "";
  const refusal = startRefusal({
    lanes,
    branch,
    receipt: existsSync(kept(`receipts/${tip}.json`)),
    compileGreen: runsOf(compileWorkflow, "--status", "success").some((run) => compiled(jobsOf(slug, run.databaseId))),
    compilesEverything: manifest.scripts?.["check:all-types"] !== undefined,
    openPullRequest: branch !== null && hasPullRequest(slug, branch),
    started: new Map(lanes.flatMap((lane) => {
      const workflow = LANES.get(lane)?.workflow;
      const run = workflow === undefined ? null : startedRun(lane, runsOf(workflow), (id) => jobsOf(slug, id));
      return run === null ? [] : [[lane, run] as const];
    })),
  });
  if (refusal !== null || branch === null) {
    say(`REFUSED: ${refusal ?? "HEAD is not on a named branch"}`);
    return false;
  }
  const all = hostedDispatch(hostFor(name, slug, branch, tip), tip, lanes.map((lane) => ({ lane, ...LANES.get(lane)! })));
  seeRuns(slug, tip);
  return all;
}

function evidence(run: number): boolean {
  const { branch, tip } = target();
  const { name, slug } = remote();
  const shown = gh<ShownRun>(slug, "run", "view", String(run), "--json", "workflowName,conclusion,headSha,headBranch,jobs");
  // A second delivery would be a red run: its branch exists already.
  const asked = startedRun("evidence", runsOfCommit(slug, tip, EVIDENCE_WORKFLOW), () => []);
  const refusal = evidenceRefusal(shown, branch, tip) ?? (asked === null ? null : `the evidence of this commit was asked for already (${named(asked)}); ${REPEAT}`);
  if (refusal !== null || branch === null) {
    say(`REFUSED: ${refusal ?? "HEAD is not on a named branch"}`);
    return false;
  }
  // The run is there, so GitHub holds the commit: nothing is pushed.
  const made = hostedDispatch({ ...hostFor(name, slug, branch, tip), push: () => {} }, tip, [{ lane: "evidence", workflow: EVIDENCE_WORKFLOW, inputs: [`run_id=${String(run)}`] }]);
  seeRuns(slug, tip);
  return made;
}

function measure(targets: readonly string[]): boolean {
  const { branch, tip } = target();
  const { name, slug } = remote();
  const refusal = measureRefusal({
    branch,
    targets,
    openPullRequest: branch !== null && hasPullRequest(slug, branch),
    sourceOf: (workflow) => git("ls-tree", "--name-only", tip, "--", `.github/workflows/${workflow}`) === "" ? null : gitText("show", `${tip}:.github/workflows/${workflow}`),
  });
  const findings = refusal === null ? pushFindings(gitText, name, homedir()) : [];
  if (refusal !== null || findings.length > 0 || branch === null) {
    say(`REFUSED: ${refusal ?? findings.join("\n   ")}`);
    return false;
  }
  const [workflow = ""] = targets;
  say("MEASURE: no receipt, no rules, no tests and no compile stage; only what the push publishes was checked. One workflow.");
  const made = hostedDispatch(hostFor(name, slug, branch, tip), tip, [{ lane: "measure", workflow, inputs: [] }]);
  seeRuns(slug, tip);
  return made;
}

if (import.meta.main) {
  try {
    const parsed = parseArguments(process.argv.slice(2));
    const done = parsed.command === "test" ? testFiles(parsed.files)
      : parsed.command === "check" ? check(parsed.cures)
        : parsed.command === "start" ? start(parsed.lanes)
          : parsed.command === "evidence" ? evidence(parsed.run) : measure(parsed.lanes);
    process.exitCode = done ? 0 : 1;
  } catch (error: unknown) {
    process.stderr.write(`HOSTED_START_ERROR ${error instanceof Error ? error.message : String(error)}\n`);
    process.exitCode = 1;
  }
}
