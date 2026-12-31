/**
 * The check before a run on GitHub, and the way a run is started (owner, 2026-12-31: of 548 runs 92 had been red).
 * It works on the committed HEAD of the current checkout's named branch.
 *
 *   hosted-start.ts test <files>      runs at most five test files and records the green ones with their content
 *   hosted-start.ts check [--cured <run>=<sha>[,<sha>]]... [--without-rules]
 *   hosted-start.ts start <lanes>     pushes the branch and starts each lane once, the compile lane first
 *   hosted-start.ts start --measure <lane or workflow> [-f name=value]...
 *
 * The lanes are showcase (the compile lane), verify, verify-cib, platform, postgresql, ui and walkthrough.
 * `check` leaves a receipt for the commit below the Git directory, never in the tree; `start` refuses without one, and
 * starts no other lane before the compile lane is green for that very commit. Nothing is forced, and neither a tag nor
 * `main` is pushed. Compiling is no part of `check`: a build of every project runs only on GitHub.
 */
import { spawnSync } from "node:child_process";
import { appendFileSync, existsSync, mkdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { homedir } from "node:os";
import path from "node:path";
import { setTimeout as sleep } from "node:timers/promises";
import { fileURLToPath } from "node:url";

import { assertCleanCommittedHead } from "./clean-committed-head.ts";

const projectRoot = fileURLToPath(new URL("../", import.meta.url));

export const COMPILE_LANE = "showcase";
export const COMPILE_JOB = "showcase type compatibility";
export const COMPILE_STEP = "Compile every TypeScript project and check the lane policy";
/** The domain of the only address under which this repository's owner is published on GitHub. */
const AUTHOR_DOMAIN = "mail.de";
/** GitHub's own addresses for publication, under which its workflows and its merges commit. */
const GITHUB_ADDRESS = /(?:^noreply@github\.com|@users\.noreply\.github\.com)$/u;
const RUN_FIELDS = "databaseId,workflowName,headSha,headBranch,status,conclusion,event,createdAt";
const PASSING = new Set(["success", "skipped", "neutral"]);

export type Lane = Readonly<{ workflow: string; inputs: readonly string[] }>;
export const LANES: ReadonlyMap<string, Lane> = new Map([
  [COMPILE_LANE, { workflow: "showcase-quality.yml", inputs: [] }],
  ["verify", { workflow: "verify.yml", inputs: [] }],
  ["verify-cib", { workflow: "verify.yml", inputs: ["replace_cib_evidence=true"] }],
  ["platform", { workflow: "platform-quality.yml", inputs: [] }],
  ["postgresql", { workflow: "platform-postgresql-quality.yml", inputs: [] }],
  ["ui", { workflow: "ui-quality.yml", inputs: ["release_acceptance=true"] }],
  ["walkthrough", { workflow: "evaluation-distribution.yml", inputs: ["refresh_walkthrough_screenshots=true", "publish_images=false"] }],
]);

/** The repository's own rules: guard and source tests that need no build. */
export const RULE_TESTS: readonly string[] = [
  "source-hygiene", "harness-source-policy", "temporal-package-boundary", "platform-product-boundary", "moddle-boundary",
  "kernel-guards", "kernel-guards-host", "kernel-guards-boundary", "kernel-guards-pairing", "kernel-guards-refusal",
  "kernel-guards-admission", "kernel-guards-justified", "kernel-guards-kept-double", "kernel-pairing-history", "kernel-shape-history",
  "kernel-root", "status-map-refusal-codes", "markdown-links", "pre-release-architecture", "register-dashboard",
  "verification-entrypoint", "github-actions-runner-policy", "profile-register-selection", "kernel-field-deferrals",
].map((name) => `scripts/${name}.test.ts`).concat([
  "ui-quality-boundary", "test-feedback-efficiency", "backup-guide-commands", "platform-harness-policy",
  "platform-http-json-boundary", "platform-shared-runtime-policy",
].map((name) => `scripts/${name}.platform-test.ts`));

/** Tests that cannot pass in a checkout without compiled files, each with its reason. */
export const GITHUB_ONLY: ReadonlyMap<string, string> = new Map([
  ["packages/temporal-host/test/arrival-entries.test.ts", "bundles the compiled Workflow file"],
  ["packages/temporal-host/test/change-mark.test.ts", "bundles the compiled Workflow file"],
  ["packages/engine-api/test/process-operations.test.ts", "the engine's model check starts a compiled file in a process of its own"],
  ["platform/foundation/engine-gateway/test/process-observation.test.ts", "the engine's model check starts a compiled file in a process of its own"],
  ["platform/apps/server/test/composition.test.ts", "needs built packages"],
  ["platform/apps/server/test/server-failure.test.ts", "three of its tests start dist/main.js or expect compiled places"],
]);
const NEEDS_A_LANE = /\.(?:temporal|temporal-serial|hosted|integration|invariance|capacity)-test\.ts$|\/postgresql\/|\/e2e\/|^showcase\/|\.spec\.tsx?$/u;

export type Commit = Readonly<{ sha: string; authorEmail: string; committerEmail: string; message: string; addedLines: ReadonlyArray<Readonly<{ file: string; line: string }>> }>;
export type Run = Readonly<{ databaseId: number; workflowName: string; headSha: string; headBranch: string; status: string; conclusion: string; event: string; createdAt: string }>;
export type Job = Readonly<{ name: string; conclusion: string; steps?: ReadonlyArray<Readonly<{ name: string; conclusion: string }>> }>;
export type TestRecord = Readonly<{ commit: string; blob: string; file: string }>;
export type StartState = Readonly<{
  lanes: readonly string[];
  branch: string | null;
  receipt: boolean;
  compileGreen: boolean;
  compilesEverything: boolean;
  started: ReadonlySet<string>;
  /** Workflow files with an unfinished run for the commit. */
  running: ReadonlySet<string>;
}>;
export type Command =
  | Readonly<{ command: "test"; files: readonly string[] }>
  | Readonly<{ command: "check"; cures: ReadonlyMap<number, readonly string[]>; withoutRules: boolean }>
  | Readonly<{ command: "start"; lanes: readonly string[] }>
  | Readonly<{ command: "measure"; lanes: readonly string[]; inputs: readonly string[] }>;

const LOCAL_PATHS = [/\/Users\/[A-Za-z]/u, /\/private\/tmp\//u, /\/var\/folders\//u, /[A-Z]:\\+Users\\/u];
const KEYS = [
  /-----BEGIN [A-Z0-9 ]*PRIVATE KEY/u, /-----BEGIN [A-Z0-9 ]*CERTIFICATE-----/u, /\bgh[pousr]_[A-Za-z0-9]{30,}/u,
  /\bgithub_pat_\w{30,}/u, /\bsk-ant-[\w-]{20,}/u, /\bAKIA[0-9A-Z]{16}\b/u,
];

/** What the commits would publish that must not be; a finding names the place and the kind, never the text found. */
export function privateFindings(commits: readonly Commit[], home: string): string[] {
  const address = new RegExp(`[\\w.+-]+@${AUTHOR_DOMAIN.replaceAll(".", "\\.")}\\b`, "u");
  // A home directory of one segment, such as that of root, is part of every container's paths.
  const own = home.split("/").filter(Boolean).length >= 2 ? home : null;
  const kind = (text: string, local: readonly RegExp[]): string | null =>
    KEYS.some((key) => key.test(text)) ? "a key or certificate"
      : local.some((pattern) => pattern.test(text)) || (own !== null && text.includes(own)) ? "a path of a computer" : null;
  const findings = new Set<string>();
  for (const { sha, authorEmail, committerEmail, message, addedLines } of commits) {
    const place = sha.slice(0, 9);
    if (![authorEmail, committerEmail].every((email) => email.endsWith(`@${AUTHOR_DOMAIN}`) || GITHUB_ADDRESS.test(email))) {
      findings.add(`${place}: the author's or committer's address is not on the publishing domain`);
    }
    // A message has no business with any home directory; a changed file may name one inside a container.
    const inMessage = kind(message, [...LOCAL_PATHS, /\/home\/[a-z]/u]);
    if (inMessage !== null) findings.add(`${place} message: ${inMessage}`);
    for (const { file, line } of addedLines) {
      const found = kind(line, LOCAL_PATHS) ?? (address.test(line) ? "an address of the publishing domain" : null);
      if (found !== null) findings.add(`${place} ${file}: ${found}`);
    }
  }
  return [...findings];
}

/** Reads `git log -p` written with the format of `publishedCommits`. */
export function parseCommits(log: string): Commit[] {
  return log.split(/\u0001(?=[0-9a-f]{40}\u0000)/u).filter((record) => record.length > 0).map((record) => {
    const [sha = "", authorEmail = "", committerEmail = "", message = "", ...patch] = record.split("\u0000");
    const addedLines: Array<{ file: string; line: string }> = [];
    let file = "";
    let inHunk = false;
    for (const line of patch.join("\u0000").split("\n")) {
      if (line.startsWith("diff --git ")) inHunk = false;
      else if (line.startsWith("@@")) inHunk = true;
      else if (!inHunk && line.startsWith("+++ ")) file = line.slice(4).replace(/^b\//u, "");
      else if (inHunk && line.startsWith("+")) addedLines.push({ file, line: line.slice(1) });
    }
    return { sha, authorEmail, committerEmail, message, addedLines };
  });
}

const isRed = ({ status, conclusion }: Run): boolean => status === "completed" && !PASSING.has(conclusion);

/** Red runs of contained commits that no later green run of their workflow, on a commit that holds theirs, answers. */
export function unansweredRuns(runs: readonly Run[], contained: ReadonlySet<string>, isAncestor: (a: string, b: string) => boolean): Run[] {
  // A pull request's run can be green with its jobs skipped by path.
  const greens = runs.filter((run) => run.conclusion === "success" && run.event !== "pull_request" && contained.has(run.headSha));
  return runs.filter((red) => isRed(red) && contained.has(red.headSha) && !greens.some((green) =>
    green.workflowName === red.workflowName && green.createdAt > red.createdAt && isAncestor(red.headSha, green.headSha)
  )).toSorted((left, right) => left.databaseId - right.databaseId);
}

/** Why the named commits do not cure a red run, or `null`: one for each failed job, since a run can hold several mistakes. */
export function cureGaps(red: Run, cures: readonly string[], failedJobs: number, contained: ReadonlySet<string>, isAncestor: (a: string, b: string) => boolean): string | null {
  const needed = Math.max(1, failedJobs);
  if (cures.length < needed) return `${String(failedJobs)} failed job(s) need ${String(needed)} cure(s), ${String(cures.length)} named`;
  for (const cure of cures) {
    if (!contained.has(cure)) return `the cure ${cure.slice(0, 9)} is not contained in HEAD`;
    if (isAncestor(cure, red.headSha)) return `the cure ${cure.slice(0, 9)} was already part of the red commit`;
  }
  return null;
}

export function isTestFile(file: string): boolean {
  return !file.startsWith("adoption/") && /\.(?:test|spec|[a-z-]+-test)\.tsx?$/u.test(file);
}

/** The workflow whose green run has run a test file. */
function hostedWorkflow(file: string): string | null {
  if (file.startsWith("platform/") || /^scripts\/[^/]+\.platform-test\.ts$/u.test(file)) return "platform-quality.yml";
  return file.startsWith("packages/") || file.startsWith("scripts/") ? "verify.yml" : null;
}

/** Changed test files without a green run in their present content, and those that only GitHub can run. */
export function unprovenTests({ changed, head, contained, blobAt, records, hosted, githubOnly }: Readonly<{
  changed: readonly string[];
  head: string;
  contained: ReadonlySet<string>;
  blobAt: (commit: string, file: string) => string | null;
  records: readonly TestRecord[];
  /** Commits with a green run, by workflow file. */
  hosted: ReadonlyMap<string, readonly string[]>;
  githubOnly: ReadonlyMap<string, string>;
}>): Readonly<{ missing: string[]; githubOnly: Array<readonly [string, string]> }> {
  const missing: string[] = [];
  const onlyThere: Array<readonly [string, string]> = [];
  for (const file of changed.filter(isTestFile)) {
    const blob = blobAt(head, file);
    if (blob === null) continue;
    const reason = NEEDS_A_LANE.test(file) ? "needs servers, a database or a browser" : githubOnly.get(file);
    if (reason !== undefined) onlyThere.push([file, reason]);
    else if (
      !records.some((record) => record.file === file && record.blob === blob && contained.has(record.commit)) &&
      !(hosted.get(hostedWorkflow(file) ?? "") ?? []).some((commit) => contained.has(commit) && blobAt(commit, file) === blob)
    ) missing.push(file);
  }
  return { missing, githubOnly: onlyThere };
}

/** The rule tests in processes of at most five files; `node --test` would leave a missing file out and end green. */
export function ruleProcesses(files: readonly string[], exists: (file: string) => boolean): string[][] {
  const gone = files.filter((file) => !exists(file));
  if (gone.length > 0) throw new Error(`named test files do not exist: ${gone.join(", ")}`);
  return Array.from({ length: Math.ceil(files.length / 5) }, (_, index) => files.slice(index * 5, index * 5 + 5));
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

export function startRefusal({ lanes, branch, receipt, compileGreen, compilesEverything, started, running }: StartState): string | null {
  const onBranch = branchRefusal(branch);
  if (onBranch !== null) return onBranch;
  if (lanes.length === 0) return "the start names no lane";
  const unknown = lanes.filter((lane) => !LANES.has(lane));
  if (unknown.length > 0) return `unknown lane ${unknown.join(", ")}; known: ${[...LANES.keys()].join(", ")}`;
  // Two lanes of one workflow would cancel each other.
  if (new Set(lanes.map((lane) => LANES.get(lane)?.workflow)).size < lanes.length) return "a workflow is named twice";
  if (!receipt) return "this commit has no receipt; run `check` first";
  if (!compilesEverything) return "in this commit the compile lane does not compile everything: package.json has no check:all-types";
  if (lanes.includes(COMPILE_LANE) && lanes.length > 1) return `start the compile lane ${COMPILE_LANE} alone, and the others when it is green`;
  if (!compileGreen && !lanes.includes(COMPILE_LANE)) return `the compile lane ${COMPILE_LANE} is not green for this commit; it is the only one that may start`;
  const again = lanes.filter((lane) => started.has(lane) || running.has(LANES.get(lane)?.workflow ?? "") || (lane === COMPILE_LANE && compileGreen));
  return again.length === 0 ? null : `already started for this commit: ${again.join(", ")}; repeat a red run with \`gh run rerun <id> --failed\``;
}

export function measureRefusal(branch: string | null, targets: readonly string[]): string | null {
  if (branch === null || !/^(?:measure|trial|probe)\//u.test(branch)) return "--measure is for a measure/*, trial/* or probe/* branch only";
  const [target] = targets;
  if (target === undefined || targets.length > 1) return "--measure starts exactly one workflow";
  return LANES.has(target) || /^[\w.-]+\.ya?ml$/u.test(target) ? null : `unknown lane or workflow ${target}`;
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
    const cures = new Map<number, readonly string[]>();
    let withoutRules = false;
    for (let index = 0; index < rest.length; index += 1) {
      if (rest[index] === "--without-rules") withoutRules = true;
      else if (rest[index] === "--cured") {
        index += 1;
        const match = /^(\d+)=([0-9a-f]+(?:,[0-9a-f]+)*)$/iu.exec(rest[index] ?? "") ?? refuse("--cured takes <run id>=<sha>[,<sha>]");
        const run = Number(match[1]);
        cures.set(run, [...cures.get(run) ?? [], ...(match[2] ?? "").split(",")]);
      } else refuse(`unknown option ${String(rest[index])}`);
    }
    return { command, cures, withoutRules };
  }
  if (command === "start" && rest[0] === "--measure") {
    const lanes: string[] = [];
    const inputs: string[] = [];
    for (let index = 1; index < rest.length; index += 1) {
      const word = rest[index] ?? "";
      if (word === "-f") {
        index += 1;
        inputs.push(/^[\w-]+=/u.test(rest[index] ?? "") ? rest[index] ?? "" : refuse("-f takes name=value"));
      } else lanes.push(...plain([word]));
    }
    return { command: "measure", lanes, inputs };
  }
  return command === "start" ? { command, lanes: plain(rest) } : refuse("the commands are test, check and start");
}

function execute(program: string, args: readonly string[], input?: string): string {
  const result = spawnSync(program, args, { cwd: projectRoot, encoding: "utf8", input, maxBuffer: 1 << 29, timeout: 300_000 });
  if (result.status !== 0) throw new Error(`${program} ${args.slice(0, 3).join(" ")} failed: ${result.error?.message ?? result.stderr.trim()}`);
  return result.stdout;
}
const git = (...args: string[]): string => execute("git", args).trim();
const gh = <Answer>(slug: string, ...args: string[]): Answer => JSON.parse(execute("gh", [...args, "--repo", slug])) as Answer;
const say = (line: string): void => { process.stdout.write(`${line}\n`); };
const present = (file: string): boolean => existsSync(path.join(projectRoot, file));
const remote = () => githubRemote(execute("git", ["remote", "-v"]));
const head = (): string => git("rev-parse", "--verify", "HEAD^{commit}");
const clean = (): boolean => git("status", "--porcelain=v1", "--untracked-files=all") === "";
const currentBranch = (): string | null => {
  const result = spawnSync("git", ["symbolic-ref", "--quiet", "--short", "HEAD"], { cwd: projectRoot, encoding: "utf8" });
  return result.status === 0 ? result.stdout.trim() : null;
};
const lines = (file: string): string[] => existsSync(file) ? readFileSync(file, "utf8").split("\n").filter(Boolean) : [];
/** A file of this script's own below the Git directory. */
function kept(name: string): string {
  const file = path.resolve(projectRoot, git("rev-parse", "--git-path", `hosted-start/${name}`));
  mkdirSync(path.dirname(file), { recursive: true });
  return file;
}
const jobsOf = (slug: string, run: number): readonly Job[] => gh<{ jobs: Job[] }>(slug, "run", "view", String(run), "--json", "jobs").jobs;
const isAncestor = (a: string, b: string): boolean => spawnSync("git", ["merge-base", "--is-ancestor", a, b], { cwd: projectRoot }).status === 0;

/** The commits that a push would publish for the first time, each with what it adds, a merge with what its author added. */
function publishedCommits(name: string): Commit[] {
  if (git("for-each-ref", `refs/remotes/${name}`) === "") throw new Error(`nothing of ${name} is known here; run \`git fetch ${name}\``);
  return parseCommits(execute("git", [
    "log", "--patch", "--root", "--diff-merges=remerge", "--no-ext-diff", "--no-textconv", "--no-color",
    "--format=%x01%H%x00%ae%x00%ce%x00%B%x00", "HEAD", "--not", `--remotes=${name}`,
  ]));
}

function openFailures(slug: string, cures: ReadonlyMap<number, readonly string[]>, contained: ReadonlySet<string>): string[] {
  const runs = gh<Run[]>(slug, "run", "list", "--limit", "1000", "--json", RUN_FIELDS);
  return unansweredRuns(runs, contained, isAncestor).flatMap((red) => {
    const named = (cures.get(red.databaseId) ?? []).map((cure) => git("rev-parse", "--verify", `${cure}^{commit}`));
    const failed = jobsOf(slug, red.databaseId).filter((job) => !PASSING.has(job.conclusion) && !job.name.includes("verify-complete")).map((job) => job.name);
    const gap = cureGaps(red, named, failed.length, contained, isAncestor);
    const shown = `${String(red.databaseId)}  ${red.workflowName}  ${red.headBranch}  ${red.headSha.slice(0, 9)}  ${red.createdAt}  [${failed.join(", ")}]`;
    if (gap === null) say(`   cured  ${shown}`);
    return gap === null ? [] : [`OPEN  ${shown}: ${gap}`];
  });
}

function runRules(): string[] {
  return ruleProcesses(RULE_TESTS, present).flatMap((files) => {
    const started = Date.now();
    const result = spawnSync(process.execPath, ["--test", "--test-concurrency=1", ...files], { cwd: projectRoot, encoding: "utf8", maxBuffer: 1 << 29 });
    say(`   exit ${String(result.status)}, ${String(Math.round((Date.now() - started) / 1000))} s: ${files.join(" ")}`);
    if (result.status === 0) return [];
    say(`${result.stdout}${result.stderr}`);
    return [`red: ${files.join(" ")}`];
  });
}

function localTests(name: string, slug: string, contained: ReadonlySet<string>): string[] {
  // What the remote's mainline and track branches hold was green when it got there.
  const integrated = git("for-each-ref", "--format=%(refname)", `refs/remotes/${name}/main`, `refs/remotes/${name}/tracks-*`).split("\n").filter(Boolean);
  if (integrated.length === 0) throw new Error(`no main or track branch of ${name} is known here; run \`git fetch ${name}\``);
  const base = git("merge-base", "HEAD", ...integrated);
  const changed = git("diff", "--name-only", "--no-renames", "--diff-filter=ACMR", base, "HEAD").split("\n").filter(isTestFile);
  const gone = [...GITHUB_ONLY.keys()].filter((file) => !present(file));
  if (gone.length > 0) return gone.map((file) => `the list of tests for GitHub names a file that does not exist: ${file}`);
  const records = lines(kept("tests.tsv")).map((line) => {
    const [commit = "", blob = "", file = ""] = line.split("\t");
    return { commit, blob, file };
  });
  const hosted = new Map([...new Set(changed.map(hostedWorkflow))].flatMap((workflow) => workflow === null ? [] : [[
    workflow,
    [...new Set(gh<Run[]>(slug, "run", "list", "--workflow", workflow, "--status", "success", "--limit", "200", "--json", "headSha,event")
      .filter((run) => run.event === "workflow_dispatch" || run.event === "schedule").map((run) => run.headSha).filter((sha) => contained.has(sha)))],
  ] as const]));
  const tip = head();
  const commits = new Set([tip, ...records.map((record) => record.commit), ...[...hosted.values()].flat()]);
  const names = [...commits].flatMap((commit) => changed.map((file) => `${commit}:${file}`));
  const objects = names.length === 0 ? [] : execute("git", ["cat-file", "--batch-check=%(objectname)"], `${names.join("\n")}\n`).split("\n");
  const blobs = new Map(names.map((name, index) => [name, objects[index]?.endsWith(" missing") === false ? objects[index] : null]));
  const unproven = unprovenTests({ changed, head: tip, contained, blobAt: (commit, file) => blobs.get(`${commit}:${file}`) ?? null, records, hosted, githubOnly: GITHUB_ONLY });
  say(`   ${String(changed.length)} test files changed since ${base.slice(0, 9)}; only GitHub runs ${String(unproven.githubOnly.length)}:`);
  for (const [file, reason] of unproven.githubOnly) say(`     ${file}: ${reason}`);
  return unproven.missing.map((file) => `never green in this content, here (\`test\`) or on GitHub: ${file}`);
}

function check(cures: ReadonlyMap<number, readonly string[]>, withoutRules: boolean): boolean {
  const tip = head();
  const receipt = kept(`${tip}.json`);
  rmSync(receipt, { force: true });
  const failed: string[] = [];
  const step = (name: string, findings: () => readonly string[]): void => {
    let found: readonly string[];
    try {
      found = findings();
    } catch (error: unknown) {
      found = [error instanceof Error ? error.message : String(error)];
    }
    say(`== ${name}: ${found.length === 0 ? "ok" : "NOT OK"}`);
    for (const line of found) say(`   ${line}`);
    if (found.length > 0) failed.push(name);
  };
  const contained = new Set(git("rev-list", "HEAD").split("\n"));
  const branch = currentBranch();
  step("clean tree and named branch", () => {
    assertCleanCommittedHead(projectRoot);
    return branch === null ? ["HEAD is not on a named branch"] : [];
  });
  step("what the push publishes", () => privateFindings(publishedCommits(remote().name), homedir()));
  step("known red runs", () => openFailures(remote().slug, cures, contained));
  if (!withoutRules) step("rules", runRules);
  step("changed tests", () => {
    const { name, slug } = remote();
    return localTests(name, slug, contained);
  });
  step("HEAD unchanged", () => head() === tip ? [] : ["HEAD moved while the check ran"]);
  if (failed.length > 0) say(`NOT READY ${tip}: ${failed.join(", ")}`);
  else if (withoutRules) say(`NO RECEIPT ${tip}: the rules did not run`);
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
  const tip = head();
  const committed = clean();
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
    const budget = engine ? ["--import", "./scripts/deep-assert-budget.ts"] : [];
    const result = spawnSync(process.execPath, [...budget, "--test", "--test-concurrency=1", ...group.map((file) => path.relative(directory, file))], {
      cwd: path.join(projectRoot, directory), stdio: "inherit",
    });
    green &&= result.status === 0;
  }
  if (!green) return false;
  if (!committed || !clean() || head() !== tip) say("not recorded: the tree is not clean, so the run belongs to no commit");
  else {
    appendFileSync(kept("tests.tsv"), files.map((file) => `${tip}\t${git("rev-parse", `${tip}:${file}`)}\t${file}\n`).join(""));
    say(`recorded ${String(files.length)} test file(s) as green at ${tip.slice(0, 9)}`);
  }
  return true;
}

/** Pushes HEAD to its branch, never forced and without tags, then starts each workflow and prints its run. */
async function dispatch(name: string, slug: string, branch: string, starts: readonly Lane[], started: (index: number) => void): Promise<void> {
  const tip = head();
  execute("git", ["push", "--no-follow-tags", name, `${tip}:refs/heads/${branch}`]);
  if (!git("ls-remote", name, `refs/heads/${branch}`).startsWith(tip)) throw new Error(`${name} does not hold ${tip} on ${branch}`);
  const list = (workflow: string): number[] => gh<Run[]>(slug, "run", "list", "--workflow", workflow, "--commit", tip, "--event", "workflow_dispatch", "--json", "databaseId").map((run) => run.databaseId);
  const pending = new Map<string, ReadonlySet<number>>();
  for (const [index, { workflow, inputs }] of starts.entries()) {
    pending.set(workflow, new Set(list(workflow)));
    execute("gh", ["workflow", "run", workflow, "--repo", slug, "--ref", branch, ...inputs.flatMap((input) => ["-f", input])]);
    started(index);
    say(`started ${workflow} for ${tip}`);
  }
  for (let attempt = 0; attempt < 10 && pending.size > 0; attempt += 1) {
    await sleep(3_000);
    for (const [workflow, before] of pending) {
      const id = list(workflow).find((run) => !before.has(run));
      if (id === undefined) continue;
      say(`run ${String(id)}  ${workflow}`);
      pending.delete(workflow);
    }
  }
  for (const workflow of pending.keys()) say(`no run ID yet for ${workflow}: gh run list --workflow ${workflow} --commit ${tip}`);
}

async function start(lanes: readonly string[]): Promise<boolean> {
  const tip = head();
  const branch = currentBranch();
  const { name, slug } = remote();
  const startedFile = kept(`${tip}.started`);
  const ofCommit = <Answer>(workflow: string, ...filter: string[]) => gh<Answer>(slug, "run", "list", "--workflow", workflow, "--commit", tip, ...filter);
  const manifest = JSON.parse(git("show", `${tip}:package.json`)) as { scripts?: Record<string, string> };
  const compileWorkflow = LANES.get(COMPILE_LANE)?.workflow ?? "";
  const refusal = startRefusal({
    lanes,
    branch,
    receipt: existsSync(kept(`${tip}.json`)),
    compileGreen: ofCommit<Run[]>(compileWorkflow, "--status", "success", "--json", "databaseId").some((run) => compiled(jobsOf(slug, run.databaseId))),
    compilesEverything: manifest.scripts?.["check:all-types"] !== undefined,
    started: new Set(lines(startedFile)),
    running: new Set(lanes.flatMap((lane) => {
      const workflow = LANES.get(lane)?.workflow;
      return workflow !== undefined && ofCommit<Run[]>(workflow, "--json", "status").some((run) => run.status !== "completed") ? [workflow] : [];
    })),
  });
  if (refusal !== null || branch === null) {
    say(`REFUSED: ${refusal ?? "HEAD is not on a named branch"}`);
    return false;
  }
  await dispatch(name, slug, branch, lanes.map((lane) => LANES.get(lane)!), (index) => appendFileSync(startedFile, `${lanes[index] ?? ""}\n`));
  return true;
}

async function measure(targets: readonly string[], inputs: readonly string[]): Promise<boolean> {
  const branch = currentBranch();
  const { name, slug } = remote();
  const refusal = measureRefusal(branch, targets);
  const findings = refusal === null ? privateFindings(publishedCommits(name), homedir()) : [];
  if (refusal !== null || findings.length > 0 || branch === null) {
    say(`REFUSED: ${refusal ?? findings.join("\n   ")}`);
    return false;
  }
  const target = targets[0] ?? "";
  const lane = LANES.get(target) ?? { workflow: target, inputs: [] };
  say(`MEASURE: no receipt, no rules, no tests and no compile stage; only what the push publishes was checked. One workflow.`);
  await dispatch(name, slug, branch, [{ workflow: lane.workflow, inputs: [...lane.inputs, ...inputs] }], () => {});
  return true;
}

if (import.meta.main) {
  try {
    const parsed = parseArguments(process.argv.slice(2));
    const done = parsed.command === "test" ? testFiles(parsed.files)
      : parsed.command === "check" ? check(parsed.cures, parsed.withoutRules)
        : parsed.command === "start" ? await start(parsed.lanes) : await measure(parsed.lanes, parsed.inputs);
    process.exitCode = done ? 0 : 1;
  } catch (error: unknown) {
    process.stderr.write(`HOSTED_START_ERROR ${error instanceof Error ? error.message : String(error)}\n`);
    process.exitCode = 1;
  }
}
