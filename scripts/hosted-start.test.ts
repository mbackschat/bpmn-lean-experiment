/**
 * The decisions of `hosted-start.ts`, fed with data: nothing here asks GitHub, reads this checkout's history, pushes or
 * starts anything. The private-looking strings are assembled from parts, so that this file passes the check it tests.
 */
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { existsSync, readFileSync, readdirSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import {
  COMPILE_JOB,
  COMPILE_STEP,
  EVIDENCE_WORKFLOW,
  LANES,
  compiled,
  cureGaps,
  evidenceRefusal,
  failedJobs,
  githubRemote,
  hostedDispatch,
  measureRefusal,
  parseArguments,
  publishes,
  startRefusal,
  startedRun,
  stateDirectory,
  unansweredRuns,
  uncommitted,
  workflowCovers,
  type Host,
  type Run,
  type ShownRun,
  type StartState,
} from "./hosted-start.ts";
import { parseCommits, privateFindings, publishedAddresses } from "./hosted-start-publication.ts";
import { GENERATORS, GITHUB_ONLY, LEFT_OUT, RULE_TESTS, UNCHECKED_GENERATORS, compiledNeed, isTestFile, ruleProcesses, unprovenTests } from "./hosted-start-tests.ts";

const read = (file: string): string => readFileSync(fileURLToPath(new URL(`../${file}`, import.meta.url)), "utf8");
const at = (...parts: string[]): string => ["", ...parts].join("/");
const author = "dev@example.org";
const published = new Set([author, "other@example.org"]);

const commit = (changes: Partial<ReturnType<typeof parseCommits>[number]> = {}) =>
  ({ sha: "a".repeat(40), authorEmail: author, committerEmail: author, message: "feat: x", addedLines: [], ...changes });

test("a change holds no address that was never published here, no author's address in a file, local path or key", () => {
  assert.deepEqual(privateFindings([commit({ addedLines: [{ file: "a.ts", line: "const p = \"/opt/x\";" }] })], at("Users", "dev"), published), []);
  const found = (changes: Parameters<typeof commit>[0]) => privateFindings([commit(changes)], at("data", "people", "dev"), published);
  const line = (text: string) => ({ addedLines: [{ file: "a.md", line: text }] });
  for (const changes of [{ authorEmail: "new@example.org" }, { committerEmail: "new@example.org" }]) {
    assert.match(found(changes).join(), /never been published here/u, JSON.stringify(changes));
  }
  assert.equal(found({ committerEmail: "other@example.org" }).length, 0);
  // GitHub makes these for publication: the evidence workflow commits as the first, and GitHub's own merges as the second.
  const bot = ["41898282+github-actions[bot]", "users.noreply.github.com"].join("@");
  assert.equal(found({ authorEmail: bot, committerEmail: bot }).length, 0);
  assert.equal(found({ committerEmail: ["noreply", "github.com"].join("@") }).length, 0);
  for (const text of [
    at("Users", "dev", "x"), at("private", "tmp", "claude"), at("var", "folders", "x"), `C:\\${"Users"}\\dev`, at("data", "people", "dev", "x"),
    ["-----BEGIN", "RSA PRIVATE", "KEY-----"].join(" "), ["-----BEGIN", "CERTIFICATE-----"].join(" "), `gh${"p_"}${"a1".repeat(18)}`,
    `mail ${author}`,
  ]) assert.equal(found(line(text)).length, 1, text);
  assert.equal(found(line("mail someone@example.org")).length, 0, "an address that no commit carries is part of the file");
  assert.equal(privateFindings([commit(line(`from ${bot}`))], "/root", new Set([author, bot])).length, 0);
  assert.equal(found({ message: `fix: x\n\nseen in ${at("home", "dev", "x")}` }).length, 1);
  // A path under a container's home directory is part of a Dockerfile, not of the computer that wrote it.
  assert.equal(found(line(at("home", "node", "app"))).length, 0);
  assert.equal(privateFindings([commit(line(`gh${"p_"}${"a1".repeat(18)}`))], "/root", published).join().includes("a1a1"), false, "a finding never repeats the key");
});

test("the published addresses are those of the authors and committers of the remote's mainline", () => {
  const asked: string[] = [];
  const git = (...args: string[]) => {
    asked.push(args.join(" "));
    return args[0] === "for-each-ref" ? "ref\n" : "a@example.org\nc@example.org\na@example.org\n\n";
  };
  assert.deepEqual([...publishedAddresses(git, "hub")], ["a@example.org", "c@example.org"]);
  assert.ok(asked.every((words) => words.endsWith("refs/remotes/hub/main")), asked.join("; "));
  assert.throws(() => publishedAddresses(() => "", "hub"), /no main branch of hub/u);
});

test("the commits of a patch log keep their message and the lines that each file gained", () => {
  const log = `\u0001${"b".repeat(40)}\u0000a@x\u0000c@x\u0000fix: y\n\nbody\n\u0000\ndiff --git a/x b/x\n--- a/x\n+++ b/x\n@@ -1 +1,2 @@\n-old\n+new\n++++more\ndiff --git a/y b/y\n--- /dev/null\n+++ b/y\n@@ -0,0 +1 @@\n+z\n`
    + `\u0001${"c".repeat(40)}\u0000a@x\u0000c@x\u0000empty\n\u0000\n`;
  assert.deepEqual(parseCommits(log), [
    { sha: "b".repeat(40), authorEmail: "a@x", committerEmail: "c@x", message: "fix: y\n\nbody\n", addedLines: [{ file: "x", line: "new" }, { file: "x", line: "+++more" }, { file: "y", line: "z" }] },
    { sha: "c".repeat(40), authorEmail: "a@x", committerEmail: "c@x", message: "empty\n", addedLines: [] },
  ]);
});

/** A history `1 - 2 - 3 - 4` with a side commit `9` that HEAD does not contain. */
const contained = new Set(["1", "2", "3", "4"]);
const isAncestor = (a: string, b: string): boolean => a === b || (a !== "9" && b !== "9" && Number(a) < Number(b));
const run = (databaseId: number, headSha: string, conclusion: string, changes: Partial<Run> = {}): Run =>
  ({ databaseId, headSha, conclusion, status: "completed", workflowName: "Verify", headBranch: "x", event: "workflow_dispatch", createdAt: `2026-01-01T00:${String(databaseId).padStart(2, "0")}:00Z`, ...changes });

test("a red run of a contained commit is open until a later green run of its workflow answers it", () => {
  const open = (runs: readonly Run[]) => unansweredRuns(runs, contained, isAncestor).map(({ databaseId }) => databaseId);
  assert.deepEqual(open([run(1, "2", "failure"), run(2, "3", "success")]), []);
  assert.deepEqual(open([run(1, "2", "failure"), run(2, "2", "success")]), []);
  assert.deepEqual(open([run(2, "3", "failure"), run(1, "4", "success")]), [2], "an earlier green answers nothing");
  assert.deepEqual(open([run(1, "3", "failure"), run(2, "2", "success")]), [1], "a green of an older commit answers nothing");
  assert.deepEqual(open([run(1, "2", "failure"), run(2, "3", "success", { workflowName: "Other" })]), [1]);
  assert.deepEqual(open([run(1, "2", "failure"), run(2, "9", "success")]), [1], "a green that HEAD does not contain answers nothing");
  assert.deepEqual(open([run(1, "2", "failure"), run(2, "3", "success", { event: "pull_request" })]), [1], "a pull request's run may skip jobs");
  assert.deepEqual(open([run(1, "9", "failure")]), []);
  assert.deepEqual(open([run(1, "2", "cancelled"), run(2, "2", "timed_out"), run(3, "2", "skipped"), run(4, "2", "", { status: "in_progress" })]), [2]);
  const jobs = ["success", "skipped", "neutral", "cancelled", "failure", "timed_out"].map((conclusion) => ({ name: conclusion, conclusion }));
  assert.deepEqual(failedJobs([...jobs, { name: "verify-complete", conclusion: "failure" }]), ["failure", "timed_out"]);
});

test("a red run is cured by later commits, one for each failed job and in what the workflow covers, or with a reason", () => {
  const gaps = (commits: readonly string[], jobs: number, reason: string | null = null, touches: (commit: string) => boolean = () => true) =>
    cureGaps(run(1, "2", "failure"), { commits, reason }, jobs, contained, isAncestor, touches);
  assert.equal(gaps(["3"], 1), null);
  assert.equal(gaps(["3", "4"], 2), null);
  assert.match(gaps(["3"], 2) ?? "", /2 failed job/u);
  assert.match(gaps(["3", "3"], 2) ?? "", /2 failed job/u, "one commit named twice is one commit");
  assert.equal(gaps(["3"], 2, "one mistake broke both"), null);
  assert.match(gaps([], 0, "x") ?? "", /cure/u, "a run that names no failed job still needs one cure");
  assert.match(gaps(["3"], 1, null, () => false) ?? "", /3 touches no file/u);
  assert.match(gaps(["3", "4"], 2, null, (commit) => commit === "3") ?? "", /4 touches no file/u);
  assert.equal(gaps(["3"], 1, "the runner was full", () => false), null);
  assert.match(gaps(["9"], 1, "x") ?? "", /not contained/u);
  assert.match(gaps(["1"], 1, "x") ?? "", /already part/u);
  assert.match(gaps(["2"], 1, "x") ?? "", /already part/u);
});

test("a workflow covers the files that start its jobs", () => {
  const covers = (workflow: string, file: string) => workflowCovers(workflow, read(`.github/workflows/${workflow}`), file);
  assert.equal(covers("verify.yml", "packages/kernel/src/step.ts"), true);
  assert.equal(covers("verify.yml", "platform/apps/web/src/app.tsx"), false);
  assert.equal(covers("ui-quality.yml", "platform/apps/web/src/app.tsx"), true);
  assert.equal(covers("ui-quality.yml", "packages/kernel/src/step.ts"), false);
  // Every workflow of the repository can be asked.
  for (const name of readdirSync(fileURLToPath(new URL("../.github/workflows/", import.meta.url)))) assert.doesNotThrow(() => covers(name, "docs/PLAN.md"), name);
  assert.equal(workflowCovers("gone.yml", null, "a"), true, "a removed workflow cannot be run again");
});

test("a changed test counts only when it ran green in this content, here or hosted, or only GitHub can run it", () => {
  const blobs: Record<string, string> = { "4:packages/a/test/a.test.ts": "new", "3:packages/a/test/a.test.ts": "new", "2:packages/a/test/a.test.ts": "old" };
  const blobAt = (commitId: string, file: string): string | null => blobs[`${commitId}:${file}`] ?? (commitId === "4" ? "head" : null);
  const prove = (changed: readonly string[], records: readonly { blob: string; file: string }[] = [], hosted: Record<string, string[]> = {}, ranNow: string[] = []) =>
    unprovenTests({
      changed, head: "4", contained, blobAt, records, hosted: new Map(Object.entries(hosted)), ranNow: new Set(ranNow),
      buildNeed: (name) => name === "packages/a/test/built.test.ts" ? "needs built files" : null,
    });
  const file = "packages/a/test/a.test.ts";
  assert.deepEqual(prove([file]).missing, [file]);
  // A record names a content, not a commit: the clone that ran the test may have rebased or thrown that commit away.
  assert.deepEqual(prove([file], [{ blob: "new", file }]).missing, []);
  assert.deepEqual(prove([file], [{ blob: "old", file }]).missing, [file]);
  // A rule that the same check has just run is not asked for a second time.
  assert.deepEqual(prove([file], [], {}, [file]).missing, []);
  assert.deepEqual(prove([file], [], { "verify.yml": ["3"] }).missing, []);
  assert.deepEqual(prove([file], [], { "verify.yml": ["2", "9"] }).missing, [file]);
  assert.deepEqual(prove([file], [], { "platform-quality.yml": ["3"] }).missing, [file], "that workflow does not run it");
  for (const [other, workflow] of [["platform/a/test/b.test.ts", "platform-quality.yml"], ["scripts/b.platform-test.ts", "platform-quality.yml"], ["scripts/b.test.ts", "verify.yml"]] as const) {
    assert.deepEqual(prove([other], [], { [workflow]: ["4"] }).missing, [], other);
  }
  const hostedOnly = [
    "packages/a/test/a.temporal-test.ts", "packages/a/test/a.hosted-test.ts", "platform/a/test/postgresql/a.test.ts", "showcase/a/test/b.test.ts",
    "showcase/a/e2e/b.spec.ts", "packages/a/test/built.test.ts",
  ];
  assert.deepEqual(prove(hostedOnly).missing, []);
  assert.equal(prove(hostedOnly).githubOnly.length, hostedOnly.length);
  assert.deepEqual(["a/test/x.test.ts", "a/x.spec.ts", "a/x.temporal-serial-test.ts", "a/x.test.tsx"].filter((path) => !isTestFile(path)), []);
  assert.deepEqual(["a/test/support.ts", "a/test-pipeline.ts", "adoption/x/a.test.ts"].filter(isTestFile), []);
});

test("the rule tests run five files a process, and a named file that does not exist is an error", () => {
  assert.deepEqual(ruleProcesses(["a", "b", "c", "d", "e", "f"], () => true), [["a", "b", "c", "d", "e"], ["f"]]);
  assert.throws(() => ruleProcesses(["a", "gone"], (file) => file !== "gone"), /gone/u);
  const real = (file: string): boolean => existsSync(fileURLToPath(new URL(`../${file}`, import.meta.url)));
  assert.doesNotThrow(() => ruleProcesses(RULE_TESTS, real));
  assert.deepEqual([...GITHUB_ONLY.keys()].filter((file) => !real(file)), []);
  assert.equal(new Set(RULE_TESTS).size, RULE_TESTS.length);
});

const ready: StartState = {
  lanes: ["showcase"], branch: "integrate/next-1", receipt: true, compileGreen: false, compilesEverything: true, openPullRequest: false, started: new Map(),
};

test("a lane starts only for a checked commit on a branch of its own, the compile lane first and each once", () => {
  assert.equal(startRefusal(ready), null);
  assert.equal(startRefusal({ ...ready, lanes: ["verify", "platform"], compileGreen: true }), null);
  const refuses = (changes: Partial<StartState>, pattern: RegExp) => assert.match(startRefusal({ ...ready, ...changes }) ?? "", pattern, JSON.stringify(changes));
  refuses({ receipt: false }, /receipt/u);
  refuses({ lanes: [] }, /names no lane/u);
  refuses({ lanes: ["nope"] }, /unknown lane/u);
  refuses({ lanes: ["verify", "verify"], compileGreen: true }, /twice/u);
  refuses({ lanes: ["verify"] }, /compile lane .* not green/u);
  refuses({ lanes: ["showcase", "verify"] }, /alone/u);
  refuses({ lanes: ["showcase", "verify"], compileGreen: true }, /alone/u);
  refuses({ compilesEverything: false }, /check:all-types/u);
  refuses({ branch: null }, /named branch/u);
  refuses({ branch: "main" }, /main/u);
  refuses({ branch: "tracks-c" }, /track branch/u);
  // A push to a branch with an open pull request starts every lane at once, before any compile stage is green.
  refuses({ openPullRequest: true }, /pull request/u);
  refuses({ started: new Map([["showcase", run(1, "2", "success")]]) }, /already/u);
});

test("a lane counts as started once GitHub lists a run of it for the commit", () => {
  const jobs = (replaced: string) => () => [{ name: "replace CIB evidence (shard 1 of 4)", conclusion: replaced }];
  const started = (lane: string, runs: readonly Run[], replaced = "skipped") => startedRun(lane, runs, jobs(replaced))?.databaseId ?? null;
  assert.equal(started("showcase", []), null);
  for (const conclusion of ["success", "failure", "cancelled"]) assert.equal(started("showcase", [run(1, "2", conclusion)]), 1, conclusion);
  // A pull request's finished run may have skipped every job; an unfinished one would be cancelled by another.
  assert.equal(started("showcase", [run(1, "2", "success", { event: "pull_request" })]), null);
  assert.equal(started("showcase", [run(1, "2", "", { event: "pull_request", status: "in_progress" })]), 1);
  // Two lanes share verify.yml, and only one of them replaces the CIB evidence.
  assert.equal(started("verify", [run(1, "2", "failure")]), 1);
  assert.equal(started("verify-cib", [run(1, "2", "failure")]), null);
  assert.equal(started("verify", [run(1, "2", "success")], "success"), null);
  assert.equal(started("verify-cib", [run(1, "2", "success")], "success"), 1);
  assert.equal(started("verify-cib", [run(1, "2", "", { status: "queued" })]), 1);
  assert.ok(read(".github/workflows/verify.yml").includes("    name: replace CIB evidence ("), "the job that tells the two apart");
  // Under way it may be the other lane's run, so the refusal says which run it is.
  const under = run(7, "2", "", { status: "in_progress" });
  const refusal = startRefusal({ ...ready, lanes: ["verify-cib"], compileGreen: true, started: new Map([["verify-cib", under]]) }) ?? "";
  assert.match(refusal, /verify-cib \(run 7 of Verify, in_progress\)/u);
  assert.match(startRefusal({ ...ready, started: new Map([["showcase", run(8, "2", "failure")]]) }) ?? "", /showcase \(run 8 of Verify, failure\)/u);
});

/** A GitHub that does what it is asked, with the given answers. */
function stand(answers: Partial<Host> = {}): { host: Host; log: string[] } {
  const log: string[] = [];
  const host: Host = {
    branchTip: () => "abc", remoteTip: () => "abc", runs: () => [], say: (line) => log.push(line),
    push: (sha) => log.push(`push ${sha}`), run: (workflow, inputs) => log.push(`run ${workflow} ${inputs.join()}`.trim()),
    ...answers,
  };
  return { host, log };
}
const two = [{ lane: "platform", workflow: "a.yml", inputs: [] }, { lane: "ui", workflow: "b.yml", inputs: ["x=1"] }];

test("the pushed and dispatched commit is the checked one, and a branch that moved stops the start", () => {
  const { host, log } = stand();
  assert.equal(hostedDispatch(host, "abc", two), true);
  assert.deepEqual(log.filter((line) => /^(?:push|run) /u.test(line)), ["push abc", "run a.yml", "run b.yml x=1"]);
  const moved = stand({ branchTip: () => "def" });
  assert.throws(() => hostedDispatch(moved.host, "abc", two), /moved/u);
  assert.deepEqual(moved.log, [], "nothing is pushed");
  let asked = 0;
  const later = stand({ remoteTip: () => (asked += 1) === 1 ? "abc" : "def" });
  assert.throws(() => hostedDispatch(later.host, "abc", two), /no longer holds/u);
  assert.deepEqual(later.log.filter((line) => line.startsWith("run ")), ["run a.yml"]);
});

test("a dispatch that answers an error is settled by the runs that exist, and the others still start", () => {
  const failing = (runs: Host["runs"]) => {
    const made = stand({ runs });
    const run = made.host.run;
    const host: Host = { ...made.host, run: (workflow, inputs) => { run(workflow, inputs); if (workflow === "a.yml") throw new Error("HTTP 502\nmore"); } };
    return { host, log: made.log };
  };
  let asked = 0;
  const exists = failing((workflow) => workflow === "a.yml" && (asked += 1) > 1 ? [7] : []);
  assert.equal(hostedDispatch(exists.host, "abc", two), true);
  assert.match(exists.log.join("\n"), /platform: .*error.*run 7 exists and counts as started/u);
  assert.ok(exists.log.includes("run b.yml x=1"));
  const none = failing(() => []);
  assert.equal(hostedDispatch(none.host, "abc", two), false);
  assert.match(none.log.join("\n"), /platform: NOT started.*HTTP 502(?!\nmore)/u);
  assert.ok(none.log.includes("run b.yml x=1"));
});

test("the measuring mode starts one workflow that can only read, on a measuring branch", () => {
  const sourceOf = (workflow: string): string | null => workflow === "x.yml" ? "permissions:\n  contents: read\n" : workflow === "w.yml" ? "permissions:\n  packages: write\n" : null;
  const refusal = (branch: string | null, targets: readonly string[], openPullRequest = false) => measureRefusal({ branch, targets, openPullRequest, sourceOf });
  for (const branch of ["measure/a", "trial/a", "probe/a"]) assert.equal(refusal(branch, ["x.yml"]), null);
  for (const branch of [null, "main", "tracks-c", "integrate/next-1", "measured/a", "x/probe/a"]) assert.match(refusal(branch, ["x.yml"]) ?? "", /measure\/\*/u);
  assert.match(refusal("probe/a", []) ?? "", /one workflow/u);
  assert.match(refusal("probe/a", ["x.yml", "x.yml"]) ?? "", /one workflow/u);
  assert.match(refusal("probe/a", ["verify"]) ?? "", /unknown workflow/u);
  assert.match(refusal("probe/a", ["gone.yml"]) ?? "", /unknown workflow/u);
  assert.match(refusal("probe/a", ["w.yml"]) ?? "", /publish/u);
  assert.match(refusal("probe/a", ["x.yml"], true) ?? "", /pull request/u);
});

test("the evidence of a run is asked for only for a green Verify of this branch's commit that replaced it", () => {
  const good: ShownRun = {
    workflowName: "Verify", conclusion: "success", headSha: "abc", headBranch: "integrate/next-1",
    jobs: [{ name: "replace CIB evidence (shard 1 of 4)", conclusion: "success" }],
  };
  const refusal = (changes: Partial<ShownRun>, branch: string | null = "integrate/next-1") => evidenceRefusal({ ...good, ...changes }, branch, "abc");
  assert.equal(refusal({}), null);
  assert.match(refusal({ workflowName: "Product 2 UI quality" }) ?? "", /green Verify/u);
  assert.match(refusal({ conclusion: "failure" }) ?? "", /green Verify/u);
  assert.match(refusal({ headSha: "def" }) ?? "", /not of this branch's commit/u);
  assert.match(refusal({ headBranch: "other" }) ?? "", /not of this branch's commit/u);
  assert.match(refusal({}, null) ?? "", /named branch/u);
  assert.match(refusal({ jobs: [{ name: "replace CIB evidence (shard 1 of 4)", conclusion: "skipped" }] }) ?? "", /replaced no evidence/u);
  assert.match(refusal({ jobs: [] }) ?? "", /replaced no evidence/u);
  assert.match(read(".github/workflows/verify.yml"), /^name: Verify$/mu);
  assert.deepEqual(parseArguments(["start", "--evidence", "12"]), { command: "evidence", run: 12 });
  for (const words of [["start", "--evidence"], ["start", "--evidence", "x"], ["start", "--evidence", "12", "13"]]) assert.throws(() => parseArguments(words), JSON.stringify(words));
});

test("every workflow that can be dispatched is started by the script, or is named here with its reason", () => {
  /** A workflow that the script must not start stands here with its reason. */
  const elsewhere = new Map<string, string>();
  const reached = new Set([...[...LANES.values()].map(({ workflow }) => workflow), EVIDENCE_WORKFLOW]);
  const dispatchable = readdirSync(fileURLToPath(new URL("../.github/workflows/", import.meta.url)))
    .filter((name) => /^(?: {2}workflow_dispatch:|on:.*\bworkflow_dispatch\b)/mu.test(read(`.github/workflows/${name}`)));
  assert.deepEqual(dispatchable.filter((name) => !reached.has(name) && !elsewhere.has(name)), []);
  assert.equal(LANES.get("dependencies")?.workflow, "dependency-security.yml");
  assert.match(read(`.github/workflows/${EVIDENCE_WORKFLOW}`), /^      run_id:$/mu);
});

test("a workflow that may write, or holds a secret of its own, could publish", () => {
  const of = (name: string) => publishes(read(`.github/workflows/${name}`));
  assert.deepEqual(["evaluation-distribution.yml", "cib-evidence-branch.yml", "verify.yml", "platform-quality.yml"].map(of), [true, true, false, false]);
  assert.equal(publishes("permissions: write-all\n"), true);
  assert.equal(publishes("      id-token: write # to sign\n"), true);
  assert.equal(publishes("      actions: write\n"), false);
  assert.equal(publishes("    name:\n      write\n"), false);
  assert.equal(publishes("env:\n  TOKEN: ${{ secrets.NPM_TOKEN }}\n"), true);
  assert.equal(publishes("env:\n  TOKEN: ${{ secrets.GITHUB_TOKEN }}\npermissions:\n  contents: read\n"), false);
});

test("the compile stage is green only when its compile step itself succeeded", () => {
  const jobs = (conclusion: string, step = COMPILE_STEP) => [{ name: COMPILE_JOB, conclusion: "success", steps: [{ name: step, conclusion }] }];
  assert.equal(compiled(jobs("success")), true);
  // The shutdown qualification is a green run of the same workflow that skips the compile step.
  assert.equal(compiled(jobs("skipped")), false);
  assert.equal(compiled(jobs("success", "something else")), false);
  assert.equal(compiled([]), false);
  const workflow = read(`.github/workflows/${LANES.get("showcase")!.workflow}`);
  assert.ok(workflow.includes(`    name: ${COMPILE_JOB}\n`));
  assert.ok(workflow.includes(`- name: ${COMPILE_STEP}\n`));
});

test("every lane names a workflow of the repository and only inputs that it declares", () => {
  for (const [name, { workflow, inputs }] of LANES) {
    const source = read(`.github/workflows/${workflow}`);
    assert.match(source, /^  workflow_dispatch:/mu, name);
    for (const input of inputs) assert.match(source, new RegExp(`^      ${input.split("=")[0]}:$`, "mu"), name);
  }
});

test("the GitHub remote of the checkout is the only one that is ever pushed to or asked", () => {
  const listing = (...remotes: string[][]) => remotes.flatMap(([name, url]) => [`${name}\t${url} (fetch)`, `${name}\t${url} (push)`]).join("\n");
  const archive = ["arch", at("backup", "a.git")];
  for (const url of ["https://github.com/o/r.git", "git@github.com:o/r.git", "ssh://git@github.com/o/r", "https://github.com/o/r/"]) {
    assert.deepEqual(githubRemote(listing(archive, ["hub", url])), { name: "hub", slug: "o/r" }, url);
  }
  assert.deepEqual(githubRemote(listing(["fork", "git@github.com:f/r.git"], ["origin", "git@github.com:o/r.git"])), { name: "origin", slug: "o/r" });
  assert.throws(() => githubRemote(listing(archive)), /no remote on GitHub/u);
  assert.throws(() => githubRemote(listing(["a", "git@github.com:a/r.git"], ["b", "git@github.com:b/r.git"])), /more than one/u);
  assert.throws(() => githubRemote(listing(["a", "https://notgithub.com/a/r.git"])), /no remote on GitHub/u);
});

test("the command line is refused unless every word of it is understood", () => {
  assert.deepEqual(parseArguments(["check", "--cured", "12=abc,def", "--cured", "13=abc: the runner: was full"]),
    { command: "check", cures: new Map([[12, { commits: ["abc", "def"], reason: null }], [13, { commits: ["abc"], reason: "the runner: was full" }]]) });
  assert.deepEqual(parseArguments(["test", "a.test.ts"]), { command: "test", files: ["a.test.ts"] });
  assert.deepEqual(parseArguments(["start", "verify", "platform"]), { command: "start", lanes: ["verify", "platform"] });
  assert.deepEqual(parseArguments(["start", "--measure", "x.yml"]), { command: "measure", lanes: ["x.yml"] });
  for (const words of [
    [], ["push"], ["check", "--force"], ["check", "--without-rules"], ["check", "--cured"], ["check", "--cured", "12"], ["check", "--cured", "x=abc"], ["check", "--cured", "12="], ["check", "--cured", "12=abc:"], ["check", "--cured", "12=abc:  "],
    ["test"], ["test", "a", "b", "c", "d", "e", "f"], ["test", "-x"], ["start", "--force", "verify"], ["start", "verify", "-f", "a=1"], ["start", "--measure", "x.yml", "-f", "a=1"],
  ]) assert.throws(() => parseArguments(words), JSON.stringify(words));
});

test("the records and receipts of a computer are in one place, shared by its checkouts", () => {
  assert.equal(stateDirectory({ XDG_STATE_HOME: at("x", "state") }, at("h", "dev")), at("x", "state", "bpmn-lean-experiment"));
  // A relative value would give every checkout a place of its own.
  for (const env of [{}, { XDG_STATE_HOME: "" }, { XDG_STATE_HOME: "state" }]) {
    assert.equal(stateDirectory(env, at("h", "dev")), at("h", "dev", ".local", "state", "bpmn-lean-experiment"), JSON.stringify(env));
  }
});

test("every change of the tree refuses, but for untracked files below .claude/", () => {
  const status = [" M a.ts", "?? .claude/hooks/x.cjs", "?? new.ts", " M .claude/hooks/y.py", "R  b.ts", "old.ts", "D  c.ts", ""].join("\0");
  assert.deepEqual(uncommitted(status), ["a.ts", "new.ts", ".claude/hooks/y.py", "b.ts", "c.ts"]);
  assert.deepEqual(uncommitted("?? .claude/a\0"), []);
  assert.deepEqual(uncommitted(""), []);
});

test("a test needs a build when its imports, or a path below dist that it names, reach compiled files", () => {
  const packages = new Map([["@x/kernel", { ".": { types: "./dist/index.d.ts", import: "./dist/index.js" }, "./testing": "./dist/testing.js" }]]);
  const files: Record<string, string> = {
    "packages/a/test/direct.test.ts": 'import { x } from "@x/kernel";',
    "packages/a/test/subpath.test.ts": 'const y = await import("@x/kernel/testing");',
    // Node drops a type's import, but keeps the module of an import that names only types between braces.
    "packages/a/test/types.test.ts": 'import type { X } from "@x/kernel";\nlet t: typeof import("@x/kernel");\nexport type { Y } from "@x/kernel";',
    "packages/a/test/braces.test.ts": 'import { type X } from "@x/kernel";',
    "packages/a/test/fixture.test.ts": 'import "./support.js";',
    "packages/a/test/support.ts": 'import "../src/reader.ts";',
    "packages/a/src/reader.ts": 'import "@x/kernel";',
    "packages/a/test/url.test.ts": "await import(new URL(`../dist/${name}.js`, import.meta.url).href);",
    "packages/a/test/joined.test.ts": 'path.join(root, "dist", "x.js");',
    "packages/a/test/relative.test.ts": 'import "../dist/x.js";',
    "platform/a/test/rooted.test.ts": 'path.join(projectRoot, "packages/kernel/dist/state/key.js");',
    // A source that knows where its compiled file is loads nothing by knowing it, and a made-up address is no path here.
    "packages/a/test/free.test.ts": 'import "../src/pure.ts";\nconst url = "file:///x/packages/kernel/dist/a.js";\n// import "@x/kernel";',
    "packages/a/src/pure.ts": 'export const where = new URL("../dist/worker.js", import.meta.url);',
    "scripts/guard.test.ts": 'const fixture = "./dist/law.js";',
  };
  const need = (file: string) => compiledNeed(file, (name) => files[name] ?? null, packages);
  for (const name of ["direct", "subpath", "braces", "fixture", "url", "joined", "relative"]) assert.ok(need(`packages/a/test/${name}.test.ts`), name);
  assert.ok(need("platform/a/test/rooted.test.ts"));
  assert.match(need("packages/a/test/fixture.test.ts") ?? "", /@x\/kernel.*packages\/a\/src\/reader\.ts/u);
  for (const name of ["types", "free"]) assert.equal(need(`packages/a/test/${name}.test.ts`), null, name);
  assert.equal(need("scripts/guard.test.ts"), null, "a script test's fixtures may name what no build makes");
});

test("the list by hand holds only tests whose need for a build no import shows", () => {
  const root = fileURLToPath(new URL("../", import.meta.url));
  const manifests = execFileSync("git", ["ls-files", "-z", "*package.json"], { cwd: root, encoding: "utf8" }).split("\0").filter(Boolean);
  const packages = new Map(manifests.map((file) => JSON.parse(read(file)) as { name: string; exports?: object }).map((manifest) => [manifest.name, manifest.exports ?? {}]));
  const need = (file: string) => compiledNeed(file, (name) => existsSync(path.join(root, name)) ? read(name) : null, packages);
  assert.ok(need("packages/differential/test/schedule-oracle.test.ts"));
  assert.deepEqual([...GITHUB_ONLY.keys()].filter((file) => need(file) !== null), []);
});

test("every script test is a rule of the check or is left out with its reason", () => {
  const all = readdirSync(fileURLToPath(new URL(".", import.meta.url))).filter((name) => /\.(?:platform-)?test\.ts$/u.test(name)).map((name) => `scripts/${name}`);
  assert.deepEqual([...RULE_TESTS, ...[...LEFT_OUT.values()].flat()].toSorted(), all.toSorted());
  for (const name of ["kernel-structure", "build-coverage", "pre-push-selection", "job-time-budget", "test-selection-coverage", "hosted-start"]) {
    assert.ok(RULE_TESTS.includes(`scripts/${name}.test.ts`), name);
  }
});

test("the check runs the generators that can check themselves here and names the others", () => {
  assert.deepEqual(GENERATORS.map(([script]) => script), ["scripts/compose-engine-deployment.ts", "scripts/shape-ledger-register.ts", "scripts/kernel-vocabulary.ts"]);
  for (const [script = ""] of GENERATORS) assert.ok(existsSync(fileURLToPath(new URL(`../${script}`, import.meta.url))), script);
  assert.match(UNCHECKED_GENERATORS, /row-fixtures.*render:corpus-map/u);
});
