/**
 * The checked-cache build of the TypeScript kernel (KD7, KD8): every index of the state stays coherent with the content
 * it summarizes. Loading `checked-cache.ts` first puts a checking `registry.js` and `step.js` in place of the kernel's,
 * so every micro-step's change to each index is compared with its law's change, and every index in full at each input's
 * start and commit (`checked-cache-check.ts`). Lean proves the same coherence (`Proofs.Step.registered_stepKeeps`).
 *
 * The corpus is every discovered scenario the reader admits (`key-order-cases.ts`), run once as built and once checked:
 * no violation, and the checked answers byte-identical, compared by sha256, as a check that changes an answer is not an
 * observer. A violation here is a kernel defect, never a check to adjust. The build observes only what it runs, so a
 * normal run must report no observation and a checked one some, as a loader that did not take would otherwise agree.
 * The corpus runs in contiguous shards, each build in its own short-lived process per shard, and its processes run under
 * an old-space cap: one process over the whole corpus let V8's old space grow to about 1 GB before it compacted, which
 * with the test runner's processes passed the lane's 2,048 MiB memory brake (2026-11-30).
 *
 * Every index row, the reach reports' check (`reportViolations`) and the offer queue's check (`quiescent`) has a
 * hand-built mutant (`checked-cache-mutant.ts`) that drops one writer's upkeep of it, and a witness that reaches the
 * writer: the same build must run the witness clean and flag the mutant on that index, at the micro-step that made the
 * change, or for the offer queue at the quiescent point that read it. No corpus case offers again a join slot refused
 * earlier in its closure, so the offer queue's witness is the hand-built model of `checked-cache-run.ts`. The corpus never removes a compensation run that holds a running context, so
 * `holders`' witness, and `resumes`' and `triggers`', is a hand-built state checked in full, its run holding a context and a resume. The dropped erases of `tokensIn` and `holders` change no
 * answer of the corpus (spike S13g, 2026-11-30), which only this check sees. `fieldTableGaps` fails a state field or Lean
 * index row that has no row or check here.
 */
import assert from "node:assert/strict";
import { mkdtemp, readFile, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import path from "node:path";
import { after, before, test } from "node:test";
import { fileURLToPath } from "node:url";

import { pipelineTestTimeoutMs } from "../../../scripts/pipeline-budget.ts";
import { runCommand } from "../../../scripts/run-command.ts";
import type { State } from "../../kernel/src/state.ts";
import { checkStep, fieldTableGaps, indexRows } from "./checked-cache-check.ts";
import { state as kernel } from "./checked-cache-kernel.ts";
import type { CheckedRun } from "./checked-cache-run.ts";
import { projectRoot } from "./pipeline-target-support.ts";

const here = (file: string): string => fileURLToPath(new URL(file, import.meta.url));
const fieldsLeanPath = path.join(projectRoot, "Kernel", "Laws", "State", "Fields.lean");

/** How a program of this folder runs: its Node `flags`, the loaders it `imports` (`--import`) and its extra `env`. */
interface Launch { readonly imports?: readonly string[]; readonly env?: NodeJS.ProcessEnv; readonly flags?: readonly string[] }

/** A program of this folder in its own process, launched as `launch` says. */
async function program(file: string, args: readonly string[], { imports = [], env = {}, flags = [] }: Launch = {}): Promise<string> {
  const { stdout } = await runCommand(process.execPath, [...flags, ...imports.flatMap((loader) => ["--import", here(loader)]), here(file), ...args], {
    cwd: projectRoot, env: { ...process.env, ...env }, timeoutMs: pipelineTestTimeoutMs(),
  });
  return stdout;
}

/**
 * The old-space cap of the corpus processes, in MiB, so V8 compacts at it rather than growing its old space on past
 * 1 GB. The automatic-loop cases (`open-rows/cycle-compositions`) run 100,000 micro-steps each and sit in one shard
 * whatever the shard count. Measured on 2026-11-30, the checked build's process on that shard peaked at 0.71 GiB under
 * this cap and at 1.23 GiB without it, at no more CPU time, and discovery's at 0.60 GiB against 0.95 GiB, at 2 s more.
 * The corpus's live data after compaction was 0.23-0.44 GB (`--trace-gc`, same day), so a case that outgrows the cap ends
 * its process with an out-of-memory failure, never a wrong answer.
 */
const oldSpaceMiB = 768;
const capped = [`--max-old-space-size=${String(oldSpaceMiB)}`];

let directory = "";
const file = (name: string): string => path.join(directory, name);

before(async () => {
  directory = await mkdtemp(path.join(tmpdir(), "bpmn-checked-cache-"));
  await program("./key-order-cases.ts", ["cases", file("cases.json")], { flags: capped });
}, { timeout: pipelineTestTimeoutMs() });

after(async () => { await rm(directory, { recursive: true, force: true }); });

/** The cases (the named scenarios' only, when given) through the TypeScript kernel, in the build `imports` loads. */
async function answers(imports: readonly string[], name: string, scenarios: readonly string[] = [], env: NodeJS.ProcessEnv = {}): Promise<CheckedRun> {
  await program("./checked-cache-run.ts", ["answers", file("cases.json"), file(name), ...scenarios], { imports, env });
  return JSON.parse(await readFile(file(name), "utf8")) as CheckedRun;
}

const checkedBuild = ["./checked-cache.ts"];

/** The shards of the corpus, each run in the normal and then the checked build before the next. */
const corpusShards = 4;

/** The `index`th of the corpus's shards through the TypeScript kernel, in the build `imports` loads. */
async function shardAnswers(imports: readonly string[], name: string, index: number): Promise<CheckedRun> {
  await program("./checked-cache-run.ts", ["shard", file("cases.json"), file(name), String(index), String(corpusShards)], { imports, flags: capped });
  return JSON.parse(await readFile(file(name), "utf8")) as CheckedRun;
}

test("the checked build finds no violation in the corpus and answers every case byte-identically to the normal build", {
  timeout: pipelineTestTimeoutMs(),
}, async () => {
  const taken = { scenarios: 0, steps: 0, starts: 0, commits: 0, offers: 0, violations: 0 };
  const flagged: CheckedRun["flagged"][number][] = [], differing: string[] = [];
  let total = -1;
  for (let index = 0; index < corpusShards; index += 1) {
    const normal = await shardAnswers([], `normal-${String(index)}.json`, index);
    const checked = await shardAnswers(checkedBuild, `checked-${String(index)}.json`, index);
    assert.deepEqual([normal.steps, normal.starts, normal.commits, normal.offers], [0, 0, 0, 0], "the normal build observed a run");
    assert.deepEqual(checked.scenarios, normal.scenarios, "the builds ran different case lists");
    assert.ok(total === -1 || total === checked.total, "the shards ran different case files");
    total = checked.total;
    differing.push(...normal.digests.flatMap((digest, at) => digest === checked.digests[at] ? [] : [normal.scenarios[at]!]));
    flagged.push(...checked.flagged);
    taken.scenarios += checked.scenarios.length;
    taken.steps += checked.steps;
    taken.starts += checked.starts;
    taken.commits += checked.commits;
    taken.offers += checked.offers;
    taken.violations += checked.violations;
  }
  assert.equal(taken.scenarios, total, "the shards did not take every case once");
  assert.ok(taken.steps >= taken.scenarios && taken.starts > 0 && taken.commits > 0 && taken.offers > 0, "the checked build did not take");
  assert.deepEqual(flagged, [], `${String(taken.violations)} violations in the corpus`);
  assert.deepEqual(differing, [], "the check changed an answer");
});

const freshState = (): State => kernel.initial("i", []);

test("the field table covers every state field and index row of the Lean state", async () => {
  assert.deepEqual(fieldTableGaps(freshState(), await readFile(fieldsLeanPath, "utf8")), []);
});

// A fresh state leaves the compensation records' maps empty, so the first test cannot see them; one entry each makes
// their key orders required.
test("the field table orders the compensation records' keyed families", async () => {
  const state = freshState();
  const tree = (key: unknown, value: unknown): unknown => kernel.orderedInsert(null, key, value, () => 0);
  const holding = { ...state, slots: { ...state.slots, compensation: {
    ...state.slots.compensation, retained: tree(1, { completion: 1 }), touchedRetained: tree(1, true),
    retainedIn: tree("s", tree(1, true)),
  } } } as State;
  assert.deepEqual(fieldTableGaps(holding, await readFile(fieldsLeanPath, "utf8")), []);
});

test("the field table names a state field no Lean row classifies and a Lean index row nothing checks", async () => {
  const fieldsLean = await readFile(fieldsLeanPath, "utf8");
  const state = freshState();
  assert.deepEqual(fieldTableGaps({ ...state, shadow: null } as State, fieldsLean), ["no Lean row: Kernel.State.shadow"]);
  assert.deepEqual(fieldTableGaps({ ...state, slots: { ...state.slots, shadow: [] } } as State, fieldsLean), ["no Lean row: Kernel.FeatureSlots.shadow"]);
  assert.deepEqual(fieldTableGaps({ ...state, slots: { ...state.slots, compensation: { ...state.slots.compensation, shadow: [] } } } as State, fieldsLean),
    ["no Lean row: Kernel.Compensations.shadow"]);
  const extraIndex = "⟨``Kernel.State.shadow, .index [``Kernel.State.queuedTokens] fun state => state⟩";
  assert.deepEqual(fieldTableGaps(state, `${fieldsLean}\n${extraIndex}`), ["no check: Kernel.State.shadow"]);
});

test("the field table names an ordered map without a key order, a map its entries hold, and a key order of no field", async () => {
  const fieldsLean = await readFile(fieldsLeanPath, "utf8");
  const state = freshState();
  // A one-entry map: an insert into the empty map compares no keys.
  const tree = (key: unknown, value: unknown): unknown => kernel.orderedInsert(null, key, value, () => 0);
  assert.deepEqual(fieldTableGaps({ ...state, shadow: tree("k", 1) } as State, fieldsLean),
    ["no Lean row: Kernel.State.shadow", "no key order: shadow"]);
  assert.deepEqual(fieldTableGaps({ ...state, slots: { ...state.slots, compensation: { ...state.slots.compensation, shadow: tree("k", 1) } } } as State, fieldsLean),
    ["no Lean row: Kernel.Compensations.shadow", "no key order: slots.compensation.shadow"]);
  assert.deepEqual(fieldTableGaps({ ...state, scopeOrdinals: tree({ parent: "", element: "S" }, tree("k", 1)) } as State, fieldsLean),
    ["no key order: scopeOrdinals[]"]);
  const { idled: _idled, ...withoutIdled } = state;
  assert.deepEqual(fieldTableGaps(withoutIdled as State, fieldsLean), ["key order of no field: idled", "key order of no field: idled[]"]);
  // The delta refuses a changed map whose key order it has no entry for, rather than guessing one from its keys.
  assert.throws(() => checkStep({ ...state, shadow: null } as State, { ...state, shadow: tree("k", 1) } as State),
    /no key order for the ordered map at shadow/u);
});

/**
 * The input that reaches each index's writer: a corpus scenario, the hand-built compensation run of
 * `checked-cache-run.ts` (`null`), or its program of the name given.
 */
const witnesses: Readonly<Record<string, string | null>> = {
  "Kernel.State.tokensIn": "scenarios/open-rows/signal-throw-literal/throw-interrupts-own-region.scenario.json",
  "Kernel.State.busyCount": "scenarios/activity-boundary-message/message-wins.scenario.json",
  "Kernel.State.owners": "scenarios/embedded-subprocess-completion/a-then-b.scenario.json",
  "Kernel.State.attached": "scenarios/activity-boundary-message/message-wins.scenario.json",
  "Kernel.State.refs": "scenarios/activity-boundary-message/message-wins.scenario.json",
  "Kernel.State.elements": "scenarios/activity-boundary-message/message-wins.scenario.json",
  "Kernel.State.reachIn": "scenarios/embedded-subprocess-completion/a-then-b.scenario.json",
  "Kernel.State.offerRounds": "scenarios/parallel-fork-join/a-then-b.scenario.json",
  "Kernel.State.calledIn": "scenarios/called-process-call-activity/scenario.json",
  "Kernel.FeatureSlots.parkedIndex": "scenarios/parallel-fork-join/a-then-b.scenario.json",
  "Kernel.MultiInstanceRecord.begun": "scenarios/parallel-multi-instance/all.scenario.json",
  "Kernel.MultiInstanceRecord.completed": "scenarios/parallel-multi-instance/all.scenario.json",
  "Kernel.MultiInstanceRecord.terminated": "termination-witness",
  "Kernel.MultiInstanceRecord.active": "scenarios/parallel-multi-instance/all.scenario.json",
  "Kernel.Compensations.holders": null,
  "Kernel.Compensations.resumes": null,
  "Kernel.Compensations.triggers": null,
  "Kernel.Compensations.retainedIn": "scenarios/open-rows/transaction-and-error-exits/error-end-in-subprocess.scenario.json",
  "Kernel.State.reporting": "scenarios/root-parallel-forks/onboarding-documents-first.scenario.json",
  "Kernel.Step.readyIndexed": "offer-witness",
  "Kernel.Compensations.removeReach": "resume-witness",
};

for (const row of [...indexRows, { lean: "Kernel.State.reporting" }, { lean: "Kernel.Step.readyIndexed" },
  { lean: "Kernel.Compensations.removeReach" }]) {
  test(`the checked build flags a mutant that drops a writer's upkeep of ${row.lean} and runs its witness clean otherwise`, {
    timeout: pipelineTestTimeoutMs(),
  }, async () => {
    const witness = witnesses[row.lean];
    if (witness === undefined) assert.fail(`no mutant witness for the index ${row.lean}`);
    const mutant = { CHECKED_CACHE_MUTANT: row.lean };
    if (witness === null) {
      const read = (stdout: string): { afterPut: number; afterRemove: { row: string }[] } => JSON.parse(stdout) as never;
      assert.deepEqual(read(await program("./checked-cache-run.ts", ["compensation-witness"])), { afterPut: 0, afterRemove: [] });
      const mutated = read(await program("./checked-cache-run.ts", ["compensation-witness"], { imports: ["./checked-cache-mutant.ts"], env: mutant }));
      assert.deepEqual(mutated.afterRemove.map((violation) => violation.row), [row.lean]);
      return;
    }
    if (witness === "termination-witness") {
      const read = (stdout: string): { afterBegin: number; afterTermination: { row: string }[] } => JSON.parse(stdout) as never;
      assert.deepEqual(read(await program("./checked-cache-run.ts", [witness])), { afterBegin: 0, afterTermination: [] });
      const mutated = read(await program("./checked-cache-run.ts", [witness], { imports: ["./checked-cache-mutant.ts"], env: mutant }));
      assert.deepEqual(mutated.afterTermination.map((violation) => violation.row), [row.lean]);
      return;
    }
    if (witness === "resume-witness") {
      const read = (stdout: string): { marked: number } => JSON.parse(stdout) as never;
      assert.equal(read(await program("./checked-cache-run.ts", [witness])).marked, 1, "the resume witness's scope occurrence is not pending");
      const mutated = read(await program("./checked-cache-run.ts", [witness], { imports: ["./checked-cache-mutant.ts"], env: mutant }));
      assert.equal(mutated.marked, 0, "the resume mutant still leaves the scope occurrence pending");
      return;
    }
    if (witness === "offer-witness") {
      const read = (stdout: string): { offers: number; found: { row: string; at: string }[] } => JSON.parse(stdout) as never;
      const clean = read(await program("./checked-cache-run.ts", [witness], { imports: checkedBuild }));
      assert.ok(clean.offers > 0 && clean.found.length === 0, "the offer witness is not clean in the checked build");
      const mutated = read(await program("./checked-cache-run.ts", [witness], { imports: [...checkedBuild, "./checked-cache-mutant.ts"], env: mutant }));
      assert.ok(mutated.found.some(({ row: flagged, at }) => flagged === row.lean && at === "quiescent"),
        `the checked build did not flag the offer queue's dropped marks at a quiescent point`);
      return;
    }
    const clean = await answers(checkedBuild, `${row.lean}-clean.json`, [witness]);
    assert.ok(clean.steps > 0 && clean.violations === 0, "the witness is not clean in the checked build");
    const mutated = await answers([...checkedBuild, "./checked-cache-mutant.ts"], `${row.lean}-mutant.json`, [witness], mutant);
    assert.ok(mutated.flagged.some((one) => one.found.some(({ row: flagged, at }) => flagged === row.lean && at === "micro-step")),
      `the checked build did not flag the dropped erase of ${row.lean} at the micro-step that made it`);
  });
}
