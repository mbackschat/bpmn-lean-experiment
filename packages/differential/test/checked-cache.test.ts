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
 *
 * Every index row has a hand-built mutant (`checked-cache-mutant.ts`) that drops one writer's erase from it, and a
 * witness that reaches the writer: the same build must run the witness clean and flag the mutant on that index, at the
 * micro-step that made the change. The corpus never removes a compensation run that holds a running context, so
 * `holders`' witness is a hand-built state checked in full. The dropped erases of `tokensIn` and `holders` change no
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

/** A program of this folder in its own process, after the loaders `imports` (`--import`). */
async function program(imports: readonly string[], file: string, args: readonly string[], env: NodeJS.ProcessEnv = {}): Promise<string> {
  const { stdout } = await runCommand(process.execPath, [...imports.flatMap((loader) => ["--import", here(loader)]), here(file), ...args], {
    cwd: projectRoot, env: { ...process.env, ...env }, timeoutMs: pipelineTestTimeoutMs(),
  });
  return stdout;
}

let directory = "";
const file = (name: string): string => path.join(directory, name);

before(async () => {
  directory = await mkdtemp(path.join(tmpdir(), "bpmn-checked-cache-"));
  await program([], "./key-order-cases.ts", ["cases", file("cases.json")]);
}, { timeout: pipelineTestTimeoutMs() });

after(async () => { await rm(directory, { recursive: true, force: true }); });

/** The cases (the named scenarios' only, when given) through the TypeScript kernel, in the build `imports` loads. */
async function answers(imports: readonly string[], name: string, scenarios: readonly string[] = [], env: NodeJS.ProcessEnv = {}): Promise<CheckedRun> {
  await program(imports, "./checked-cache-run.ts", ["answers", file("cases.json"), file(name), ...scenarios], env);
  return JSON.parse(await readFile(file(name), "utf8")) as CheckedRun;
}

const checkedBuild = ["./checked-cache.ts"];

test("the checked build finds no violation in the corpus and answers every case byte-identically to the normal build", {
  timeout: pipelineTestTimeoutMs(),
}, async () => {
  const normal = await answers([], "normal.json");
  const checked = await answers(checkedBuild, "checked.json");
  assert.deepEqual([normal.steps, normal.starts, normal.commits], [0, 0, 0], "the normal build observed a run");
  assert.ok(checked.steps >= checked.scenarios.length && checked.starts > 0 && checked.commits > 0, "the checked build did not take");
  assert.deepEqual(checked.flagged, [], `${String(checked.violations)} violations in the corpus`);
  assert.deepEqual(checked.scenarios, normal.scenarios, "the builds ran different case lists");
  const differing = normal.digests.flatMap((digest, index) => digest === checked.digests[index] ? [] : [normal.scenarios[index]]);
  assert.deepEqual(differing, [], "the check changed an answer");
});

const freshState = (): State => kernel.initial("i", []);

test("the field table covers every state field and index row of the Lean state", async () => {
  assert.deepEqual(fieldTableGaps(freshState(), await readFile(fieldsLeanPath, "utf8")), []);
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

/** The input that reaches each index's writer: a corpus scenario, or the hand-built run of `checked-cache-run.ts`. */
const witnesses: Readonly<Record<string, string | null>> = {
  "Kernel.State.tokensIn": "scenarios/open-rows/signal-throw-literal/throw-interrupts-own-region.scenario.json",
  "Kernel.State.busyCount": "scenarios/activity-boundary-message/message-wins.scenario.json",
  "Kernel.Compensations.holders": null,
};

for (const row of indexRows) {
  test(`the checked build flags a mutant that drops an erase of ${row.lean} and runs its witness clean otherwise`, {
    timeout: pipelineTestTimeoutMs(),
  }, async () => {
    const witness = witnesses[row.lean];
    if (witness === undefined) assert.fail(`no mutant witness for the index ${row.lean}`);
    const mutant = { CHECKED_CACHE_MUTANT: row.lean };
    if (witness === null) {
      const read = (stdout: string): { afterPut: number; afterRemove: { row: string }[] } => JSON.parse(stdout) as never;
      assert.deepEqual(read(await program([], "./checked-cache-run.ts", ["compensation-witness"])), { afterPut: 0, afterRemove: [] });
      const mutated = read(await program(["./checked-cache-mutant.ts"], "./checked-cache-run.ts", ["compensation-witness"], mutant));
      assert.deepEqual(mutated.afterRemove.map((violation) => violation.row), [row.lean]);
      return;
    }
    const clean = await answers(checkedBuild, `${row.lean}-clean.json`, [witness]);
    assert.ok(clean.steps > 0 && clean.violations === 0, "the witness is not clean in the checked build");
    const mutated = await answers([...checkedBuild, "./checked-cache-mutant.ts"], `${row.lean}-mutant.json`, [witness], mutant);
    assert.ok(mutated.flagged.some((one) => one.found.some(({ row: flagged, at }) => flagged === row.lean && at === "micro-step")),
      `the checked build did not flag the dropped erase of ${row.lean} at the micro-step that made it`);
  });
}
