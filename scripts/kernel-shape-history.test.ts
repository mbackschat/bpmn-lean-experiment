/**
 * Guard 9's commit-history half (docs/kernel/ARCHITECTURE-SPEC.md#guardrails-against-degradation): the shape-edit report,
 * and the failing rules that an IL record file and a `State`, `FeatureSlots` or `Hooks` field change only in a
 * `kernel-shape` commit after main's merge base. Each rule is held against seeded commits and, as the guard itself,
 * against the branch's history; scripts/kernel-guards.test.ts holds the guards that read the tree.
 */
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";

import { ilRecordCommits, shapeFieldCommits } from "./kernel-guard-report.ts";
import { repositoryRoot } from "./kernel-guard-scan.ts";
import { ilRecordScopeFindings, shapeEditReport, shapeFieldScopeFindings } from "./kernel-rebuild-model.ts";

test("guard 9 reports shape-file edits per branch, marking a kernel-shape commit accepted", () => {
  const report = shapeEditReport([
    { sha: "a".repeat(40), subject: "feat(kernel-shape): widen", files: ["Kernel/State.lean"] },
    { sha: "b".repeat(40), subject: "feat(kernel): quiet edit", files: ["packages/kernel/src/hooks.ts"] },
    { sha: "c".repeat(40), subject: "docs: nothing", files: ["README.md"] },
  ]).join("\n");
  assert.match(report, /shape edits on this branch: 2/u);
  assert.match(report, /\[accepted\]: feat\(kernel-shape\): widen/u);
  assert.match(report, /\[NOT scoped kernel-shape\]: feat\(kernel\): quiet edit/u);
});

test("guard 9 fails an IL record edit outside a kernel-shape commit", () => {
  const edit = (sha: string, subject: string, files: string[]) => ({ sha: sha.repeat(40), subject, files });
  const commits = [
    edit("a", "feat(kernel-shape): widen", ["Kernel/IL/Types.lean"]),
    edit("b", "fix(data): quiet field", ["Kernel/IL/Types/Options.lean", "Kernel/Feature/Data.lean"]),
    edit("c", "feat(kernel): untouched records", ["packages/kernel/src/il/codec.ts"]),
    edit("d", "fix(data): quiet type", ["packages/kernel/src/il/types.ts"]),
  ];
  assert.deepEqual(ilRecordScopeFindings(commits), [
    "G9 bbbbbbbb fix(data): quiet field: edits IL records outside a kernel-shape commit (Kernel/IL/Types/Options.lean)",
    "G9 dddddddd fix(data): quiet type: edits IL records outside a kernel-shape commit (packages/kernel/src/il/types.ts)",
  ]);
});

test("after main's merge base, IL records change only in kernel-shape commits", () => {
  assert.deepEqual(ilRecordScopeFindings(ilRecordCommits()), []);
});

test("guard 9 fails a State, FeatureSlots or Hooks field added or removed outside a kernel-shape commit", () => {
  const hooks = (fields: string) => `module\nnamespace Kernel\nstructure Hooks where\n${fields}\nend Kernel\n`;
  const leanHooks = hooks("  /-- Flow. -/\n  arrive : Nat → Nat := fun n => n\n  -- Notifications\n  failed : Nat := 0");
  const slots = "export interface FeatureSlots {\n  readonly parked: ParkedMap;\n  /** Held. */\n  readonly held?: (at: Ctx, by: Map<A, B>) => { readonly inner: number };\n}\n";
  const revision = (file: string, before: string | null, after: string | null) => ({ file, before, after });
  const commit = (sha: string, subject: string, revisions: ReturnType<typeof revision>[]) =>
    ({ sha: sha.repeat(40), subject, files: revisions.map((entry) => entry.file), revisions });
  const commits = [
    commit("a", "refactor(kernel): drop a hook", [revision("Kernel/Hooks.lean", leanHooks, hooks("  arrive : Nat → Nat := fun n => n"))]),
    commit("b", "feat(kernel-shape): drop a hook", [revision("Kernel/Hooks.lean", leanHooks, hooks("  arrive : Nat → Nat := fun n => n"))]),
    commit("c", "fix(kernel): retype a slot", [revision("packages/kernel/src/state/slots.ts", slots, slots.replace("ParkedMap", "OtherMap"))]),
    commit("d", "fix(kernel): add a slot", [revision("packages/kernel/src/state/slots.ts", slots, slots.replace("  readonly parked", "  readonly fresh: number;\n  readonly parked"))]),
    commit("e", "refactor(kernel): move the slots", [
      revision("Kernel/State.lean", "module\nstructure FeatureSlots where\n  parkedMap : Nat := 0\n", "module\n"),
      revision("Kernel/State/Slots.lean", null, "module\nstructure FeatureSlots where\n  parkedMap : Nat := 0\n"),
    ]),
    commit("f", "fix(kernel): rename a state field", [
      revision("Kernel/State.lean", "module\nstructure State where\n  instanceId : String\n  status : Nat := 0\n",
        "module\nstructure State where\n  instanceId : String\n  phase : Nat := 0\n"),
    ]),
  ];
  assert.deepEqual(shapeFieldScopeFindings(commits), [
    "G9 aaaaaaaa refactor(kernel): drop a hook: removes Lean Hooks.failed outside a kernel-shape commit",
    "G9 dddddddd fix(kernel): add a slot: adds TypeScript FeatureSlots.fresh outside a kernel-shape commit",
    "G9 ffffffff fix(kernel): rename a state field: adds Lean State.phase, removes Lean State.status outside a kernel-shape commit",
  ]);
});

/**
 * The earlier commits of the branch that changed a shape structure's fields outside a kernel-shape commit, exempt by SHA
 * as guard 9 allows, because the branch is not rebased: 4f294a41d removed `Hooks.failCompensation` before the guard read
 * fields (#388).
 */
const shapeFieldExemptions = new Set(["4f294a41d5c5c67c2922dce16eefd4604bd14169"]);

test("after main's merge base, State, FeatureSlots and Hooks fields change only in kernel-shape commits", () => {
  const commits = shapeFieldCommits();
  assert.deepEqual(shapeFieldScopeFindings(commits.filter((commit) => !shapeFieldExemptions.has(commit.sha))), []);
  // The reader must see every structure in the tree's own files, so a moved or renamed declaration cannot read as clean.
  const files = ["Kernel/State.lean", "Kernel/State/Slots.lean", "Kernel/Hooks.lean", "packages/kernel/src/state.ts",
    "packages/kernel/src/state/slots.ts", "packages/kernel/src/hooks.ts"];
  const deleted = shapeFieldScopeFindings([{ sha: "0".repeat(40), subject: "chore: delete", files,
    revisions: files.map((file) => ({ file, before: readFileSync(path.join(repositoryRoot, file), "utf8"), after: null })) }]).join("\n");
  for (const language of ["Lean", "TypeScript"]) {
    for (const structure of ["State", "FeatureSlots", "Hooks"]) assert.match(deleted, new RegExp(`removes ${language} ${structure}\\.`, "u"));
  }
});

test("guard 9 reports an edit to a hub's laws module as a shape edit", () => {
  const report = shapeEditReport([{ sha: "d".repeat(40), subject: "feat(kernel): law", files: ["Kernel/Laws/State.lean"] }]).join("\n");
  assert.match(report, /shape edits on this branch: 1/u);
  assert.equal(shapeEditReport([{ sha: "e".repeat(40), subject: "feat(kernel): law", files: ["Kernel/Laws/State/Tree.lean"] }])[0], "shape edits on this branch: 0");
});
