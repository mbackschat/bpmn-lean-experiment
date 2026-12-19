/**
 * Guard 23 of docs/kernel/ARCHITECTURE-SPEC.md#guardrails-against-degradation: every guard is held against a clean
 * self-contained tree, a seeded violation and an empty input, so none can pass by matching nothing. The "tree passes"
 * tests read the real repository and are the guards themselves. Guard 21's decoders need the built kernels and run in
 * packages/differential/test/row-fixtures.integration-test.ts; its fast half runs here.
 */
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { cpSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { after, test } from "node:test";

import {
  budgetSeconds, buildFindings, buildHost, failingOverrun, overrun, calibration, childCpuTicks, cleanBoundFindings, cleanBuildBound, copyFindings, inflateLayer, moduleTimes, referenceCpuVariable, runnerScale, typeScriptFindings,
  kernelTestGroupFindings, stageBudgetFindings, stageBudgets, stealTicks, worstModule,
} from "./kernel-build-budget.ts";
import { branchCommits, reportLines } from "./kernel-guard-report.ts";
import { loadTree, repositoryRoot, structureInputFindings, tokenizeLean, tokenizeTypeScript, type KernelTree } from "./kernel-guard-scan.ts";
import {
  closedDispatchFindings,
  commitScopeFindings,
  fanOutFindings,
  guardedTypes,
  mirrorEnumerationFindings,
  noCatchAllFindings,
  tsMatchSiteCounts,
} from "./kernel-guards-dispatch.ts";
import { boundAgreementFindings, boundCopies, strayBoundLiteralFindings } from "./kernel-guards-bounds.ts";
import {
  effectWriterFindings,
  fieldLivenessFindings,
  hookDefaultFindings,
  rawFlagFindings,
  runLogFindings,
  unbuiltVariantFindings,
  unitKeyFindings,
} from "./kernel-guards-effects.ts";
import {
  boundedNumberFindings,
  discoveryFindings,
  heartbeatCapFindings,
  justifiedRuleFindings,
  kernelHeartbeatCap,
  kernelOptionFindings,
  longFunctions,
  proofPlacementFindings,
  shapeLimitFindings,
  singleEntryFindings,
  codecTableFindings,
  dynamicCodeFindings,
} from "./kernel-guards-placement.ts";
import {
  coverageRows,
  orderClassFindings,
  readerCodeFindings,
  refusalParityFindings,
  refusalTestFindings,
  rowFixtureFindings,
  shapeSufficiencyFindings,
} from "./kernel-guards-refusal.ts";
import { coneReportLines, importerCones, rebuildFindings, type ImportGraph } from "./kernel-rebuild-model.ts";
import { pairingFindings, profileLiteralFindings, shapeFindings } from "./kernel-structure.ts";
import { unitPairingFindings } from "./kernel-guards-pairing.ts";

const roots: string[] = [];
after(() => { for (const root of roots) rmSync(root, { recursive: true, force: true }); });

const dispatchTable = `def owners : List (Name × List Name) := [
  (\`Kernel.Element, [\`Kernel.Step]),
  (\`Kernel.Work, [\`Kernel.Feature.Work, \`Kernel.Admission.Work])]

def unowned : List Name := [\`Kernel.Value]
`;

const stateTs = `export function emit(state, flows) { return { ...state, batchTokens: flows }; }
export function setVariable(state, name) { return { ...state, variables: [name] }; }
export function beginOccurrence(state) { return { ...state, occurrences: [1] }; }
export function removeOccurrence(state) { return { ...state, occurrences: [] }; }
export function activate(state) { return { ...state, activations: [1] }; }
`;

const cleanFiles: Readonly<Record<string, string>> = {
  "packages/temporal-host/src/host.ts": "export const host = 1;\n",
  "scripts/kernel-dispatch.lean": dispatchTable,
  "Kernel.lean": "module\n\npublic import Kernel.Step\n",
  "lakefile.toml": `name = "fixture"\n# maxHeartbeats in a comment is not a setting\nleanOptions = { autoImplicit = false, maxHeartbeats = ${kernelHeartbeatCap} }\nmoreLeanArgs = ["-M2048"]\n\n[[lean_lib]]\nname = "Kernel"\n`,
  "Kernel/IL/Types.lean": `module
inductive Element where
  | task (header : Nat) (payload : Nat)
  | gateway
inductive Work where
  | none
  | user
structure Program where
  count : Nat
`,
  "Kernel/State.lean": "module\npublic import Kernel.IL.Types\nstructure State where\n  count : Nat\n",
  "Kernel/Hooks.lean": `module
public import Kernel.State
-- The default for an unregistered mechanism.
def refused : Except Failure Nat := .error (.unsupported "work-user-assignee")
`,
  "Kernel/Step.lean": "module\npublic import Kernel.Hooks\nnamespace Kernel.Step\ndef step (state : Nat) : Nat := state\nend Kernel.Step\n",
  "Kernel/Population.lean": "module\npublic import Kernel.Step\ndef run (state : Nat) : Nat := Step.step state\n",
  "Kernel/Registry.lean": "module\npublic import Kernel.Feature.Flow\n",
  "Kernel/AdmissionRegistry.lean": "module\npublic import Kernel.Admission.Work\n",
  "Kernel/Run.lean": "module\npublic import Kernel.Registry\npublic import Kernel.AdmissionRegistry\n",
  "Kernel/Feature/Flow.lean": "module\npublic import Kernel.Hooks\nnamespace Kernel.Feature.Flow\ndef gateway (state : Nat) : Nat := state\nend Kernel.Feature.Flow\n",
  "Kernel/Admission/Work.lean": `module
public import Kernel.IL.Types
def work (value : Nat) : Option String := if value == 0 then some "work.user.assignee" else none
`,
  "packages/kernel/src/il/types.ts": `export enum ElementTag { Task = "task", Gateway = "gateway" }
export enum WorkTag { None = "none", User = "user" }
export enum ValueTag { Null = "null", Bool = "bool" }
export function assertNever(value: never): never { throw new Error(String(value)); }
export interface Payload { readonly assignee: string; }
export type Work = { readonly tag: WorkTag };
`,
  "packages/kernel/src/il/codec.ts": "export const decode = 1;\n",
  "packages/kernel/src/state.ts": stateTs,
  "packages/kernel/src/hooks.ts": "export const hooks = 1;\n",
  "packages/kernel/src/step.ts": `import { ElementTag, assertNever } from "./il/types.js";
import { beginOccurrence, removeOccurrence, activate } from "./state.js";
export function step(hooks, state, element) {
  hooks.outflow(state);
  beginOccurrence(state); removeOccurrence(state); activate(state);
  switch (element.tag) {
    case ElementTag.Task:
      return 1;
    case ElementTag.Gateway:
      return 2;
  }
  return assertNever(element);
}
`,
  "packages/kernel/src/population.ts": `import { step } from "./step.js";\nexport function run(hooks, state) { return step(hooks, state, state.element); }\n`,
  "packages/kernel/src/registry.ts": `import { gateway } from "./feature/flow.js";\nexport const hooks = { gateway };\n`,
  "packages/kernel/src/admission-registry.ts": `import { work } from "./admission/work.js";\nexport const admit = work;\n`,
  "packages/kernel/src/run.ts": `import { hooks } from "./registry.js";\nimport { admit } from "./admission-registry.js";\nexport const run = [hooks, admit];\n`,
  "packages/kernel/src/index.ts": `export { run } from "./run.js";\n`,
  "packages/kernel/src/feature/flow.ts": `import { emit } from "../state.js";\nexport function gateway(state, flows) { return emit(state, flows); }\n`,
  "packages/kernel/src/feature/data.ts": `import { setVariable } from "../state.js";\nexport function store(payload, state) { return [setVariable(state, "x"), payload.assignee]; }\n`,
  "packages/kernel/src/admission/work.ts": `import { WorkTag, assertNever } from "../il/types.js";
export function work(value) {
  switch (value.tag) {
    case WorkTag.None:
      return null;
    case WorkTag.User:
      return "work.user.assignee";
  }
  return assertNever(value);
}
`,
  "packages/bpmn-source/src/kernel-reader/model.ts": "export enum ReadRefusalCode { ParserFailure = \"source.parser-failure\" }\n",
  "packages/kernel/test/slice.test.ts": `import { readdirSync } from "node:fs";\nimport type { Program } from "@bpmn-lean/kernel";\nconst cases = readdirSync("scenarios");\nassert("work.user.assignee", cases);\n`,
  "packages/kernel/test/lean-paired.ts": `import * as kernel from "@bpmn-lean/kernel";\nexport { WorkTag } from "@bpmn-lean/kernel";\nexport const run = kernel.run;\n`,
  "packages/bpmn-source/test/reader.test.ts": `assert.equal(code, "source.parser-failure");\n`,
  "scenarios/one/scenario.json": "{}\n",
  "scenarios/two/scenario.json": "{}\n",
  "scenarios/three/scenario.json": "{}\n",
  "docs/PRACTICAL-CIB7-COVERAGE-TARGET.md": "| `PC-CF-02` | outcome | - | open | x |\n| `PC-JOURNEY-01` | outcome | - | open | x |\n",
  "docs/kernel/ROW-TRACEABILITY-MAP.md":
    "| PC-CF-02 | PC-CF-02.json | GatewayKind.exclusive~, Flow.condition+ | x |\n| PC-JOURNEY-01 | n/a | - | x |\n",
  "packages/kernel/test/fixtures/rows/PC-CF-02.json": `{"flows": [{"condition": null}], "kind": "exclusive"}\n`,
};

function fixture(overrides: Readonly<Record<string, string | null>> = {}): KernelTree {
  const root = mkdtempSync(path.join(tmpdir(), "kernel-guard-fixture-"));
  roots.push(root);
  for (const [file, text] of Object.entries({ ...cleanFiles, ...overrides })) {
    if (text === null) continue;
    mkdirSync(path.dirname(path.join(root, file)), { recursive: true });
    writeFileSync(path.join(root, file), text);
  }
  return loadTree(root);
}

function emptyFixture(): KernelTree {
  const root = mkdtempSync(path.join(tmpdir(), "kernel-guard-empty-"));
  roots.push(root);
  return loadTree(root);
}

const clean = fixture();

function seeded(guard: (tree: KernelTree) => string[], overrides: Readonly<Record<string, string | null>>, pattern: RegExp): void {
  const findings = guard(fixture(overrides));
  assert.match(findings.join("\n"), pattern);
}

function holdsItsGround(name: string, guard: (tree: KernelTree) => string[], overrides: Readonly<Record<string, string | null>>, pattern: RegExp): void {
  test(`${name} is clean on a clean tree, rejects its seeded violation and fails on an empty tree`, () => {
    assert.deepEqual(guard(clean), []);
    seeded(guard, overrides, pattern);
    assert.notDeepEqual(guard(emptyFixture()), [], "an empty tree must fail");
  });
}

test("the tokenizers keep comments, strings and regular expressions out of the code stream", () => {
  const typeScript = tokenizeTypeScript('const a = /x"y/u; // not "code"\nconst b = `t${ "s" }`; /* switch */ const c = "default:";\n');
  assert.deepEqual(typeScript.tokens.filter((token) => token.kind === "word").map((token) => token.text), ["const", "a", "const", "b", "const", "c"]);
  assert.match(typeScript.comments.get(1) ?? "", /not "code"/u);
  const lean = tokenizeLean('/- theorem -/ def Kernel.Step.step (x : Nat) := x -- decide\n#eval ".unsupported"\n');
  assert.ok(lean.tokens.some((token) => token.text === "Kernel.Step.step"));
  assert.ok(!lean.tokens.some((token) => token.text === "theorem" || token.text === "decide"));
});

holdsItsGround("guard 1 (closed dispatch)", closedDispatchFindings, {
  "packages/kernel/src/feature/flow.ts": `import { WorkTag, ElementTag } from "../il/types.js";
import { emit } from "../state.js";
export function gateway(state, flows, work) { emit(state, flows); return work.tag === WorkTag.User; }
const table: Record<ElementTag, number> = {} as never;
`,
}, /Record table over guarded ElementTag[\s\S]*G1 packages\/kernel\/src\/feature\/flow\.ts:3: compares guarded WorkTag/u);

test("guard 1 rejects a switch, an `in` narrowing and a filter outside owners, and honours a justified site", () => {
  seeded(closedDispatchFindings, { "packages/kernel/src/feature/flow.ts": `import { WorkTag } from "../il/types.js";
import { emit } from "../state.js";
export function gateway(state, flows, work) {
  emit(state, flows);
  switch (work.tag) { case WorkTag.User: return 1; case WorkTag.None: return 2; }
  return assertNever(work);
}
` }, /switch on guarded WorkTag outside its owner/u);
  seeded(closedDispatchFindings, { "packages/kernel/src/hooks.ts": `export const hooks = 1;\nexport const has = (item) => "payload" in item;\nexport const some = (items) => items.filter((item) => item.kind);\n` },
    /`in` narrowing[\s\S]*`filter` on a kind/u);
  const justified = fixture({ "packages/kernel/src/hooks.ts": `// guard-exception(1): a scan fixture demonstrating the exception mark\nexport const has = (item) => "payload" in item;\n` });
  assert.deepEqual(closedDispatchFindings(justified), []);
});

holdsItsGround("guard 2 (no catch-all)", noCatchAllFindings, {
  "packages/kernel/src/admission/work.ts": `import { WorkTag } from "../il/types.js";
export function work(value) {
  switch (value.tag) {
    case WorkTag.User:
      return 1;
    default:
      return 2;
  }
}
`,
  "packages/kernel/src/feature/work.ts": `import { WorkTag } from "../il/types.js";
export const isUser = (work) => work.tag === WorkTag.User;
`,
}, /switch over WorkTag has a default arm[\s\S]*does not end in assertNever[\s\S]*equality test on guarded WorkTag member inside its owner/u);

test("guard 2 rejects an equality test on an unowned type's member in any module, and an unreadable unowned list", () => {
  seeded(noCatchAllFindings, { "packages/kernel/src/feature/data.ts": `import { ValueTag } from "../il/types.js";
export const isNull = (value) => value.tag === ValueTag.Null;
` }, /G2 packages\/kernel\/src\/feature\/data\.ts:2: equality test on ValueTag member/u);
  assert.deepEqual(noCatchAllFindings(fixture({ "packages/kernel/src/il/codec.ts": `import { ValueTag } from "./types.js";
export const isNull = (value) => value.tag === ValueTag.Null;
` })), []);
  seeded(noCatchAllFindings, { "scripts/kernel-dispatch.lean": dispatchTable.replace(/def unowned[^\n]*\n/u, "") }, /no readable `unowned` list/u);
});

holdsItsGround("guard 3 (mirror enumerations)", mirrorEnumerationFindings, {
  "packages/kernel/src/feature/flow.ts": `import { ElementTag } from "../il/types.js";
import { emit } from "../state.js";
export const kinds = [ElementTag.Task, ElementTag.Gateway];
export function isTask(element: Element): boolean { return Boolean(element); }
export function gateway(state, flows) { return emit(state, flows); }
`,
  "Kernel/Feature/Mirror.lean": `module
inductive MyWork where
  | none
  | user
  | extra
def Kernel.Feature.Mirror.isGate (x : Element) : Bool := true
def allow : List Element := [.task, .gateway]
`,
}, /allowlist of 2 ElementTag members[\s\S]*classifier isTask[\s\S]*inductive MyWork mirrors guarded Work[\s\S]*classifier Kernel\.Feature\.Mirror\.isGate|allowlist of 2 ElementTag members/u);

test("guard 1 reads a guarded type nested in a namespace by its own name and reports an entry it cannot read", () => {
  const nested = `def owners : List (Name × List Name) := [
  (\`Kernel.Element, [\`Kernel.Step]),
  (\`Kernel.Feature.Data.Juel.JVal, [\`Kernel.Feature.Data, \`Kernel.Laws.Data])]
`;
  const read = guardedTypes(fixture({ "scripts/kernel-dispatch.lean": nested }));
  assert.deepEqual(read.findings, []);
  assert.deepEqual(read.types.map((type) => [type.lean, type.leanOwners]), [
    ["Element", ["Kernel.Step"]],
    ["JVal", ["Kernel.Feature.Data", "Kernel.Laws.Data"]],
  ]);
  const broken = guardedTypes(fixture({ "scripts/kernel-dispatch.lean": nested.replace("JVal, [", "JVal [") }));
  assert.deepEqual(broken.findings, ["G1: 1 owners-table entries in kernel-dispatch.lean are unreadable"]);
});

test("guard 3 reports each of its second-enumeration shapes", () => {
  const findings = mirrorEnumerationFindings(fixture({
    "packages/kernel/src/feature/flow.ts": `import { ElementTag } from "../il/types.js";
import { emit } from "../state.js";
export const kinds = [ElementTag.Task, ElementTag.Gateway];
export function isTask(element: Element): boolean { return Boolean(element); }
export enum Mirror { Task, Gateway, Other, Another }
export function gateway(state, flows) { return emit(state, flows); }
`,
    "Kernel/Feature/Mirror.lean": `module
inductive MyWork where
  | none
  | user
  | task
def isGate (x : Element) : Bool := true
def allow : List Element := [.task, .gateway]
`,
  })).join("\n");
  assert.match(findings, /allowlist of 2 ElementTag members/u);
  assert.match(findings, /classifier isTask over guarded Element/u);
  assert.match(findings, /classifier isGate over guarded Element/u);
  assert.match(findings, /allowlist of 2 Element constructors/u);
});

/** `Token` and `Value` share constructor names with the guarded `Element` and `Work`, as `Token.flow` shares
`Continuation.flow` and `Value.null` shares `JuelNode.null` in the kernel (#109). */
const sharedNames = `module
inductive Element where
  | task (header : Nat) (payload : Nat)
  | gateway
  | flow
inductive Work where
  | none
  | user
  | null
inductive Token where
  | flow (flow : Nat) (scope : Nat)
  | gateway
inductive Value where
  | null
  | map (entries : List Nat)
structure Program where
  count : Nat
`;

test("guard 3 counts a constructor list only for the type its names resolve to", () => {
  const lists = (body: string): string[] =>
    mirrorEnumerationFindings(fixture({ "Kernel/IL/Types.lean": sharedNames, "Kernel/Laws/Lists.lean": `module\n${body}` }));
  assert.deepEqual(lists("def twice (s : State) (f p : Nat) : State := { s with tokens := [.flow f p, .flow f p] }\n"), []);
  assert.deepEqual(lists(`theorem unordered : P (.map [("b", .null), ("a", .null)]) := sorry\n`), []);
  assert.deepEqual(lists("def nulls := [.null, .null]\n"), []);
  assert.deepEqual(lists("def tokens : List Token := [.flow 1 2, .gateway]\n"), []);
  for (const body of [
    "def allow : List Element := [.flow, .gateway]\n",
    "def allow := ([.flow, .gateway] : List Kernel.Element)\n",
    "def plain (e : Element) : Bool := [.task, .gateway].contains e\n",
    "def plain (e : Element) : Bool := [Element.flow, Element.gateway].contains e\n",
  ]) {
    assert.match(lists(body).join("\n"), /G3 Kernel\/Laws\/Lists\.lean:2: allowlist of 2 Element constructors outside its owner/u, body);
  }
});

holdsItsGround("guard 6 (proof placement)", proofPlacementFindings, {
  "Kernel/Feature/Flow.lean": `module
theorem bad : 1 = 1 := by decide
namespace Kernel.Feature.Flow
def gateway (state : Nat) : Nat := state
end Kernel.Feature.Flow
`,
  "Kernel/Laws/Other.lean": "module\ntheorem reduce : Step.step 0 = 0 := rfl\ntheorem opened : True := by simp [gateway]\n",
}, /theorem bad in an executable module[\s\S]*decide in an executable module[\s\S]*rfl reduces Step[\s\S]*opens feature body gateway/u);

test("guard 6 lets a Laws.Admission module open its admission body that a feature body shares a name with, only when qualified", () => {
  const feature = "module\nnamespace Kernel.Feature.Subscriptions\ndef startInterrupts (declared : Bool) : Bool := declared\nend Kernel.Feature.Subscriptions\n";
  const opening = (proof: string): string[] => proofPlacementFindings(fixture({
    "Kernel/Feature/Subscriptions.lean": feature,
    "Kernel/Laws/Admission/Subscriptions.lean": `module\ntheorem opened : True := by\n  ${proof}\n`,
  }));
  assert.deepEqual(opening("unfold Admission.Subscriptions.startInterrupts"), []);
  assert.deepEqual(opening("simp only [Kernel.Admission.Subscriptions.startInterrupts]"), []);
  for (const proof of ["unfold startInterrupts", "unfold Feature.Subscriptions.startInterrupts", "simp [Subscriptions.startInterrupts]"]) {
    assert.match(opening(proof).join("\n"), /opens feature body startInterrupts of Subscriptions outside Laws\.Subscriptions/u, proof);
  }
});

test("guard 6 rejects a literal longer than 50 lines and accepts `decide (a < b)`", () => {
  const long = `module\ndef big : List Nat := [\n${"  1,\n".repeat(60)}  1]\n`;
  seeded(proofPlacementFindings, { "Kernel/Publish.lean": long }, /literal spans \d+ lines/u);
  const anonymous = `module\ndef big : Big := ⟨\n${"  1,\n".repeat(60)}  1⟩\n`;
  seeded(proofPlacementFindings, { "Kernel/Publish.lean": anonymous }, /Publish\.lean:2: literal spans 62 lines/u);
  const constructed = `module\ndef big : Big := Big.mk\n${"  (1)\n".repeat(60)}def next : Nat := 1\n`;
  seeded(proofPlacementFindings, { "Kernel/Publish.lean": constructed }, /Publish\.lean:2: literal spans 61 lines/u);
  const proof = `module\ntheorem big : P := ⟨fun _ => by\n${"  simp\n".repeat(60)}  ⟩\n`;
  assert.doesNotMatch(proofPlacementFindings(fixture({ "Kernel/Laws/Publish.lean": proof })).join("\n"), /literal spans/u, "a proof term is no literal");
  seeded(proofPlacementFindings, { "Kernel/Laws/Publish.lean": "module\n#eval Kernel.Run.scenario 1\n#guard 1 == 1\n" }, /Publish\.lean:2: #eval in a kernel module[\s\S]*Publish\.lean:3: #guard in a kernel module/u);
  assert.deepEqual(proofPlacementFindings(fixture({ "Kernel/Publish.lean": "module\ndef order (a b : Nat) : Bool := decide (a < b)\n" })), []);
});

test("guard 6 rejects partial, unsafe, implemented_by and opaque definitions outside the IL codecs and lets a codec keep partial", () => {
  const seeds: ReadonlyArray<readonly [string, string, RegExp]> = [
    ["Kernel/Feature/Flow.lean", "module\nnamespace Kernel.Feature.Flow\npartial def spin (n : Nat) : Nat := spin n\nend Kernel.Feature.Flow\n", /Kernel\/Feature\/Flow\.lean:3: partial outside the IL codecs/u],
    ["Kernel/Step.lean", "module\nunsafe def cast (n : Nat) : Nat := n\n", /Kernel\/Step\.lean:2: unsafe outside the IL codecs/u],
    ["Kernel/Registry.lean", "module\ndef slow (n : Nat) : Nat := n\n@[implemented_by slow] def fast (n : Nat) : Nat := n\n", /Kernel\/Registry\.lean:3: implemented_by outside the IL codecs/u],
    ["Kernel/Hooks.lean", "module\nopaque hidden : Nat → Nat := fun n => n\n", /Kernel\/Hooks\.lean:2: opaque definition outside the IL codecs/u],
    ["Kernel/Laws/Other.lean", "module\nprivate partial def loop (n : Nat) : Nat := loop n\n", /Kernel\/Laws\/Other\.lean:2: partial outside the IL codecs/u],
  ];
  for (const [file, body, pattern] of seeds) seeded(proofPlacementFindings, { [file]: body }, pattern);
  const codecs = fixture({
    "Kernel/IL/Codec.lean": "module\npartial def jsonMembers (n : Nat) : Nat := n\n",
    "Kernel/IL/Codec/Value.lean": "module\npartial def valueToJson (n : Nat) : Nat := n\n",
  });
  assert.deepEqual(proofPlacementFindings(codecs), []);
  seeded(proofPlacementFindings, { "Kernel/IL/CodecOther.lean": "module\npartial def jsonMembers (n : Nat) : Nat := n\n" }, /Kernel\/IL\/CodecOther\.lean:2: partial outside the IL codecs/u);
  const mentioned = fixture({ "Kernel/Step.lean": "module\n-- a partial order, unsafe in prose\ndef partialOrder (n : Nat) : Nat := n\ndef text : String := \"partial unsafe implemented_by\"\n" });
  assert.deepEqual(proofPlacementFindings(mentioned), []);
  assert.deepEqual(proofPlacementFindings(fixture({ "Kernel/Hooks.lean": "module\nopaque hidden : Nat\n" })), [], "the register row names `opaque … :=` only");
});

holdsItsGround("guard 9 (binder cap and constructor shape)", shapeLimitFindings, {
  "Kernel/Feature/Flow.lean": `module
def f : Nat × Nat × Nat × Nat × Nat → Nat
  | ⟨a, b, c, d, e⟩ => a
`,
  "Kernel/IL/Types.lean": `module
inductive Element where
  | task (header : Nat) (payload : Nat) (extra : Nat)
`,
}, /anonymous-constructor pattern with 5 binders[\s\S]*Element\.task has 3 fields/u);

test("guard 10 reports functions above 80 lines in both languages", () => {
  const body = "  1\n".repeat(90);
  const spans = longFunctions(fixture({
    "Kernel/Feature/Flow.lean": `module\ndef long (x : Nat) : Nat :=\n${body}`,
    "packages/kernel/src/hooks.ts": `export function longOne() {\n${body}}\n`,
  }));
  assert.ok(spans.some((span) => span.name === "long" && span.file === "Kernel/Feature/Flow.lean"));
  assert.ok(spans.some((span) => span.name === "longOne"));
  assert.deepEqual(longFunctions(clean), []);
});

holdsItsGround("guard 12 (admission refusal tests)", refusalTestFindings, {
  "Kernel/Admission/Work.lean": "module\ndef work (value : Nat) : Option String := if value == 0 then some \"work.user.untested\" else none\n",
}, /refusal code work\.user\.untested has no refusal test/u);

test("guard 12 reads an IL refusal owner's codes as admission codes", () => {
  seeded(refusalTestFindings, {
    "Kernel/IL/Types/Expression.lean": "module\ndef UnreadExpression.refusal (x : Nat) : String := \"expression.untested\"\n",
  }, /refusal code expression\.untested has no refusal test/u);
});

holdsItsGround("guard 12 (reader codes)", readerCodeFindings, {
  "packages/bpmn-source/src/kernel-reader/model.ts":
    "export enum ReadRefusalCode {\n  ParserFailure = \"parser.failure\",\n  Semantic = \"reader.semanticShape\",\n}\n",
}, /reader code reader\.semanticShape is semantic/u);

test("guard 12's reader-code scan admits an admission code, the three source prefixes and a justified member", () => {
  assert.deepEqual(readerCodeFindings(fixture({
    "packages/bpmn-source/src/kernel-reader/model.ts": `export enum ReadRefusalCode {
  Size = "source.tooLarge",
  Warning = "parser.warning",
  Element = "reader.unknownElement",
  Shared = "work.user.assignee",
  // guard-exception(12): a semantic-looking member the scan admits on this mark alone
  Justified = "reader.justifiedShape",
}
`,
  })), []);
});

holdsItsGround("guard 13 (single entry)", singleEntryFindings, {
  "Kernel/Feature/Flow.lean": "module\ndef step (x : Nat) : Nat := x\ndef isProgramMode (x : Nat) : Bool := true\n",
  "packages/kernel/src/feature/data.ts": "export function evaluate() { return 1; }\nexport function hasMultiInstanceDefinitions() { return true; }\n",
  "Kernel/Population.lean": "module\ndef run (x : Nat) : Nat := x\n",
}, /population does not call the step function[\s\S]*second entry or evaluator step[\s\S]*program-mode predicate isProgramMode/u);

holdsItsGround("guard 13 (dynamic code)", dynamicCodeFindings, {
  "packages/kernel/src/feature/data.ts": "export const run = (source) => eval(source);\nexport const build = (body) => new Function(body);\n",
  "packages/temporal-host/src/host.ts": "export const load = (name) => import(`./models/${name}.js`);\nexport const read = (file) => require(file);\nimport vm from \"node:vm\";\n" +
    "const bare = require(\"vm\");\nexport const viaGlobal = (source) => globalThis.eval(source);\nexport const reflected = (body) => Reflect.construct(Function, [body]);\n",
}, /data\.ts:1: eval[\s\S]*data\.ts:2: Function[\s\S]*host\.ts:1: import\(\) of a computed specifier[\s\S]*host\.ts:2: require\(\) of a computed specifier[\s\S]*host\.ts:3: node:vm[\s\S]*host\.ts:4: node:vm[\s\S]*host\.ts:5: eval[\s\S]*host\.ts:6: Function/u);

test("guard 13's dynamic-code scan admits literal imports, a method named eval and a justified node:vm site", () => {
  assert.deepEqual(dynamicCodeFindings(fixture({
    "packages/kernel/src/feature/data.ts": "// eval, new Function and import(x) in a comment\nexport const lazy = () => import(\"./flow.js\");\nexport const value = (node) => node.eval(1);\nexport const tag = JuelNodeTag.Function;\nexport enum Kind { Function = \"function\" }\nexport const label = \"vm\";\n",
    "packages/temporal-host/src/host.ts": "// guard-exception(13): model Script Task source runs in an isolated vm context, the one dynamic-code site\nimport vm from \"node:vm\";\n",
  })), []);
});

test("guard 13 rejects a TypeScript evaluator outside Data and a second step", () => {
  seeded(singleEntryFindings, { "packages/kernel/src/hooks.ts": "export function evaluate() { return 1; }\n" }, /second entry or evaluator evaluate/u);
  seeded(singleEntryFindings, { "packages/kernel/src/step.ts": "export function other() {}\n" }, /step\.ts does not declare exactly one step function/u);
});

holdsItsGround("guard 14 (discovery by convention)", discoveryFindings, {
  "packages/kernel/test/slice.test.ts": `const cases = ["one", "two", "three"];\nassert.equal(scenarios.length, 80);\nimport { readdirSync } from "node:fs";\nreaddirSync("x");\n`,
}, /lists 3 scenario names[\s\S]*writes the count of scenarios as 80/u);

holdsItsGround("guard 15 (elaboration options and derivations)", kernelOptionFindings, {
  "Kernel/Hooks.lean": "module\nset_option maxHeartbeats 400000\nset_option synthInstance.maxSize 8\n",
  "Kernel/State.lean": "module\nstructure State where\n  count : Nat\n  deriving Repr\n",
}, /elaboration option maxHeartbeats[\s\S]*elaboration option synthInstance\.maxSize[\s\S]*derived instance on State without a named consumer/u);

holdsItsGround("guard 15 (heartbeat cap)", heartbeatCapFindings, {
  "lakefile.toml": `leanOptions = { autoImplicit = false, maxHeartbeats = ${kernelHeartbeatCap + 1} }\n`,
}, /lakefile\.toml: sets maxHeartbeats to \d+, not the cap of \d+/u);

test("guard 15 rejects a lifted, lowered-alone, duplicated or per-target heartbeat cap, and an excused declaration option", () => {
  const capped = `leanOptions = { autoImplicit = false, maxHeartbeats = ${kernelHeartbeatCap} }\n`;
  seeded(heartbeatCapFindings, { "lakefile.toml": "leanOptions = { autoImplicit = false, maxHeartbeats = 0 }\n" }, /sets maxHeartbeats to 0/u);
  seeded(heartbeatCapFindings, { "lakefile.toml": `leanOptions = { maxHeartbeats = ${kernelHeartbeatCap - 1} }\n` }, /not the cap/u);
  seeded(heartbeatCapFindings, { "lakefile.toml": "leanOptions = { autoImplicit = false }\n" }, /sets no maxHeartbeats in its package leanOptions/u);
  seeded(heartbeatCapFindings, { "lakefile.toml": `${capped}moreLeanArgs = ["-M2048", "-DmaxHeartbeats=0"]\n` }, /maxHeartbeats outside the package leanOptions/u);
  seeded(heartbeatCapFindings, { "lakefile.toml": `${capped}\n[[lean_lib]]\nname = "Kernel"\nleanOptions = { maxHeartbeats = 400000 }\n` }, /maxHeartbeats outside the package leanOptions/u);
  seeded(kernelOptionFindings, {
    "Kernel/Hooks.lean": "module\n-- guard-exception(15): this proof is slow but honest\nset_option maxHeartbeats 400000 in\ntheorem slow : True := trivial\n",
  }, /Kernel\/Hooks\.lean:3: elaboration option maxHeartbeats/u);
  seeded(kernelOptionFindings, { "Kernel/Hooks.lean": "module\nset_option «maxHeartbeats» 0 in\ntheorem slow : True := trivial\n" }, /elaboration option «maxHeartbeats»/u);
});

test("guard 15 accepts a derivation with a named consumer", () => {
  assert.deepEqual(kernelOptionFindings(fixture({ "Kernel/State.lean": "module\nstructure State where\n  count : Nat\n  -- consumer: Kernel.Run\n  deriving Repr\n" })), []);
});

holdsItsGround("guard 15 (static rebuild-set model)", rebuildFindings, {
  "Kernel/Step.lean": "module\npublic import Kernel.Hooks\npublic import Kernel.Feature.Flow\n",
  "packages/kernel/src/step.ts": `import { gateway } from "./feature/flow.js";\nexport const s = gateway;\n`,
}, /G15 Lean: editing Kernel\.Feature\.Flow rebuilds Kernel\.Step[\s\S]*G15 TypeScript: editing feature\/flow rebuilds step/u);

test("guard 15 puts the registry's Laws module and the proofs importing it or Laws.F in a feature's cone, and no proof that reaches Laws.F only through another", () => {
  const proofs = {
    "Kernel/Laws/Flow.lean": "module\npublic import Kernel.Hooks\nimport all Kernel.Feature.Flow\n",
    "Kernel/Laws/Registry.lean": "module\npublic import Kernel.Registry\nimport all Kernel.Registry\n",
    "Kernel/Proofs/Step.lean": "module\npublic import Kernel.Laws.Registry\npublic import Kernel.Laws.Flow\n",
    "Kernel/Proofs/Lane.lean": "module\npublic import Kernel.Laws.Flow\n",
  };
  assert.deepEqual(rebuildFindings(fixture(proofs)), []);
  seeded(rebuildFindings, { ...proofs, "Kernel/Proofs/Later.lean": "module\npublic import Kernel.Proofs.Lane\n" },
    /G15 Lean: editing Kernel\.Feature\.Flow rebuilds Kernel\.Proofs\.Later, outside its cone/u);
});

test("guard 15 puts an admission's own laws and the admission registry's laws in its cone, and no other admission's laws", () => {
  const laws = {
    "Kernel/Admission/Profile.lean": "module\npublic import Kernel.IL.Types\n",
    "Kernel/Admission/Flow.lean": "module\npublic import Kernel.IL.Types\n",
    "Kernel/AdmissionRegistry.lean": "module\npublic import Kernel.Admission.Profile\npublic import Kernel.Admission.Flow\n",
    "Kernel/Laws/Admission/Profile.lean": "module\npublic import Kernel.Admission.Profile\nimport all Kernel.Admission.Profile\n",
    "Kernel/Laws/AdmissionRegistry.lean": "module\npublic import Kernel.AdmissionRegistry\nimport all Kernel.AdmissionRegistry\n",
  };
  assert.deepEqual(rebuildFindings(fixture(laws)), []);
  seeded(rebuildFindings, { ...laws, "Kernel/Laws/Admission/Flow.lean": "module\npublic import Kernel.Laws.Admission.Profile\n" },
    /G15 Lean: editing Kernel\.Admission\.Profile rebuilds Kernel\.Laws\.Admission\.Flow, outside its cone/u);
});

test("guard 15 puts a feature's namesake laws submodule in its cone, and no other laws submodule", () => {
  const laws = {
    "Kernel/Feature/Flow/Gates.lean": "module\npublic import Kernel.Hooks\n",
    "Kernel/Feature/Flow.lean": "module\npublic import Kernel.Feature.Flow.Gates\n",
    "Kernel/Laws/Flow/Gates.lean": "module\npublic import Kernel.Hooks\nimport all Kernel.Feature.Flow.Gates\n",
    "Kernel/Laws/Flow.lean": "module\npublic import Kernel.Laws.Flow.Gates\nimport all Kernel.Feature.Flow\n",
  };
  assert.deepEqual(rebuildFindings(fixture(laws)), []);
  seeded(rebuildFindings, { ...laws, "Kernel/Laws/Flow/Other.lean": "module\npublic import Kernel.Laws.Flow\n" },
    /G15 Lean: editing Kernel\.Feature\.Flow rebuilds Kernel\.Laws\.Flow\.Other, outside its cone/u);
});

test("guard 15 rejects a sixth direct importer and allows the three hubs", () => {
  const importers = Object.fromEntries(["A", "B", "C", "D", "E", "F"].map((name) => [`packages/kernel/src/il/${name}.ts`, `import { x } from "./query.js";\nexport { x };\n`]));
  seeded(rebuildFindings, { ...importers, "packages/kernel/src/il/query.ts": "export const x = 1;\n" }, /il\/query has 6 direct importers, above 5/u);
  const hub = Object.fromEntries(["A", "B", "C", "D", "E", "F"].map((name) => [`packages/kernel/src/il/${name}.ts`, `import { assertNever } from "./types.js";\nexport { assertNever };\n`]));
  assert.deepEqual(rebuildFindings(fixture(hub)), []);
});

test("guard 15 lets a hub's laws module pass five direct importers only while it stays in the hub layer", () => {
  const users = (target: string) => Object.fromEntries(["A", "B", "C", "D", "E", "F"].map((name) => [`Kernel/Laws/Step/${name}.lean`, `module\npublic import ${target}\n`]));
  const lawsState = "module\npublic import Kernel.State\nimport all Kernel.State\n";
  assert.deepEqual(rebuildFindings(fixture({ ...users("Kernel.Laws.State"), "Kernel/Laws/State.lean": lawsState })), []);
  seeded(rebuildFindings, { ...users("Kernel.Laws.State"), "Kernel/Laws/State.lean": `${lawsState}public import Kernel.Step\n` },
    /G15 Lean: Kernel\.Laws\.State, a hub's laws module, reaches Kernel\.Step, outside the hub layer/u);
  seeded(rebuildFindings, { ...users("Kernel.Laws.Flow"), "Kernel/Laws/Flow.lean": "module\npublic import Kernel.Feature.Flow\nimport all Kernel.Feature.Flow\n" },
    /G15 Lean: Kernel\.Laws\.Flow has 6 direct importers, above 5/u);
});

test("guard 15 reports each module's transitive importer cone, self excluded, and ranks the non-base modules on the real tree", () => {
  const graph: ImportGraph = new Map([["A", []], ["B", ["A"]], ["C", ["B", "A"]], ["D", ["B"]], ["E", ["Missing"]]]);
  assert.deepEqual([...importerCones(graph)], [["A", 3], ["B", 2], ["C", 0], ["D", 0], ["E", 0]], "C and D reach A through B once each, and A is not its own importer");
  const report = coneReportLines(tree).join("\n");
  assert.match(report, /^Lean importer cone of \d+ modules: max \d+, p90 \d+, median \d+$/mu);
  assert.match(report, /^TypeScript importer cone of \d+ modules: max \d+, p90 \d+, median \d+$/mu);
  const [, leanTail = "", typeScriptTail = ""] = report.split(/^(?:Lean|TypeScript) widest non-base cones.*$/mu);
  assert.match(leanTail, /^ {2}\d+ \(\d+\.\d%\) Kernel\./mu);
  assert.match(typeScriptTail, /^ {2}\d+ \(\d+\.\d%\) [a-z]/mu);
  assert.doesNotMatch(`${leanTail}${typeScriptTail}`, /\) (?:Kernel\.(?:IL\.Types|State|Hooks)\b|il\/types|state|hooks)\b/u, "the shape files are base, never ranked");
});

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

test("the growth probe holds the copies' build to its bound per copy and its modules to guard 15's", () => {
  // 86afaddc5's copies cost (211.7 - 181.3) / 3 = 10.1 s each on the reference runner (hosted run 46871279475).
  const timings = [{ module: "Kernel.FeatureCopy2.Flow", seconds: 4 }];
  assert.deepEqual(copyFindings(30.4, 3, timings), []);
  assert.deepEqual(copyFindings(30.4, 3, timings, 1.5), [
    { warning: "G22 fourfold kernel: each of the 3 copies built in 15.2 s on the reference runner (10.1 s here), above the 15 s bound" },
  ]);
  assert.deepEqual(copyFindings(30.4, 3, timings, 2.5), [
    "G22 fourfold kernel: each of the 3 copies built in 25.3 s on the reference runner (10.1 s here), above the 15 s bound",
  ]);
  assert.match(copyFindings(30.4, 3, [{ module: "Kernel.FeatureCopy2.Flow", seconds: 46 }]).join("\n"), /FeatureCopy2\.Flow took 46\.0 s, above 30 s/u);
  assert.match(copyFindings(30.4, 3, []).join("\n"), /read no module timings/u);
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

test("the growth probe copies each module under renamed namespaces and picks the largest module to edit", () => {
  const tree = fixture({
    "Kernel/Feature/Work.lean": "module\npublic import Kernel.Feature.Work.Call\nnamespace Kernel.Feature.Work\ndef a := 1\ndef b := 2\nend Kernel.Feature.Work\n",
    "Kernel/Feature/Work/Call.lean": "module\nnamespace Kernel.Feature.Work.Call\nend Kernel.Feature.Work.Call\n",
  });
  const created = inflateLayer(path.join(tree.root, "Kernel"), "Feature", [2]);
  assert.deepEqual(created.sort(), ["Kernel.Feature.FlowCopy2", "Kernel.Feature.WorkCopy2", "Kernel.Feature.WorkCopy2.Call"]);
  const copy = loadTree(tree.root).lean.find((source) => source.file === "Kernel/Feature/WorkCopy2.lean");
  assert.match(copy?.text ?? "", /public import Kernel\.Feature\.WorkCopy2\.Call/u);
  assert.match(copy?.text ?? "", /namespace Kernel\.Feature\.WorkCopy2\n/u);
  assert.match(worstModule(tree.root), /Work(Copy2)?\.lean$/u);
  assert.throws(() => worstModule(emptyFixture().root));
});

holdsItsGround("guard 17 (one writer per effect)", effectWriterFindings, {
  "packages/kernel/src/feature/data.ts": `import { emit, setVariable } from "../state.js";
export function store(state, hooks) { setVariable(state, "x"); hooks.outflow(state); return { ...state, occurrences: [] }; }
export function leak(state) { return emit(state, []); }
`,
}, /spread update writes State\.occurrences[\s\S]*pipeline hook outflow[\s\S]*emit called outside its writer|emit called outside its writer/u);

test("guard 17 gives each Token case one writer: deferred begins are stacked only by MultiInstance", () => {
  const deferring = `${stateTs}export function deferBegins(state, requests) { return { ...state, batchTokens: requests }; }\n`;
  assert.deepEqual(effectWriterFindings(fixture({
    "packages/kernel/src/state.ts": deferring,
    "packages/kernel/src/feature/multi-instance.ts": `import { deferBegins } from "../state.js";\nexport function begin(state) { return deferBegins(state, []); }\n`,
  })), []);
  seeded(effectWriterFindings, {
    "packages/kernel/src/state.ts": deferring,
    "packages/kernel/src/feature/flow.ts": `import { emit, deferBegins } from "../state.js";\nexport function gateway(state, flows) { return deferBegins(emit(state, flows), []); }\n`,
  }, /deferBegins called outside its writer \(deferred begins are stacked only by MultiInstance\)/u);
});

test("guard 17 lets no module but the Token's own build a deferred action until one is built (R-15)", () => {
  const token = "export enum TokenTag { Flow = \"flow\", Deferred = \"deferred\" }\n" +
    "export type Token = { readonly tag: TokenTag.Flow } | { readonly tag: TokenTag.Deferred; readonly scope: number };\n";
  const runs = "import { TokenTag } from \"./state.js\";\nexport function run(token) { switch (token.tag) { case TokenTag.Deferred: return 1; } }\n";
  assert.deepEqual(unbuiltVariantFindings(fixture({ "packages/kernel/src/state/token.ts": token, "packages/kernel/src/step.ts": runs })), []);
  seeded(unbuiltVariantFindings, {
    "packages/kernel/src/state/token.ts": token,
    "packages/kernel/src/feature/flow.ts": "import { TokenTag } from \"../state.js\";\nexport const later = (scope) => ({ tag: TokenTag.Deferred, scope });\n",
  }, /feature\/flow\.ts:2: builds TokenTag\.Deferred \(deferred actions are queued by none until one is built \(R-15\)\)/u);
  assert.match(unbuiltVariantFindings(fixture()).join("\n"), /TokenTag\.Deferred is not declared, so its rule read nothing/u);
});

test("guard 17 spells a called instance's identifier only at commit, in publication and in readers of committed names", () => seeded(
  effectWriterFindings, {
    "packages/kernel/src/state/key.ts": "export function instanceText(name) { return name; }\n",
    "packages/kernel/src/feature/work.ts": `import { instanceText } from "../state.js";\nexport function id(name) { return instanceText(name); }\n`,
  }, /instanceText called outside its writer \(a called instance's identifier is spelled only at commit/u));

test("guard 17 lets a body read a pending activation's number only through the Call's identity bound and the receiver order", () => seeded(
  effectWriterFindings, {
    "packages/kernel/src/state/key.ts": "export function instanceText(name) { return name; }\n",
    "packages/kernel/src/feature/work.ts": `import { ctxNameText } from "../hooks.js";\nexport function id(ctx, state, name) { return ctxNameText(ctx, state, name); }\n`,
  }, /ctxNameText called outside its writer \(a pending activation's number is read only/u));

test("guard 17 gives each summarized field one writer owner, the State layer with step (DC29)", () => {
  const park = "export function park(state, waiting) { return { ...state, slots: { ...state.slots, parked: [waiting] } }; }\n";
  assert.deepEqual(effectWriterFindings(fixture({
    "packages/kernel/src/state/summarized.ts": park,
    "packages/kernel/src/feature/multi-instance.ts": "export function enter(state, run) { return { ...state, slots: { ...state.slots, multiInstances: [run] } }; }\n",
  })), []);
  seeded(effectWriterFindings, { "packages/kernel/src/feature/flow.ts": park },
    /feature\/flow\.ts:1: spread update writes FeatureSlots\.parked, a summarized field, outside its owner/u);
  seeded(effectWriterFindings, {
    "packages/kernel/src/feature/work.ts": "export function rekind(state, openItems) { return { ...state, openItems }; }\n",
  }, /spread update writes State\.openItems, a summarized field/u);
  // Replacing a record that holds summarized fields, other than by a spread of it, writes every one below it.
  seeded(effectWriterFindings, {
    "packages/kernel/src/feature/compensation.ts": "export function store(state, compensation) { return { ...state, slots: { ...state.slots, compensation } }; }\n",
  }, /spread update writes Compensations\.runs, a summarized field/u);
  seeded(effectWriterFindings, {
    "packages/kernel/src/feature/scopes.ts": "export function reset(state, slots) { return { ...state, slots }; }\n",
  }, /spread update writes FeatureSlots\.parked, FeatureSlots\.held, Compensations\.runs, a summarized field/u);
  seeded(effectWriterFindings, { "packages/kernel/src/state.ts": "export function emit(state) { return state; }\n" },
    /no State or step module writes a summarized field, so the summarized-field rule read nothing/u);
});

// The Lean twin admits a writer's sub-modules by name prefix (`allowedFor` in scripts/kernel-effects.lean), so a State
// sub-module such as `state/removal.ts` is State here too, while a feature stays outside.
test("guard 17 admits a begin stage only in the begin pipeline", () => {
  seeded(effectWriterFindings, {
    "packages/kernel/src/feature/work.ts": `export function begin(hooks, state) { return hooks.enterActivity(state); }\n`,
  }, /feature\/work\.ts:1: pipeline hook enterActivity called outside Step's one pipeline/u);
  assert.deepEqual(effectWriterFindings(fixture({
    "packages/kernel/src/step/begin.ts": `export function begin(hooks, state) { return hooks.enterActivity(state); }\n`,
  })), []);
});

test("guard 17 reads a State update under another name or through Object.assign, and no other record's update", () => {
  seeded(effectWriterFindings, {
    "packages/kernel/src/feature/flow.ts": `import { emit } from "../state.js";\nexport function gateway(state, flows) {\n  const s = state;\n  return { ...emit(s, flows), x: { ...s, queuedTokens: [] } };\n}\n`,
  }, /feature\/flow\.ts:4: spread update writes State\.queuedTokens, a summarized field, outside its owner/u);
  seeded(effectWriterFindings, {
    "packages/kernel/src/feature/data.ts": `import { setVariable } from "../state.js";\nexport function store(payload, next: State) {\n  setVariable(next, "x");\n  return Object.assign({}, next, { variables: [] });\n}\n`,
  }, /feature\/data\.ts:4: spread update writes State\.variables outside state/u);
  seeded(effectWriterFindings, {
    "packages/kernel/src/feature/flow.ts": `import { emit } from "../state.js";\nexport function gateway(current: State, flows) {\n  const held = current.slots;\n  return { ...emit(current, flows), slots: { ...held, parked: [] } };\n}\n`,
  }, /feature\/flow\.ts:4: spread update writes FeatureSlots\.parked, a summarized field, outside its owner/u);
  assert.deepEqual(effectWriterFindings(fixture({
    "packages/kernel/src/feature/flow.ts": `import { emit } from "../state.js";\nexport function gateway(state, flows, ctx) {\n  const s = ctx;\n  return [emit(state, flows), { ...s, variables: [] }, Object.assign({}, ctx, { queuedTokens: [] })];\n}\n`,
  })), []);
});

test("guard 17 reads a State sub-module as State, as the Lean rule does", () => {
  const removal = `import { removeOccurrence } from "../state.js";
export function removeOccurrence(state, id) { return { ...state, occurrences: [] }; }
export function cancelOccurrence(state, id) { return removeOccurrence(state, id); }
`;
  assert.deepEqual(effectWriterFindings(fixture({
    "packages/kernel/src/state/removal.ts": removal,
    "packages/kernel/src/step.ts": `import { cancelOccurrence } from "./state/removal.js";\nexport function step(state) { return cancelOccurrence(state, 1); }\n`,
  })).filter((line) => !line.startsWith("G17:")), []);
  seeded(effectWriterFindings, {
    "packages/kernel/src/state/removal.ts": removal,
    "packages/kernel/src/feature/scopes.ts": `import { cancelOccurrence } from "../state/removal.js";\nexport function leave(state) { return cancelOccurrence(state, 1); }\n`,
  }, /cancelOccurrence called outside its writer/u);
});

test("guard 17 admits a pipeline hook call in the begin pipeline, as the Lean rule admits Kernel.Step.Begin, and no other module", () => {
  const call = "export function writeStart(hooks, ctx, scope, writes, state) { return hooks.writeOutputs(ctx, scope, writes, 0, state); }\n";
  assert.deepEqual(effectWriterFindings(fixture({ "packages/kernel/src/step/begin.ts": call })).filter((line) => line.includes("pipeline hook")), []);
  seeded(effectWriterFindings, { "packages/kernel/src/step/offer.ts": call },
    /G17 packages\/kernel\/src\/step\/offer\.ts:1: pipeline hook writeOutputs called outside Step's one pipeline/u);
});

const hookFiles = (leanRegistry: string, tsRegistry: string): Readonly<Record<string, string>> => ({
  "Kernel/Hooks.lean": `module
public import Kernel.State
def refuse (code : String) : Outcome := .error (.unsupported code)
structure Hooks where
  /-- A transition hook. -/
  arriveGateway : Nat → State → Outcome := fun _ _ => refuse "gateway"
  select : Nat → State → Except Failure Nat := fun _ _ => .error (.semanticFailure .invariant "select")
  -- Notifications
  cancelled : Nat → State → Outcome := fun _ state => .ok state
  -- Queries and the evaluator
  evaluate : Nat → Evaluation := fun _ => .failure "no-evaluator"
  catches : Nat → Option Nat := fun _ => none
  competes : Nat → Bool := fun _ => false
  startsFired : Nat → Except Failure (List Nat) := fun _ => .ok []
`,
  "Kernel/Registry.lean": `module\npublic import Kernel.Feature.Flow\nnamespace Kernel.Registry\ndef hooks : Hooks :=\n  { ${leanRegistry} }\nend Kernel.Registry\n`,
  "packages/kernel/src/hooks.ts": `function refuse(code) { return code; }
export const defaultHooks: Hooks = {
  arriveGateway: () => refuse("gateway"),
  select: () => semanticFailure(SemanticCause.Invariant, "select"),
  cancelled: (_ctx, _occurrence, state) => committed(state),
  evaluate: () => ({ tag: EvaluationTag.Failure, code: "no-evaluator" }),
  catches: () => null,
  competes: () => false,
  startsFired: () => committed([]),
};
`,
  "packages/kernel/src/registry.ts": `import { gateway } from "./feature/flow.js";\nexport const hooks: Hooks = {\n  ...defaultHooks,\n  ${tsRegistry}\n};\n`,
});

test("the hook-defaults guard (KD7) needs every failing default filled, in both languages, and fails on an empty tree", () => {
  const lean = "arriveGateway := Feature.Flow.gateway\n    select := fun state => .ok state";
  const typeScript = "arriveGateway: gateway,\n  select: (state) => state,";
  assert.deepEqual(hookDefaultFindings(fixture(hookFiles(lean, typeScript))), []);
  assert.deepEqual(hookDefaultFindings(fixture(hookFiles("arriveGateway := Feature.Flow.gateway", "select: (state) => state,"))), [
    "KD7 hook defaults Kernel/Registry.lean: the registry leaves select to its failing default, which would run in production",
    "KD7 hook defaults packages/kernel/src/registry.ts: the registry leaves arriveGateway to its failing default, which would run in production",
  ]);
  assert.equal(hookDefaultFindings(emptyFixture()).length, 2, "an empty tree must fail in both languages");
});

/** The clean hook sources with each `[file, from, to]` applied, failing when a `from` is absent so a seed cannot silently do nothing. */
function seededHooks(...edits: ReadonlyArray<readonly [string, string, string]>): Readonly<Record<string, string>> {
  const files: Record<string, string> = { ...hookFiles("arriveGateway := Feature.Flow.gateway\n    select := fun state => .ok state", "arriveGateway: gateway,\n  select: (state) => state,") };
  for (const [file, from, to] of edits) {
    const text = files[file] ?? "";
    assert.ok(text.includes(from), `${file} holds ${from}`);
    files[file] = text.replace(from, to);
  }
  return files;
}

test("the hook-defaults guard (OD2 (1)) holds every transition default to a refusal, every notification to a no-op and every query to its absent answer", () => {
  const lean = "Kernel/Hooks.lean";
  const typeScript = "packages/kernel/src/hooks.ts";
  assert.deepEqual(hookDefaultFindings(fixture(seededHooks())), []);
  const failing = (edits: ReadonlyArray<readonly [string, string, string]>) => hookDefaultFindings(fixture(seededHooks(...edits))).join("\n");
  assert.match(failing([[lean, 'fun _ state => .ok state', 'fun _ _ => refuse "cancelled"']]), /Kernel\/Hooks\.lean:\d+: notification cancelled does not default to a no-op/u);
  assert.match(failing([[lean, 'fun _ state => .ok state', 'fun _ state => .error state']]), /notification cancelled does not default to a no-op/u);
  assert.match(failing([[typeScript, "committed(state),\n  evaluate", "committed(initialState),\n  evaluate"]]), /packages\/kernel\/src\/hooks\.ts:\d+: notification cancelled does not default to a no-op/u);
  assert.match(failing([[lean, "fun _ => none", "fun _ => some 0"]]), /Kernel\/Hooks\.lean:\d+: query catches does not default to its feature-absent answer/u);
  assert.match(failing([[lean, "fun _ => false", "fun _ => true"]]), /query competes does not default to its feature-absent answer/u);
  assert.match(failing([[typeScript, "startsFired: () => committed([])", "startsFired: () => committed([1])"]]), /hooks\.ts:\d+: query startsFired does not default to its feature-absent answer/u);
  assert.match(failing([[typeScript, "tag: EvaluationTag.Failure", "tag: EvaluationTag.Success"]]), /query evaluate does not default to its feature-absent answer/u);
  assert.match(failing([[lean, 'fun _ _ => .error (.semanticFailure .invariant "select")', "fun _ _ => .ok 0"]]), /query select does not default to its feature-absent answer/u);
  assert.match(failing([[lean, 'fun _ _ => refuse "gateway"', "fun _ state => .ok state"]]), /Kernel\/Hooks\.lean:\d+: transition or input hook arriveGateway does not default to a refusal/u);
  assert.match(failing([[typeScript, 'arriveGateway: () => refuse("gateway")', "arriveGateway: () => committed(0)"]]), /hooks\.ts:\d+: transition or input hook arriveGateway does not default to a refusal/u);
  assert.match(failing([[lean, "  startsFired :", "  novel : Nat → Bool := fun _ => true\n  startsFired :"]]), /query novel has no declared feature-absent answer/u);
  assert.match(failing([[typeScript, "  competes:", "  mystery: () => null,\n  competes:"]]), /hooks\.ts:\d+: mystery is no field of Kernel\/Hooks\.lean's structure Hooks/u);
  assert.match(failing([[lean, "  -- Notifications\n", ""]]), /Kernel\/Hooks\.lean: structure Hooks has no `-- Notifications` section/u);
});

test("the hook-defaults guard (KD7) holds a begin stage to an invariant-error default the registry fills, as a stage, not a query", () => {
  const lean = "Kernel/Hooks.lean";
  const typeScript = "packages/kernel/src/hooks.ts";
  // A stage answers the next state with more than an `Outcome` (`Except Failure (State × _)`), so its class is read off
  // its result type, never from a list of names.
  const stage = (name: string): ReadonlyArray<readonly [string, string, string]> => [
    [lean, "  select : Nat", `  ${name} : Nat → State → Except Failure (State × Option Nat) := fun _ _ => .error (.semanticFailure .invariant "${name}")\n  select : Nat`],
    [typeScript, "  select: () =>", `  ${name}: () => semanticFailure(SemanticCause.Invariant, "${name}"),\n  select: () =>`],
    ["Kernel/Registry.lean", "select := fun state", `${name} := Feature.Work.${name}\n    select := fun state`],
    ["packages/kernel/src/registry.ts", "select: (state) => state,", `${name}: ${name},\n  select: (state) => state,`],
  ];
  const findings = (edits: ReadonlyArray<readonly [string, string, string]>) => hookDefaultFindings(fixture(seededHooks(...edits))).join("\n");
  assert.equal(findings(stage("enterNovel")), "", "a stage needs no declared feature-absent answer");
  const [hookField, tsDefault, leanFilled, tsFilled] = stage("enterNovel");
  assert.ok(hookField !== undefined && tsDefault !== undefined && leanFilled !== undefined && tsFilled !== undefined);
  assert.match(findings([[hookField[0], hookField[1], hookField[2].replace('.error (.semanticFailure .invariant "enterNovel")', ".ok (0, none)")], tsDefault, leanFilled, tsFilled]),
    /Kernel\/Hooks\.lean:\d+: stage enterNovel does not default to an invariant error/u);
  assert.match(findings([hookField, [tsDefault[0], tsDefault[1], tsDefault[2].replace('semanticFailure(SemanticCause.Invariant, "enterNovel")', "committed([0, null])")], leanFilled, tsFilled]),
    /hooks\.ts:\d+: stage enterNovel does not default to an invariant error/u);
  assert.match(findings([hookField, tsDefault, tsFilled]),
    /Kernel\/Registry\.lean: the registry leaves enterNovel to its failing default, which would run in production/u);
  // The class follows the result type: a hook named like a transition (`arriveGateway`) that answers a value keeps no refusal default.
  const [arriveField, ...arriveRest] = stage("arriveNovel");
  assert.ok(arriveField !== undefined);
  assert.match(findings([[arriveField[0], arriveField[1], arriveField[2].replace('.error (.semanticFailure .invariant "arriveNovel")', 'refuse "arriveNovel"')], ...arriveRest]),
    /Kernel\/Hooks\.lean:\d+: stage arriveNovel does not default to an invariant error/u);
});

test("the unit-key guard (KD7) holds a node to its two builders and each comparator to its cached reads, and fails on an empty tree", () => {
  const file = "packages/kernel/src/state/key.ts";
  const keys = readFileSync(path.join(tree.root, file), "utf8");
  assert.deepEqual(unitKeyFindings(fixture({ [file]: keys })), []);
  seeded(unitKeyFindings, { [file]: keys, "packages/kernel/src/step/forge.ts": "export const forge = (key) => ({ ...key, fingerprint: 0n });\n" },
    /KD7 unit keys packages\/kernel\/src\/step\/forge\.ts:1: builds a unit key node outside unitRoot and pushUnit/u);
  const header = "export function compareUnitKey(left: UnitKey, right: UnitKey): number {\n";
  assert.ok(keys.includes(header));
  seeded(unitKeyFindings, { [file]: keys.replace(header, `${header}  const roots = compareUnitRoot(left.root, right.root);\n  if (roots !== 0) return roots;\n`) },
    /KD7 unit keys compareUnitKey: reads compareUnitRoot, depth, fingerprint, comparePath, not its cached fields depth, fingerprint first/u);
  assert.notDeepEqual(unitKeyFindings(emptyFixture()), [], "an empty tree must fail");
});

test("the run-log guard (KD7) holds the log to its one reader and a unit-keyed map's order to its owners, and fails on an empty tree", () => {
  const owners = ["packages/kernel/src/step/order.ts", "packages/kernel/src/step/commit.ts", "packages/kernel/src/state.ts"];
  const real: Record<string, string> = Object.fromEntries(owners.map((file) => [file, readFileSync(path.join(tree.root, file), "utf8")]));
  assert.deepEqual(runLogFindings(fixture({ ...real, "packages/kernel/src/step/issues.ts": "export const issues = (state) => orderedEntries(state.issued);\n" })), [], "the issue table is keyed by issue");
  for (const [module, text, pattern] of [
    ["feature/work", "export function peek(log, key) { return runPosition(log, key); }", /KD7 run log packages\/kernel\/src\/feature\/work\.ts:1: reads the run log through runPosition outside orderKey and runPositions/u],
    ["feature/flow", "export function peek(log, key) { return runPositions(log)(key); }", /KD7 run log packages\/kernel\/src\/feature\/flow\.ts:1: reads the run log through runPositions outside compact and orderJournal/u],
    ["step/peek", "export function size(log) { return log.positions; }", /KD7 run log packages\/kernel\/src\/step\/peek\.ts:1: reads the run log's positions outside runRecord and runPosition/u],
    ["step/first", "export function first(state) { return orderedEntries(state.queuedSignals)[0]; }", /KD7 run log packages\/kernel\/src\/step\/first\.ts:1: reads the iteration order of a unit-keyed map/u],
    ["step/last", "export const last = (q: OrderedMap<UnitKey, T>) => orderedEntries(q);", /last\.ts:1: reads the iteration order of a unit-keyed map/u],
    ["step/values", "export function all(state) { return orderedValues(state.queuedSignals); }", /values\.ts:1: reads the iteration order of a unit-keyed map/u],
    ["step/select", "export function some(state) { return orderedSelect(state.queuedTokens, () => true); }", /select\.ts:1: reads the iteration order of a unit-keyed map/u],
    ["step/find", "export function first(state) { return orderedFind(state.transitions, () => true); }", /find\.ts:1: reads the iteration order of a unit-keyed map/u],
    ["step/alias", "type Queue = OrderedMap<UnitKey, T>;\ntype Keyed<K, V> = OrderedMap<K, V>;", /alias\.ts:1: aliases a map keyed by unit \(Queue\)[^]*alias\.ts:2: aliases a map keyed by unit \(Keyed\)/u],
  ] as const) seeded(runLogFindings, { ...real, [`packages/kernel/src/${module}.ts`]: `${text}\n` }, pattern);
  assert.notDeepEqual(runLogFindings(emptyFixture()), [], "an empty tree must fail");
});

test("the raw-flag guard (KD7) holds an Event Sub-Process's flag to its two owners, and fails on an empty tree", () => {
  const owners = ["packages/kernel/src/feature/scopes.ts", "packages/kernel/src/admission/scopes.ts"];
  const real: Record<string, string> = Object.fromEntries(owners.map((file) => [file, readFileSync(path.join(tree.root, file), "utf8")]));
  assert.deepEqual(rawFlagFindings(fixture(real)), []);
  const switchOver = (clause: string): string =>
    `export function peek(payload) {\n  const kind = payload.kind;\n  switch (kind.tag) {\n    case ScopeKindTag.EventSubProcess:\n      ${clause}\n` +
    "    case ScopeKindTag.Embedded:\n    case ScopeKindTag.Transaction:\n      return null;\n  }\n}\n";
  for (const [module, text, pattern] of [
    ["feature/propagation", switchOver("return kind.interrupting;"), /KD7 raw flag packages\/kernel\/src\/feature\/propagation\.ts:5: reads the interrupting flag outside its owners/u],
    ["admission/flow/closure", switchOver("const { interrupting } = kind;\n      return interrupting;"), /closure\.ts:5: hands a value narrowed to the Event Sub-Process variant on/u],
    ["feature/scopes/leak", switchOver("return kind;"), /leak\.ts:5: hands a value narrowed to the Event Sub-Process variant on/u],
    ["admission/types", "type Handler = Extract<ScopeKind, { tag: ScopeKindTag.EventSubProcess }>;", /types\.ts:1: names the Event Sub-Process variant outside a switch case/u],
  ] as const) seeded(rawFlagFindings, { ...real, [`packages/kernel/src/${module}.ts`]: `${text}\n` }, pattern);
  const file = "packages/kernel/src/feature/scopes.ts";
  seeded(rawFlagFindings, { ...real, [file]: (real[file] ?? "").replace("return [kind.start, kind.interrupting];", "return [kind.start, true];") },
    /the owner eventStart \(packages\/kernel\/src\/feature\/scopes\.ts\) reads no flag/u);
  assert.notDeepEqual(rawFlagFindings(emptyFixture()), [], "an empty tree must fail");
});

holdsItsGround("guard 19 (field liveness)", fieldLivenessFindings, {
  "packages/kernel/src/feature/data.ts": `import { setVariable } from "../state.js";\nexport function store(state) { return setVariable(state, "x"); }\n`,
}, /IL field assignee is read by no non-codec module/u);

test("guard 19 counts a member read in an IL type helper, never an IL declaration or a codec read", () => {
  const unread = `import { setVariable } from "../state.js";\nexport function store(state) { return setVariable(state, "x"); }\n`;
  const ilTypes = `export enum ElementTag { Task = "task", Gateway = "gateway" }
export enum WorkTag { None = "none", User = "user" }
export function assertNever(value: never): never { throw new Error(String(value)); }
export interface Payload { readonly assignee: string; }
export type Work = { readonly tag: WorkTag };
`;
  assert.deepEqual(fieldLivenessFindings(fixture({
    "packages/kernel/src/feature/data.ts": unread,
    "packages/kernel/src/il/types.ts": `${ilTypes}export function payloadAssignee(payload: Payload): string { return payload?.assignee; }\n`,
  })), []);
  seeded(fieldLivenessFindings, {
    "packages/kernel/src/feature/data.ts": unread,
    "packages/kernel/src/il/types.ts": `${ilTypes}export interface Other { assignee: string, tag: WorkTag }\nexport type Pair = { assignee: string };\n`,
  }, /IL field assignee is read by no non-codec module/u);
  seeded(fieldLivenessFindings, {
    "packages/kernel/src/feature/data.ts": unread,
    "packages/kernel/src/il/codec.ts": "export const decode = (payload) => payload.assignee;\n",
  }, /IL field assignee is read by no non-codec module/u);
});

holdsItsGround("guard 20 (refusal parity)", refusalParityFindings, {
  "Kernel/Feature/Flow.lean": `module
def f (x : Nat) : Except Failure Nat := .error (.unsupported "work-user-assignee")
def g (x : Nat) : Except Failure Nat := .error (.unsupported "not-admitted")
`,
  "packages/kernel/src/hooks.ts": `export const a = failed(FailureTag.Unsupported, "also-not-admitted");
// dynamic-only(capacity): a host evaluator answers after admission.
export const b = failed(FailureTag.Unsupported, "marked-dynamic");
`,
}, /Kernel\/Feature\/Flow\.lean:3: runtime unsupported "not-admitted"[\s\S]*"also-not-admitted"/u);

test("guard 20 matches admission codes across spellings and honours the dynamic-only mark", () => {
  const findings = refusalParityFindings(fixture({
    "Kernel/Feature/Flow.lean": `module
def f : Except Failure Nat := .error (.unsupported "work-user-assignee")
-- dynamic-only(capacity): the host answers this after admission.
def g : Except Failure Nat := .error (.unsupported "marked-dynamic")
`,
  }));
  assert.deepEqual(findings, []);
});

test("guard 20 reads runtime codes only, so a law naming an unsupported outcome is no runtime site", () => {
  assert.deepEqual(refusalParityFindings(fixture({
    "Kernel/Laws/Population.lean": `module
def Stop (entry : Failure) : Prop := entry = .unsupported "never-admitted"
`,
  })), []);
});

holdsItsGround("guard 11 (bounded wire numbers)", boundedNumberFindings, {
  "Kernel/Run.lean": "module\ndef deployedAt (input : Json) := input.getNat?\n",
}, /G11 Kernel\/Run\.lean:2: raw JSON number read input\.getNat\?/u);

holdsItsGround("guard 11 (codec tables)", codecTableFindings, {
  "packages/kernel/src/il/codec/stimulus.ts": "function triggerFromJson(json) {\n  switch (kindOf(json)) {\n    case \"none\": return 1;\n  }\n}\nfunction channelFromJson(json) {\n  const kind = kindOf(json);\n  if (kind.value === \"direct\") return 2;\n}\n",
  "packages/kernel/src/run/population.ts": "export function commandFromJson(kind, json) {\n  switch (kind) { case \"publish\": return 3; }\n}\n" +
    "export function entryFromJson(json) {\n  if (\"start\" === kind) return 4;\n  if (kindOf(json).value === \"skip\") return 5;\n" +
    "  const read = Object.hasOwn(entries, kind) ? entries[kind] : undefined;\n}\nconst entries = { start: 1 };\n",
}, /stimulus\.ts:3: case "none"[\s\S]*stimulus\.ts:8: compares kind with "direct"[\s\S]*population\.ts:2: case "publish"[\s\S]*population\.ts:5: compares kind with "start"[\s\S]*population\.ts:6: compares kind with "skip"[\s\S]*population\.ts:7: reads entries through a plain object/u);

test("guard 11's codec-table scan admits enum switches, character scans and string cases outside a decoder", () => {
  assert.deepEqual(codecTableFindings(fixture({
    "packages/kernel/src/il/codec/stimulus.ts": "export function triggerToJson(trigger) {\n  switch (trigger.tag) { case StartTriggerTag.None: return \"none\"; }\n}\nfunction split(text) { for (const char of text) if (char === \":\") return 1; }\n" +
      "function kindOf(json) { return Object.hasOwn(json, \"kind\") ? json[\"kind\"] : null; }\nfunction member(json, key) { return Object.hasOwn(json, key) ? json[key] : null; }\n",
    "packages/kernel/src/feature/flow.ts": "function label(kind) { switch (kind) { case \"x\": return 1; } }\n",
  })), []);
});

test("guard 11 honours the bounded decoder's justified read", () => {
  assert.deepEqual(boundedNumberFindings(fixture({
    "Kernel/Run.lean": "module\n-- guard-exception(11): the bounded decoder itself reads the number\ndef bounded (json : Json) := json.getInt?\n",
  })), []);
});

holdsItsGround("guard 16 (unit cases through the Lean-paired helper)", unitPairingFindings, {
  "packages/kernel/test/slice.test.ts": `import { run, type Program } from "@bpmn-lean/kernel";\nrun();\n`,
}, /G16 packages\/kernel\/test\/slice\.test\.ts:1: reaches the TypeScript kernel outside/u);

test("guard 16 refuses a helper that passes on kernel behavior and a dynamic kernel import, and reads no comment", () => {
  seeded(unitPairingFindings, {
    "packages/kernel/test/lean-paired.ts": `export { WorkTag, run } from "@bpmn-lean/kernel";\n`,
  }, /lean-paired\.ts:1: the helper passes on run, which is no kernel enum/u);
  seeded(unitPairingFindings, {
    "packages/kernel/test/slice.test.ts": `const kernel = await import("../dist/index.js");\n`,
  }, /slice\.test\.ts:1: reaches the kernel by a dynamic import/u);
  assert.deepEqual(unitPairingFindings(fixture({
    "packages/kernel/test/slice.test.ts": `/** import { run } from "@bpmn-lean/kernel"; */\n// import { step } from "@bpmn-lean/kernel";\n`,
  })), []);
  assert.match(unitPairingFindings(fixture({ "packages/kernel/test/lean-paired.ts": null })).join("\n"), /G16: read no packages\/kernel\/test\/lean-paired\.ts/u);
});

holdsItsGround("guard 24 (justified rules)", justifiedRuleFindings, {
  "packages/kernel/src/feature/flow.ts": `// The frozen evaluator orders the arrivals this way.\nexport function gateway(state) { return state; }\n`,
}, /rule justified by "frozen evaluator"/u);

test("guard 24 accepts a past result cited beside a BPMN clause or register identifier", () => {
  assert.deepEqual(justifiedRuleFindings(fixture({
    "packages/kernel/src/feature/flow.ts": `// BPMN 2.0.2 §13.5.6; the retained baselines agree.\nexport function gateway(state) { return state; }\n`,
  })), []);
  assert.deepEqual(justifiedRuleFindings(fixture({
    "packages/kernel/src/feature/flow.ts": `// CIB-EXT-0020, and the baseline agrees.\nexport function gateway(state) { return state; }\n`,
  })), []);
});

test("guard 18 fails above a budget, on an unbudgeted type and on no sites", () => {
  assert.deepEqual([...tsMatchSiteCounts(clean)], [["ElementTag", 1], ["WorkTag", 1]]);
  assert.deepEqual(fanOutFindings(new Map([["ElementTag", 1]]), { ElementTag: 1 }), []);
  assert.deepEqual(fanOutFindings(new Map([["ElementTag", 2]]), { ElementTag: 1 }), ["G18: 2 match sites on ElementTag, above its budget of 1"]);
  assert.match(fanOutFindings(new Map([["NewTag", 1]]), {})[0] ?? "", /no site budget/u);
  assert.match(fanOutFindings(new Map(), {})[0] ?? "", /read no guarded match sites/u);
});

test("guard 18 limits a commit outside kernel-shape to eight modules, a pair counting once", () => {
  const paired = Array.from({ length: 9 }, (_, index) => [`Kernel/Feature/F${index}.lean`, `packages/kernel/src/feature/f${index}.ts`]).flat();
  const within = Array.from({ length: 8 }, (_, index) => [`Kernel/Feature/F${index}.lean`, `packages/kernel/src/feature/f${index}.ts`]).flat();
  assert.deepEqual(commitScopeFindings([{ sha: "a".repeat(40), subject: "feat(kernel): small", files: within }]), []);
  assert.deepEqual(commitScopeFindings([{ sha: "a".repeat(40), subject: "feat(kernel-shape): wide", files: paired }]), []);
  assert.match(commitScopeFindings([{ sha: "a".repeat(40), subject: "feat(kernel): wide", files: paired }])[0] ?? "", /changes 9 kernel modules, above 8/u);
  assert.match(commitScopeFindings([])[0] ?? "", /read no commits/u);
});

test("guard 21 fails on a missing row, entry or fixture and on a decode failure, and passes when both kernels decode", () => {
  const decodes = { typeScript: () => null, lean: () => null };
  assert.deepEqual(shapeSufficiencyFindings(clean.root, decodes), []);
  const missingFixture = fixture({ "packages/kernel/test/fixtures/rows/PC-CF-02.json": null });
  assert.match(shapeSufficiencyFindings(missingFixture.root, decodes).join("\n"), /G21 PC-CF-02: fixture PC-CF-02\.json is missing/u);
  const missingEntry = fixture({ "docs/kernel/ROW-TRACEABILITY-MAP.md": "| PC-JOURNEY-01 | n/a | - | x |\n" });
  assert.match(shapeSufficiencyFindings(missingEntry.root, decodes).join("\n"), /G21 PC-CF-02: no traceability entry/u);
  assert.match(shapeSufficiencyFindings(clean.root, { typeScript: () => "bad", lean: () => null }).join("\n"), /does not decode in the TypeScript kernel: bad/u);
  assert.match(shapeSufficiencyFindings(clean.root, { typeScript: () => null, lean: () => "bad" }).join("\n"), /does not decode in the Lean kernel: bad/u);
  assert.match(shapeSufficiencyFindings(emptyFixture().root, decodes)[0] ?? "", /read no coverage target rows/u);
});

// A generic decodable program copied to every row would pass a decode-only check while proving nothing about the row.
test("guard 21 refuses a row fixture that does not carry the IL members its traceability entry names", () => {
  assert.deepEqual(rowFixtureFindings(clean.root), []);
  const generic = fixture({ "packages/kernel/test/fixtures/rows/PC-CF-02.json": `{"kind": "parallel"}\n` });
  assert.deepEqual(rowFixtureFindings(generic.root), ["G21 PC-CF-02: fixture PC-CF-02.json carries no GatewayKind.exclusive, Flow.condition"]);
  const malformed = fixture({ "packages/kernel/test/fixtures/rows/PC-CF-02.json": "{\n" });
  assert.match(rowFixtureFindings(malformed.root)[0] ?? "", /G21 PC-CF-02: fixture PC-CF-02\.json is not JSON/u);
  assert.match(rowFixtureFindings(emptyFixture().root)[0] ?? "", /read no coverage target rows/u);
});

test("the structural guards of kernel-structure.ts reject seeded violations and fail on empty inputs", () => {
  const seededTree = fixture({
    "Kernel/Hooks.lean": `module\nimport all Kernel.Step\n`,
    "Kernel/Step.lean": `module\n${"def x := 1\n".repeat(650)}`,
    "Kernel/Feature/Huge.lean": `module\n${"def y := 1\n".repeat(1600)}`,
    "Kernel/Feature/Marked.lean": `module\n-- guard-exception(10): a split would cycle through the owning feature\n${"def z := 1\n".repeat(1600)}`,
    "packages/kernel/src/index.ts": `export * from "./run.js";\n`,
  });
  const shape = shapeFindings(seededTree.root).join("\n");
  assert.match(shape, /Kernel\/Step\.lean: \d+ nonblank lines, above Step's 600/u);
  assert.match(shape, /Kernel\/Feature\/Huge\.lean: \d+ nonblank lines, above 1,200/u);
  assert.doesNotMatch(shape, /Marked\.lean/u, "a file above the ceiling with a size-exception mark passes guard 10");
  assert.match(shape, /Kernel\/Hooks\.lean: import all outside Laws/u);
  assert.match(shape, /index\.ts: export \*/u);
  assert.match(pairingFindings(fixture({ "packages/kernel/src/feature/orphan.ts": "export const o = 1;\n" }).root).join("\n"), /TypeScript module without a Lean pair: feature\/orphan/u);
  const codecTree = fixture({ "packages/kernel/src/state/codec.ts": "export const c = 1;\n" }).root;
  assert.doesNotMatch(pairingFindings(codecTree).join("\n"), /state\/codec/u, "the State codec is guard 8's one named exemption");
  const siblingTree = fixture({ "packages/kernel/src/state/codec.ts": "export const c = 1;\n", "packages/kernel/src/state/codec-extra.ts": "export const e = 1;\n" }).root;
  assert.match(pairingFindings(siblingTree).join("\n"), /TypeScript module without a Lean pair: state\/codecextra/u, "a sibling of the exempt module still needs its Lean pair");
  assert.notDeepEqual(structureInputFindings(emptyFixture()), [], "an empty tree must fail the structural input check");
  assert.deepEqual(structureInputFindings(clean), []);
  assert.match(structureInputFindings(fixture({ "packages/bpmn-source/src/kernel-reader/model.ts": null })).join("\n"),
    /G23: read no packages\/bpmn-source\/src\/kernel-reader\/model\.ts/u, "a renamed bpmn-source reader must fail the structural input check");
});

/** A temporary kernel tree whose `profiles/` is the repository's own catalog, so a seed quotes an identifier that is live. */
function treeWithLiveCatalog(overrides: Readonly<Record<string, string | null>>): string {
  const { root } = fixture(overrides);
  cpSync(path.join(repositoryRoot, "profiles"), path.join(root, "profiles"), { recursive: true });
  return root;
}

test("guard 7 fails a quoted live profile identifier in either kernel language and reads the identifiers from the catalog", () => {
  const live = readdirSync(path.join(repositoryRoot, "profiles"), { withFileTypes: true }).filter((entry) => entry.isDirectory()).map((entry) => entry.name);
  for (const id of ["bpmn-2.0.2", "cibseven-2.2.0", "cibseven-2.2.0-scope-chain"]) assert.ok(live.includes(id), `${id} is a live profile`);
  const seeds: Record<string, string> = {};
  live.forEach((id, index) => {
    seeds[`Kernel/Feature/Seed${index}.lean`] = `module\ndef p := "${id}"\n`;
    seeds[`packages/kernel/src/feature/seed${index}.ts`] = `export const p = \`${id}\`;\nexport const q = '${id}';\n`;
  });
  const findings = profileLiteralFindings(treeWithLiveCatalog(seeds));
  live.forEach((id, index) => {
    assert.ok(findings.includes(`Kernel/Feature/Seed${index}.lean:2: profile identifier ${id}`), `${id} in Lean`);
    assert.ok(findings.includes(`packages/kernel/src/feature/seed${index}.ts:1: profile identifier ${id}`), `${id} in a TypeScript template literal`);
    assert.ok(findings.includes(`packages/kernel/src/feature/seed${index}.ts:2: profile identifier ${id}`), `${id} in a TypeScript string`);
  });
  const prose = treeWithLiveCatalog({
    "Kernel/Feature/Prose.lean": 'module\n/-- Both are restrictions of the `bpmn-2.0.2` meaning, as "cibseven-2.2.0" differs. -/\n-- "cibseven-2.2.0-scope-chain"\ndef p := 1\n',
    "packages/kernel/src/feature/prose.ts": "// the `cibseven-2.2.0` profile\nexport const p = 1;\n",
  });
  assert.deepEqual(profileLiteralFindings(prose), [], "a comment naming a profile is prose, not a literal");
});

test("guard 7 fails when the catalog yields no identifier", () => {
  assert.match(profileLiteralFindings(fixture().root).join("\n"), /G7: read no profile identifier/u);
  assert.match(profileLiteralFindings(emptyFixture().root).join("\n"), /G7: read no profile identifier/u);
  const unreadable = fixture({ "profiles/broken/profile.json": '{"kind": "semanticProfile"}\n' }).root;
  assert.match(profileLiteralFindings(unreadable).join("\n"), /profiles\/broken\/profile\.json: no string `id`/u);
});

const tree = loadTree();

for (const [name, guard] of [
  ["guard 1", closedDispatchFindings],
  ["guard 2", noCatchAllFindings],
  ["guard 3", mirrorEnumerationFindings],
  ["guard 6", proofPlacementFindings],
  ["guard 9", shapeLimitFindings],
  ["guard 12", refusalTestFindings],
  ["guard 12 (reader codes)", readerCodeFindings],
  ["guard 13", singleEntryFindings],
  ["guard 13 (dynamic code)", dynamicCodeFindings],
  ["guard 14", discoveryFindings],
  ["guard 15 (options)", kernelOptionFindings],
  ["guard 15 (heartbeat cap)", heartbeatCapFindings],
  ["guard 15 (rebuild model)", rebuildFindings],
  ["guard 17", effectWriterFindings],
  ["guard 17 (unbuilt variants)", unbuiltVariantFindings],
  ["the hook-defaults guard (KD7)", hookDefaultFindings],
  ["the unit-key guard (KD7)", unitKeyFindings],
  ["the run-log guard (KD7)", runLogFindings],
  ["the raw-flag guard (KD7)", rawFlagFindings],
  ["guard 19", fieldLivenessFindings],
  ["guard 20", refusalParityFindings],
  ["the run-order table guard (DC28)", orderClassFindings],
  ["guard 23 (structural inputs)", structureInputFindings],
  ["guard 11 (bounded wire numbers)", boundedNumberFindings],
  ["guard 11 (codec tables)", codecTableFindings],
  ["guard 24", justifiedRuleFindings],
  ["the bound-agreement guard (HD7)", boundAgreementFindings],
  ["the stray-bound-literal guard (HD7)", strayBoundLiteralFindings],
  ["guard 16 (unit cases through the Lean-paired helper)", unitPairingFindings],
] as const) {
  test(`the tree passes ${name}`, () => assert.deepEqual(guard(tree), []));
}

test("the bound guards fail a copy that disagrees with Lean's Bounds defaults and a bound's figure written in the kernel", () => {
  const real = (file: string): string => readFileSync(path.join(tree.root, file), "utf8");
  const owners = ["Kernel/IL/Types/Options.lean", "packages/kernel/src/il/types/options.ts", ...boundCopies.map((copy) => copy.file)];
  const copies: Record<string, string> = Object.fromEntries(owners.map((file) => [file, real(file)]));
  assert.deepEqual(boundAgreementFindings(fixture(copies)), []);
  const decoder = "platform/contracts/src/work-task-form-decoders.ts";
  seeded(boundAgreementFindings, { ...copies, [decoder]: (copies[decoder] ?? "").replace(/maximumTaggedValueBytes = [\d_]+/u, "maximumTaggedValueBytes = 20_000") },
    /work-task-form-decoders\.ts: canonicalBytes is 20000, Lean's Bounds default is 16384/u);
  const lean = "Kernel/IL/Types/Options.lean";
  seeded(boundAgreementFindings, { ...copies, [lean]: (copies[lean] ?? "").replace("textBytes : Nat := 1024", "textBytes : Nat := 2048") },
    /options\.ts: textBytes is 1024, Lean's Bounds default is 2048/u);
  assert.notDeepEqual(boundAgreementFindings(emptyFixture()), [], "an empty tree must fail");
  const owner = { [lean]: copies[lean] ?? "" };
  assert.deepEqual(strayBoundLiteralFindings(fixture(owner)), []);
  seeded(strayBoundLiteralFindings, { ...owner, "packages/kernel/src/feature/data.ts": "export const limit = 16_384;\n",
    "Kernel/Feature/Flow.lean": "module\ndef limit : Nat := 1024 -- 256 in a comment is no literal\n" },
    /G8 Kernel\/Feature\/Flow\.lean:2: literal 1024 restates the textBytes or instanceIdentityBytes bound[\s\S]*G8 packages\/kernel\/src\/feature\/data\.ts:1: literal 16_384 restates the canonicalBytes bound/u);
  assert.notDeepEqual(strayBoundLiteralFindings(emptyFixture()), [], "an empty tree must fail");
});

test("the tree stays within the guard 18 site budgets and the commit-scope rule", () => {
  assert.deepEqual([...fanOutFindings(tsMatchSiteCounts(tree)), ...commitScopeFindings(branchCommits())], []);
});

// Two retained-evidence commits of about 1,100 files each overflowed the 1 MiB buffer of the history read (2026-11-11,
// `spawnSync git ENOBUFS`): a commit that touches no kernel file must not grow what guard 18 reads.
test("guard 18 reads only kernel paths, so a large commit outside the kernel never overflows its history read", () => {
  const root = mkdtempSync(path.join(tmpdir(), "kernel-guard-history-"));
  roots.push(root);
  const git = (...args: string[]) => execFileSync("git", args, { cwd: root, encoding: "utf8", stdio: ["ignore", "pipe", "ignore"] });
  git("init", "-q");
  git("config", "user.email", "guard@example.invalid");
  git("config", "user.name", "guard");
  writeFileSync(path.join(root, "README.md"), "fixture\n");
  git("add", ".");
  git("commit", "-q", "-m", "chore: epoch");
  const epoch = git("rev-parse", "HEAD").trim();
  mkdirSync(path.join(root, "evidence"));
  for (let i = 0; i < 16_000; i += 1) writeFileSync(path.join(root, "evidence", `retained-evidence-of-a-long-scenario-name-${String(i).padStart(5, "0")}.json`), "");
  git("add", ".");
  git("commit", "-q", "-m", "chore(evidence): retained evidence");
  mkdirSync(path.join(root, "Kernel"));
  writeFileSync(path.join(root, "Kernel", "Flow.lean"), "-- fixture\n");
  git("add", ".");
  git("commit", "-q", "-m", "feat(kernel): one module");
  assert.deepEqual(branchCommits(root, epoch).map((commit) => [commit.subject, commit.files]), [
    ["feat(kernel): one module", ["Kernel/Flow.lean"]],
  ]);
});

/** The modules that may name a host request or its answers: their types, a step's stop and an input. */
const hostRequestCarriers = new Set([
  "Kernel/State/Request.lean", "Kernel/State/Failure.lean", "Kernel/State/Input.lean", "packages/kernel/src/state/request.ts",
  "packages/kernel/src/state/failure.ts", "packages/kernel/src/state/input.ts",
]);

test("no runtime state holds a host request or an answer, so a listener key never reaches a publication or the platform", () => {
  // A listener request's key is valid only with its input (SCRIPT-SEMANTICS-SPEC, host-evaluated values item 4). What
  // the kernel publishes and the State codec writes is read off `State`, so a state module that named a request or an
  // answer could carry one there; the package index offers none of the key's builders, so no host, engine API or
  // platform module can build or read one (guard 4).
  const named = /^(HostRequest|Answers?|ListenerRequest|ListenerAnswer)$/u;
  const leanState = ["Kernel/State.lean", ...readdirSync(path.join(repositoryRoot, "Kernel/State")).filter((file) => file.endsWith(".lean"))
    .map((file) => `Kernel/State/${file}`)];
  const tsState = readdirSync(path.join(repositoryRoot, "packages/kernel/src/state")).filter((file) => file.endsWith(".ts"))
    .map((file) => `packages/kernel/src/state/${file}`);
  const names = (file: string): string[] => {
    const text = readFileSync(path.join(repositoryRoot, file), "utf8");
    return (file.endsWith(".lean") ? tokenizeLean(text) : tokenizeTypeScript(text)).tokens.map((token) => token.text);
  };
  const found = [...leanState, ...tsState].filter((file) => !hostRequestCarriers.has(file) && names(file).some((name) => named.test(name)));
  const stateText = readFileSync(path.join(repositoryRoot, "packages/kernel/src/state.ts"), "utf8");
  const stateInterface = stateText.slice(stateText.indexOf("export interface State {"), stateText.indexOf("\n}\n", stateText.indexOf("export interface State {")));
  if (tokenizeTypeScript(stateInterface).tokens.some((token) => named.test(token.text))) found.push("packages/kernel/src/state.ts: State");
  const index = readFileSync(path.join(repositoryRoot, "packages/kernel/src/index.ts"), "utf8");
  if (/\b(ListenerRequest|ListenerHolder|ListenerAnswer|listenerKey|UnitOf)\b/u.test(index)) found.push("packages/kernel/src/index.ts");
  assert.deepEqual(found, []);
});

test("the tree passes guard 21: every row has a fixture that carries its traced members", () => {
  assert.deepEqual(rowFixtureFindings(tree.root), []);
});

test("the reports print without blocking", (t) => {
  const lines = reportLines(tree, branchCommits());
  assert.ok(lines.some((line) => line.startsWith("shape edits on this branch")));
  for (const line of lines) t.diagnostic(line);
});
