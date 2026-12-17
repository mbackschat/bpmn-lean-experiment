/**
 * Guard 20's dynamic-only marks and guard 12's run-order table
 * (docs/kernel/ARCHITECTURE-SPEC.md#guardrails-against-degradation): each seeded case of guard 20 fails
 * for its own reason, on a fixture tree that holds just enough for the guard to read: one admission code and one runtime
 * site that it pairs, so the guard's empty-input findings stay out of the way.
 */
import assert from "node:assert/strict";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { after, test } from "node:test";

import { loadTree, type KernelTree } from "./kernel-guard-scan.ts";
import { dynamicOnlyReport, orderClassFindings, orderTableFiles, refusalParityFindings } from "./kernel-guards-refusal.ts";

const repositoryRoot = path.resolve(import.meta.dirname, "..");
const roots: string[] = [];
after(() => { for (const root of roots) rmSync(root, { recursive: true, force: true }); });

const base: Readonly<Record<string, string>> = {
  "Kernel/Hooks.lean": "module\ndef refused : Except Failure Nat := .error (.unsupported \"work-user-assignee\")\n",
  "Kernel/Admission/Work.lean": "module\ndef work (value : Nat) : Option String := if value == 0 then some \"work.user.assignee\" else none\n",
};

function fixture(files: Readonly<Record<string, string>>): KernelTree {
  const root = mkdtempSync(path.join(tmpdir(), "kernel-guard-dynamic-"));
  roots.push(root);
  for (const [file, text] of Object.entries({ ...base, ...files })) {
    mkdirSync(path.dirname(path.join(root, file)), { recursive: true });
    writeFileSync(path.join(root, file), text);
  }
  return loadTree(root);
}

/** The seeded tree fails with exactly `count` findings, which the pattern matches, so it fails for its own reason. */
function seeded(files: Readonly<Record<string, string>>, pattern: RegExp, count = 1): void {
  const findings = refusalParityFindings(fixture(files));
  assert.equal(findings.length, count, findings.join("\n"));
  assert.match(findings.join("\n"), pattern);
}

test("the base fixture passes guard 20", () => assert.deepEqual(refusalParityFindings(fixture({})), []));

/** The owners a dynamic-only mark may name in guard 20's fixtures: one register entry and PLAN's stage table. */
const ownerDocs: Readonly<Record<string, string>> = {
  "docs/CIB-BPMN-RELATION-REGISTER.md": "# Register\n\n### CIB-LIM-0001 — a limitation\n\n### CIB-INT-0002 — an interpretation\n",
  "docs/PLAN.md": "# Plan\n\n| Stage | Content (design items) | Depends on |\n|---|---|---|\n| A3 value domain | Double | K3 |\n| J job model | jobs | K2 |\n| H2 population ingress | registry | K2 |\n\nAfter the table.\n| Z9 not a stage | - | - |\n\n## Landed stages\n\n| Stage | Landed |\n|---|---|\n| H2 population ingress | 2026-12-10 |\n",
};

function markedFlow(...marks: string[]): Readonly<Record<string, string>> {
  return { ...ownerDocs, "Kernel/Feature/Flow.lean": `module\n${marks.map((mark, i) => `-- ${mark}\ndef f${i} : Except Failure Nat := .error (.unsupported "code-${i}")\n`).join("")}` };
}

test("guard 20 accepts a classed mark whose owner is a register entry or a PLAN stage, and capacity without an owner", () => {
  assert.deepEqual(refusalParityFindings(fixture(markedFlow(
    "dynamic-only(capacity): a bound the host declares",
    "dynamic-only(extension CIB-LIM-0001): CIB's answer follows from its source",
    "dynamic-only(interpretation CIB-INT-0002): no reading is selected",
    "dynamic-only(mechanism PLAN:J): the job model owes it",
    "dynamic-only(capacity PLAN:A3): a bound A3 lifts",
  ))), []);
});

test("guard 20 fails a dynamic-only mark with no class", () => {
  seeded(markedFlow("dynamic-only: the old form"), /"code-0" has a dynamic-only mark with no class/u);
});

test("guard 20 fails a dynamic-only mark with an unknown class", () => {
  seeded(markedFlow("dynamic-only(capability CIB-LIM-0001): no such class"), /"code-0" has a dynamic-only mark with the unknown class capability/u);
});

test("guard 20 fails a non-capacity mark with no owner", () => {
  seeded(markedFlow("dynamic-only(mechanism): owed by nobody"), /"code-0" is mechanism and its mark names no owner/u);
});

test("guard 20 fails an owner that is neither a register entry nor a PLAN stage", () => {
  const findings = refusalParityFindings(fixture(markedFlow(
    "dynamic-only(extension CIB-LIM-0009): no such entry",
    "dynamic-only(mechanism PLAN:Z9): a row after the stage table",
    "dynamic-only(mechanism J): a stage without its PLAN prefix",
  ))).join("\n");
  assert.match(findings, /"code-0" names the owner CIB-LIM-0009, which is neither a register entry nor a PLAN stage/u);
  assert.match(findings, /"code-1" names the owner PLAN:Z9/u);
  assert.match(findings, /"code-2" names the owner J/u);
});

test("guard 20 fails a mark whose owner stage has landed, since a landed stage owes nothing", () => {
  seeded(markedFlow("dynamic-only(mechanism PLAN:H2): owed by a closed stage"), /"code-0" names the owner PLAN:H2, a stage that has landed/u);
});

test("guard 20 fails one code given two classes across its sites in the two kernels", () => {
  seeded({
    ...ownerDocs,
    "Kernel/Feature/Flow.lean": "module\n-- dynamic-only(capacity): a bound\ndef f : Except Failure Nat := .error (.unsupported \"split-code\")\n",
    "packages/kernel/src/feature/flow.ts": "// dynamic-only(extension CIB-LIM-0001): CIB's answer\nexport const f = () => failed(FailureTag.Unsupported, \"split-code\");\n",
  }, /"split-code" has one class per code, but its sites say capacity \(Kernel\/Feature\/Flow\.lean:3\), extension \(packages\/kernel\/src\/feature\/flow\.ts:2\)/u);
});

test("guard 20 reads TypeScript object-literal constructions, so an unmarked one fails", () => {
  const findings = refusalParityFindings(fixture({
    "packages/kernel/src/feature/flow.ts": `export const a = () => ({ tag: FailureTag.Unsupported, code: "object-code" });
export const b = (): Evaluation => ({ tag: EvaluationTag.Unsupported, code: "evaluation-code" });
export const c = () => ({ ok: false, stop: { unsupported: true, code: "stop-code" } });
export const d = () => failed<boolean>(FailureTag.Unsupported, "generic-code");
`,
  })).join("\n");
  for (const code of ["object-code", "evaluation-code", "stop-code", "generic-code"]) {
    assert.match(findings, new RegExp(`"${code}" has no admission refusal and no dynamic-only mark`, "u"));
  }
});

test("guard 20 fails a TypeScript Unsupported member it reads as neither a construction, a case, a comparison nor a type", () => {
  seeded({ "packages/kernel/src/feature/flow.ts": "export const a = () => record(FailureTag.Unsupported);\n" },
    /flow\.ts:1: unrecognized use of FailureTag\.Unsupported/u);
  assert.deepEqual(refusalParityFindings(fixture({ "packages/kernel/src/feature/flow.ts": `export type F = { readonly tag: FailureTag.Unsupported; readonly code: string };
export function g(f: F) {
  switch (f.tag) {
    case FailureTag.Unsupported:
      return f.tag === FailureTag.Unsupported;
  }
}
` })), []);
});

test("guard 20 needs no mark where a matched code is raised again", () => {
  assert.deepEqual(refusalParityFindings(fixture({
    "Kernel/Feature/Flow.lean": "module\ndef f (e : Evaluation) : Except Failure Nat := match e with\n  | .unsupported code => .error (.unsupported code)\n  | _ => .ok 0\n",
    "packages/kernel/src/feature/flow.ts": "export function f(evaluation) {\n  switch (evaluation.tag) {\n    case EvaluationTag.Unsupported:\n      return failed(FailureTag.Unsupported, evaluation.code);\n  }\n}\n",
  })), []);
});

const raisingHelper = `module
-- dynamic-only(via limit): each caller names its code
def limit {α : Type} (code : String) : Except Failure α := .error (.unsupported code)
-- dynamic-only(capacity): a bound
def a : Except Failure Nat := limit "helper-code"
`;

test("guard 20 sees a helper-raised code at the helper's calls, marked there", () => {
  assert.deepEqual(refusalParityFindings(fixture({ "Kernel/Feature/Data.lean": raisingHelper })), []);
  seeded({ "Kernel/Feature/Data.lean": raisingHelper.replace("-- dynamic-only(capacity): a bound\n", "") },
    /Data\.lean:4: runtime unsupported "helper-code" has no admission refusal and no dynamic-only mark/u);
  seeded({
    "Kernel/Feature/Data.lean": raisingHelper,
    "Kernel/Feature/Flow.lean": "module\npublic import Kernel.Feature.Data\ndef b (code : String) : Except Failure Nat := limit code\n",
  }, /Flow\.lean:3: a call of the raising helper limit passes no literal code/u);
  seeded({
    "packages/kernel/src/feature/data.ts": "export const unsupported = (code: string) => ({ ok: false, stop: { unsupported: true, code } });\n",
  }, /data\.ts:1: runtime unsupported with a non-literal code needs a dynamic-only\(via <name>\): <reason> mark naming the raising helper unsupported/u);
  seeded({
    "packages/kernel/src/feature/data.ts": "// dynamic-only(via unsupported): each caller names its code\nexport const unsupported = (code: string) => ({ ok: false, stop: { unsupported: true, code } });\n",
    "packages/kernel/src/feature/flow.ts": "import { unsupported } from \"./data.js\";\nexport const a = () => unsupported(\"ts-helper-code\");\nexport const b = [unsupported];\n",
  }, /flow\.ts:3: a call of the raising helper unsupported is a reference, not a call[\s\S]*flow\.ts:2: runtime unsupported "ts-helper-code" has no admission refusal/u, 2);
});

test("guard 20 reads a code function's literals as sites, and needs the via mark to name it", () => {
  const contest = `module
def contestCode (wide : Bool) : String :=
  -- dynamic-only(capacity): a contest the ranking leaves undecided
  if wide then "contest-wide"
  else "contest-narrow"
-- dynamic-only(via contestCode): the run's data
def f (wide : Bool) : Except Failure Nat := .error (.unsupported (contestCode wide))
`;
  seeded({ "Kernel/Feature/Flow.lean": contest }, /Flow\.lean:5: runtime unsupported "contest-narrow" has no admission refusal/u);
  assert.doesNotMatch(refusalParityFindings(fixture({ "Kernel/Feature/Flow.lean": contest })).join("\n"), /contest-wide/u);
  seeded({ "Kernel/Feature/Flow.lean": contest.replace("via contestCode", "via otherCode") },
    /Flow\.lean:7: the code function otherCode does not resolve to one declaration that the site applies/u);
  seeded({ "Kernel/Feature/Flow.lean": contest.replace("-- dynamic-only(via contestCode): the run's data\n", "") },
    /Flow\.lean:6: runtime unsupported with a non-literal code needs a dynamic-only\(via <name>\)/u);
});

test("guard 20's report lists each dynamic-only code with its class, owners and site count", () => {
  const report = dynamicOnlyReport(fixture({
    ...markedFlow("dynamic-only(capacity): a bound", "dynamic-only(mechanism PLAN:J): owed"),
    "packages/kernel/src/feature/flow.ts": "// dynamic-only(mechanism PLAN:J): owed\nexport const f = () => failed(FailureTag.Unsupported, \"code-1\");\n",
  }));
  assert.deepEqual(report, [
    "dynamic-only codes: 2 (capacity 1, extension 0, interpretation 0, mechanism 1)",
    "dynamic-only code-0: capacity - (1 sites)",
    "dynamic-only code-1: mechanism PLAN:J (2 sites)",
  ]);
});

test("the run-order table guard (DC28) needs every non-default option value refused beside orderInvariant, once and in both kernels alike", () => {
  const real = (file: string): string => readFileSync(path.join(repositoryRoot, file), "utf8");
  const owners = ["Kernel/IL/Types/Options.lean", ...orderTableFiles, "packages/kernel/src/il/types/options.ts"];
  const copies: Record<string, string> = Object.fromEntries(owners.map((file) => [file, real(file)]));
  assert.deepEqual(orderClassFindings(fixture(copies)), []);
  const unclassified = (files: Readonly<Record<string, string>>, pattern: RegExp): void =>
    assert.match(orderClassFindings(fixture(files)).join("\n"), pattern);
  const [options = "", lean = "", typeScript = ""] = owners;
  const edit = (file: string, from: string, to: string): Record<string, string> => {
    assert.ok((copies[file] ?? "").includes(from), `${file} holds ${from}`);
    return { ...copies, [file]: (copies[file] ?? "").replace(from, to) };
  };
  unclassified(edit(options, "  | eachWrite\n", "  | eachWrite\n  | eachRead\n"),
    /Kernel\/IL\/Types\/Options\.lean:\d+: ProfileOptions\.conditionalRetrigger value eachRead has no entry in orderClasses/u);
  unclassified(edit(lean, "  ⟨(·.signalPayload == .variables), unclaimed⟩,\n", ""),
    /signalPayload value variables has no entry[\s\S]*entry 45 is signalPayload\.variables profile\.branchSchedule\.orderInvariant, Lean's is signalDelivery/u);
  unclassified(edit(lean, "⟨(·.submission == .installsVariables), unclaimed⟩", "⟨(·.submission == .installsVariables), none⟩"),
    /orderClasses admits submission\.installsVariables under orderInvariant, which no order check or argument covers/u);
  unclassified(edit(lean, "(·.scopeStart == .required)", "(·.scopeStart == .implicit)"),
    /classifies scopeStart\.implicit, the standards reading/u);
  unclassified(edit(lean, "\"profile.signalNames.addresses.orderInvariant\"", "\"profile.signalNames.addresses\""),
    /refuses signalNames\.addresses as profile\.signalNames\.addresses, not profile\.signalNames\.addresses\.orderInvariant/u);
  unclassified(edit(typeScript, "needs: { schedule: BranchSchedule.DeclarationDepthFirst, code: \"profile.messageNames.addresses.orderInvariant\" }", "needs: null"),
    /entry 42 is messageNames\.addresses under every schedule, Lean's is messageNames\.addresses profile\.messageNames\.addresses\.orderInvariant/u);
  // A guarded type's entry is an exhaustive match, its value the alternative answering `true`.
  unclassified(edit(lean, "| .orderInvariant => false | .declarationDepthFirst => true", "| .orderInvariant => true | .declarationDepthFirst => false"),
    /classifies branchSchedule\.orderInvariant, the standards reading/u);
  unclassified(edit(typeScript, "OrderInvariant:\n        return false;\n      case BranchSchedule.DeclarationDepthFirst:\n        return true;",
    "OrderInvariant:\n        return true;\n      case BranchSchedule.DeclarationDepthFirst:\n        return false;"),
    /is branchSchedule\.orderInvariant under every schedule, Lean's is branchSchedule\.declarationDepthFirst under every schedule/u);
  assert.notDeepEqual(orderClassFindings(fixture({})), [], "a tree without the table must fail");
});
