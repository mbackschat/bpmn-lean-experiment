/**
 * Guard 24's keyword scan (`justifiedRuleFindings` in scripts/kernel-guards-placement.ts) against the forms of a past
 * authority a comment can give as a rule's reason, and the register identifiers that justify one.
 */
import assert from "node:assert/strict";
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { test } from "node:test";

import { loadTree } from "./kernel-guard-scan.ts";
import { justifiedRuleFindings } from "./kernel-guards-placement.ts";

/** The findings for one TypeScript kernel module holding `comment` above a function. */
function findings(comment: string): string[] {
  const root = mkdtempSync(path.join(tmpdir(), "justified-rule-"));
  try {
    mkdirSync(path.join(root, "packages", "kernel", "src", "feature"), { recursive: true });
    writeFileSync(path.join(root, "packages", "kernel", "src", "feature", "flow.ts"), `${comment}\nexport function gateway(state) { return state; }\n`);
    return justifiedRuleFindings(loadTree(root));
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
}

test("guard 24 fails a rule justified by an earlier kernel, a past answer or a former behaviour", () => {
  for (const [comment, named] of [
    ["// Arrivals are ordered as the earlier kernel did.", "as the earlier kernel did"],
    ["// Ordered so it matches CIB's answer in run 123.", "matches CIB's answer"],
    ["/* The original implementation refused it here. */", "original implementation"],
    ["// Keeps the previous behaviour.", "previous behaviour"],
    ["// The core used to skip this branch.", "used to"],
  ] as const) {
    assert.deepEqual(findings(comment), [`G24 packages/kernel/src/feature/flow.ts:1: rule justified by "${named}" without a BPMN clause or register identifier`]);
  }
});

test("guard 24 accepts a past result beside a register identifier, and a deployment's earlier versions or a job's old run", () => {
  for (const comment of [
    "// R-04, and the retained baseline agrees.",
    "// R-04, and the earlier kernel agreed.",
    "// PD3: the previous behaviour stays until the catalog says otherwise.",
    "// DC12 orders them; the old result matched.",
    "// KD2: as the former engine did.",
    "// Redeploying a key supersedes its earlier versions.",
    "// The advance finds the old run and loses the new one.",
  ]) assert.deepEqual(findings(comment), [], comment);
});
