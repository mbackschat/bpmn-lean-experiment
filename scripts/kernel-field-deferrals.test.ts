/**
 * The state field table's deferred promises (DC29, `Kernel/Laws/State/Fields.lean`): a List-typed content row whose
 * order a later container change removes (`keyedLater`, `ListOrder.container`) names that change's PLAN stage as
 * `PLAN:<stage>`, and the stage is open: a row of PLAN's stage table that is not among its landed stages. A mark naming a
 * stage that closed without keeping it, or no stage at all, is a promise no plan still owes (2026-12-09: seven marks
 * named "K0.12 group 3b" after K0 had landed without it).
 */
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import { planStages } from "./shape-ledger.ts";

const root = path.join(path.dirname(fileURLToPath(import.meta.url)), "..");
const fieldsPath = "Kernel/Laws/State/Fields.lean";

/** The stage identifiers of PLAN's landed stages table (the first word of each row's first cell). */
export function landedStages(plan: string): Set<string> {
  const section = plan.split(/^## /mu).find((s) => s.startsWith("Landed stages")) ?? "";
  const stages = new Set<string>();
  for (const line of section.split("\n")) {
    const first = /^\| ([^|\s]+)[^|]*\|/u.exec(line)?.[1];
    if (first !== undefined && first !== "Stage" && !first.startsWith("-")) stages.add(first);
  }
  return stages;
}

/** The deferred marks of a field table: each `keyedLater` row's or `.container` order's change text, with its line. */
export function deferredMarks(fields: string): Array<{ line: number; change: string }> {
  const marks: Array<{ line: number; change: string }> = [];
  fields.split("\n").forEach((text, index) => {
    for (const match of text.matchAll(/(?:^|[\s(⟨])(?:keyedLater\s+``\S+|\.container)\s+"([^"]*)"/gu)) {
      marks.push({ line: index + 1, change: match[1] ?? "" });
    }
  });
  return marks;
}

/** One finding per deferred mark that names no open PLAN stage. */
export function deferralFindings(fields: string, plan: string): string[] {
  const stages = planStages(plan);
  const landed = landedStages(plan);
  return deferredMarks(fields).flatMap(({ line, change }) => {
    const stage = /\bPLAN:(\S+?)[,;:)]?(?:\s|$)/u.exec(change)?.[1];
    if (stage === undefined) return [`${fieldsPath}:${line}: deferred mark names no PLAN stage as PLAN:<stage>: "${change}"`];
    if (!stages.has(stage)) return [`${fieldsPath}:${line}: PLAN:${stage} is not a stage of PLAN's stage table`];
    if (landed.has(stage)) return [`${fieldsPath}:${line}: PLAN:${stage} has landed, so it no longer owes this mark`];
    return [];
  });
}

const plan = [
  "# Plan", "", "## Mechanism tracks, then rows", "",
  "| Stage | Content (design items) | Depends on |", "|---|---|---|",
  "| K0 core shape | keys | - |", "| K5b settle-agreement (P6) | footprints | K5a |", "",
  "## Landed stages", "", "| Stage | Landed |", "|---|---|", "| K0 core shape | 2026-12-06 |", "",
].join("\n");

const row = (change: string): string => `  keyedLater \`\`Kernel.Compensations.retained "${change}",\n`;

test("a deferred mark naming an open stage passes", () => {
  assert.deepEqual(deferralFindings(row("PLAN:K5b: records keyed by completion"), plan), []);
  assert.deepEqual(deferralFindings(`  ⟨\`\`Kernel.X.y, .content (some (.container "PLAN:K5b keys it"))⟩\n`, plan), []);
});

test("a deferred mark naming a landed stage, a sub-step of one, an unknown stage or no stage fails", () => {
  assert.match(deferralFindings(row("PLAN:K0 group 3b"), plan).join("\n"), /PLAN:K0 has landed/u);
  assert.match(deferralFindings(row("K0.12 group 3b: compensation records keyed"), plan).join("\n"), /names no PLAN stage/u);
  assert.match(deferralFindings(row("PLAN:K0.12 group 3b"), plan).join("\n"), /PLAN:K0\.12 is not a stage/u);
  assert.match(deferralFindings(row("PLAN:Z9 later"), plan).join("\n"), /PLAN:Z9 is not a stage/u);
});

test("every deferred mark of the field table names an open PLAN stage", () => {
  const findings = deferralFindings(
    readFileSync(path.join(root, fieldsPath), "utf8"), readFileSync(path.join(root, "docs/PLAN.md"), "utf8"));
  assert.deepEqual(findings, [], findings.join("\n"));
});
