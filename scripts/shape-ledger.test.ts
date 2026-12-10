import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { existsSync, readFileSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";

import { externalRoot } from "./external-root.ts";
import { repositoryRoot } from "./kernel-guard-scan.ts";
import { extractApi, extractJobs, extractParse, extractState, extractXsd, type Item } from "./shape-ledger-extract.ts";
import {
  fixtureFindings, landedStages, keyFindings, ledgerDirectory, ledgerFiles, loadLedger, parseLedgerFile, pendingTags, planStages, readmeRules,
  registerIds, repositoryView, rowFindings, targetFindings, type Denominator, type Row, type RowContext,
} from "./shape-ledger.ts";

const read = (file: string): string => readFileSync(path.join(repositoryRoot, file), "utf8");
const context: RowContext = {
  stages: planStages(read("docs/PLAN.md")),
  landedStages: landedStages(read("docs/PLAN.md")),
  registerIds: registerIds(read("docs/CIB-BPMN-RELATION-REGISTER.md")),
  pendingTags: pendingTags(read(`${ledgerDirectory}/pending-register-entries.tsv`)),
  rules: readmeRules(read(`${ledgerDirectory}/README.md`)),
};
const ledger = loadLedger();
const rowOf = (key: string): Row => {
  const row = ledger.rows.find((r) => r.key === key);
  if (row === undefined) throw new Error(`no ledger row ${key}`);
  return row;
};

test("every ledger row keeps the row contract", () => {
  assert.deepEqual(ledger.findings, []);
  assert.deepEqual(rowFindings(ledger.rows, context), []);
});

test("every mapped and derived target resolves to a declaration or file that exists", () => {
  assert.deepEqual(targetFindings(ledger.rows, repositoryView()), []);
});

test("every fixture a row names exists", () => {
  assert.deepEqual(fixtureFindings(ledger.rows, (file) => existsSync(path.join(repositoryRoot, file))), []);
});

test("a malformed file, an unknown verdict, stage, class, register entry or rule, or an open scope question turns the row check red", () => {
  const header = "denominator\tkey\tverdict\tstage\ttarget\tfixture\treason\tevidence";
  const parsed = parseLedgerFile("x.tsv", "d4", `${header}\nd4\tB\tgap\tS\t-\t-\tr\te\nd4\tA\tgap\tS\t-\t-\tr\te\nd3\tC\tgap\tS\t-\t-\tr\n`);
  assert.deepEqual(parsed.findings, [
    "x.tsv:3: key A is not after B",
    "x.tsv:4: 7 cells, the contract has 8",
    "x.tsv:4: denominator d3 in the d4 file",
  ]);
  const gap = rowOf("RuntimeService.createIncidentQuery()");
  const excluded = rowOf("DecisionEvaluationBuilder.decisionDefinitionTenantId(String)");
  const seeded: Row[] = [
    { ...gap, verdict: "open" },
    { ...gap, stage: "S9" },
    { ...gap, stage: "H2" },
    { ...excluded, stage: "P2" },
    { ...excluded, reason: "tenant selector (BPM-PLATFORM-PROPOSAL.md:205)" },
    { ...excluded, reason: "register-classified: CIB-LIM-0999 classifies it" },
    { ...excluded, reason: "register-classified: register-entry-pending Q9" },
    { ...excluded, reason: "product-exclusion [D99]: multi-tenancy" },
    { ...gap, reason: "SCOPE: recommend P2. Prior classification: SCOPE: an older question" },
    { ...rowOf("AcquirableJobEntity.lockOwner"), verdict: "mapped", target: "Kernel/State/Wait.lean JobDetail", fixture: "-" },
  ];
  const at = (row: Row): string => `${row.file}:${row.line} ${row.key}`;
  assert.deepEqual(rowFindings(seeded, context), [
    `${at(gap)}: verdict open is not one of mapped, derived, excluded, gap`,
    `${at(gap)}: stage ${gap.stage} on a row that is no gap`,
    `${at(gap)}: stage S9 is not a stage of PLAN's stage table`,
    `${at(gap)}: stage H2 has landed, so no gap may name it`,
    `${at(excluded)}: stage P2 on a row that is no gap`,
    `${at(excluded)}: excluded without a class of the closed list`,
    `${at(excluded)}: register-classified without a register entry it cites`,
    `${at(excluded)}: cites CIB-LIM-0999, which the register does not hold`,
    `${at(excluded)}: pending register entry Q9 is not listed in pending-register-entries.tsv`,
    `${at(excluded)}: cites rule D99, which the README's rule table does not list`,
    `${at(gap)}: an open scope question (SCOPE:), which the root decides before it lands`,
    `${at(rowOf("AcquirableJobEntity.lockOwner"))}: runtime state mapped without a fixture cell`,
    ...[...context.pendingTags].map((tag) => `pending register entry ${tag}: no row cites it`),
  ]);
});

test("a target whose declaration a refactor renamed or whose file it removed turns the target check red", () => {
  const row = rowOf("MessageCorrelationBuilder.correlate()");
  assert.match(row.target, /^Kernel\/Population\/Contract\.lean Command\.publish /u);
  const real = repositoryView();
  const renamed = { ...real, read: (file: string) =>
    file === "Kernel/Population/Contract.lean" ? (real.read(file) ?? "").replace("inductive Command where", "inductive PopulationCommand where") : real.read(file) };
  const at = `${row.file}:${row.line} ${row.key}`;
  assert.deepEqual(targetFindings([row], renamed), [`${at}: Command.publish is no declaration of Kernel/Population/Contract.lean`]);
  const removed = { ...real, read: (file: string) => (file === "Kernel/Population/Contract.lean" ? null : real.read(file)) };
  assert.deepEqual(targetFindings([row], removed), [`${at}: Kernel/Population/Contract.lean does not exist`]);
  assert.deepEqual(targetFindings([{ ...row, target: "refused: reader.noSuchRefusal" }], real), [`${at}: refusal code reader.noSuchRefusal occurs in no source`]);
});

test("a fixture that does not exist turns the fixture check red", () => {
  const row = rowOf("ExecutionEntity.activityId");
  assert.deepEqual(fixtureFindings([{ ...row, fixture: "scenarios/no-such-fixture (several per occurrence)" }], () => false),
    [`${row.file}:${row.line} ${row.key}: fixture scenarios/no-such-fixture does not exist`]);
});

test("an extracted item without a row, a row without an item and a twice-extracted key turn the key check red", () => {
  const rows = ledger.rows.filter((r) => r.denominator === "d4s");
  const items: Item[] = rows.slice(1).map((r) => ({ key: r.key, source: "s" }));
  items.push({ key: "JobDefinition.getNew()", source: "new" }, { key: rows[1]?.key ?? "", source: "again" });
  assert.deepEqual(keyFindings("d4s", items, rows), [
    `d4s: the extraction keys ${rows[1]?.key} twice (s, again)`,
    "d4s: JobDefinition.getNew() (new) has no ledger row",
    `d4s: ledger row ${rows[0]?.key} names no extracted item`,
  ]);
});

// The pinned CIB checkout and OMG schema are external inputs, required as the metamodel check requires its corpus: a
// skip where they are absent would leave the ledger's completeness unchecked without a failure.
test("the pinned CIB source and BPMN schema extract exactly the ledger's keys", () => {
  const cib = path.join(externalRoot, "cibseven/cibseven");
  assert.ok(existsSync(cib), `${cib}: BPMN_EXTERNAL_ROOT holds no pinned CIB checkout; ./scripts/setup-external-sources.sh research cibseven/cibseven provisions it`);
  const pin = read("scripts/external-sources.lock").split("\n").map((l) => l.split("\t")).find((c) => c[1] === "cibseven/cibseven")?.[4];
  assert.equal(execFileSync("git", ["-C", cib, "rev-parse", "HEAD"], { encoding: "utf8" }).trim(), pin);
  const xsd = path.join(externalRoot, "omg-bpmn-2.0.2/machine-readable/Semantic.xsd");
  const table = JSON.parse(read("packages/bpmn-source/src/bpmn-2.0.2-schema-table.json")) as { source: { artifact: string; sha256: string }[] };
  assert.equal(createHash("sha256").update(readFileSync(xsd)).digest("hex"), table.source.find((s) => s.artifact === "Semantic.xsd")?.sha256);
  const extract: Readonly<Record<Denominator, () => Item[]>> = {
    d1: () => extractParse(cib), d2: () => extractState(cib), d3: () => extractJobs(cib), d4: () => extractApi(cib, "d4"),
    d4q: () => extractApi(cib, "d4q"), d4s: () => extractApi(cib, "d4s"), d5: () => extractXsd(xsd),
  };
  for (const denominator of Object.keys(ledgerFiles) as Denominator[]) {
    assert.deepEqual(keyFindings(denominator, extract[denominator](), ledger.rows), [], denominator);
  }
});
