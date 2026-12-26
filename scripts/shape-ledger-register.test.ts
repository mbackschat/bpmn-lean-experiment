import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";

import { loadTree, repositoryRoot } from "./kernel-guard-scan.ts";
import { exclusionClasses, loadLedger, type Row } from "./shape-ledger.ts";
import {
  inventoryBlock,
  parseRegister,
  planFile,
  planProjection,
  refusalCodes,
  registerFile,
  renderInventory,
  resolveCodes,
  resolveRows,
  uncitedFamilies,
} from "./shape-ledger-register.ts";

const registerText = readFileSync(path.join(repositoryRoot, registerFile), "utf8");
const planText = readFileSync(path.join(repositoryRoot, planFile), "utf8");
const register = parseRegister(registerText);
const ledger = loadLedger();
const refusals = refusalCodes(loadTree());
const rowOf = (key: string): Row => {
  const row = ledger.rows.find((r) => r.key === key);
  if (row === undefined) throw new Error(`no ledger row ${key}`);
  return row;
};
/** A row as a gap of stage C, which the ledger holds none of once stage C closes: the seed of a gap's resolution. */
const asGapC = (row: Row): Row => ({ ...row, verdict: "gap", stage: "C" });
const at = (row: Row): string => `${row.file}:${row.line} ${row.key}`;
const strip = (row: Row): Row => ({ ...row, reason: row.reason.replaceAll(/ ?\[R-[0-9A-Z]{2}\]/gu, "") });
/** The row with `keys` cited in its current reason, ahead of any prior classification. */
const citing = (row: Row, keys: string): Row => {
  const [current = "", ...prior] = strip(row).reason.split("Prior classification");
  return { ...row, reason: [`${current.trimEnd()} ${keys} `, ...prior].join("Prior classification") };
};

test("every gap, excluded and refused mapped ledger row resolves to one register disposition", () => {
  assert.deepEqual(register.findings, []);
  assert.deepEqual(resolveRows(ledger.rows, register, refusals).findings, []);
});

test("every admission refusal code resolves to one register disposition", () => {
  assert.ok(refusals.admission.size > 0, "the admission code scan found no code");
  assert.deepEqual(resolveCodes(refusals.admission, register).findings, []);
});

test("the register's inventory is the generator's output", () => {
  assert.equal(inventoryBlock(registerText), renderInventory(ledger.rows, register, refusals),
    `${registerFile}: the inventory is not the generator's output; run node scripts/shape-ledger-register.ts --write`);
});

test("PLAN's C and G rows name exactly the register rows placed before and after K5b, as the generator renders them", () => {
  const { findings, text } = planProjection(planText, register);
  assert.deepEqual(findings, []);
  assert.equal(planText, text, `${planFile}: stage C's or G's register rows are not the generator's output; run node scripts/shape-ledger-register.ts --write`);
});

// A Verdicts row nothing reaches is reported, not failed: a standards-profile row (an Error leaving a Sub-Process
// compensating its contents, an order-dependent model) has no CIB item in any denominator to cite it.
test("Verdicts rows no ledger row or admission code reaches are reported", (t) => {
  t.diagnostic(`unreached Verdicts rows: ${uncitedFamilies(ledger.rows, register, refusals).join(", ") || "none"}`);
});

test("a row without a key, a repeated key, a class without a disposition or an unknown family turns the register parse red", () => {
  const seeded = [
    "## Out", "", "| Key | Feature | Reason |", "|---|---|---|", "| R-O1 | JUEL | out |", "| JUEL again | out |", "",
    "## Ledger dispositions", "", "| Ledger rows | Disposition |", "|---|---|",
    "| `gap` `C` | per row |", "| `gap` `C` | stage |", "| `gap` `*` | outside |", "| `excluded` `nonsense` | outside |",
    ...exclusionClasses.filter((c) => c !== "cmmn").map((c) => `| \`excluded\` \`${c}\` | R-99 |`), "",
    "## Verdicts", "", "| Key | Feature | Risk | Design | Placement |", "|---|---|---|---|---|", "| R-O1 | twice | - | - | - |", "",
  ].join("\n");
  assert.deepEqual(parseRegister(seeded).findings, [
    `${registerFile}:6: a row of the Out table without a key (R-…) in its first cell`,
    `${registerFile}:13: the disposition of gap C is declared twice`,
    `${registerFile}:14: a gap row's disposition is per row or stage, not outside`,
    `${registerFile}:15: nonsense is no exclusion class of the ledger's closed list`,
    `${registerFile}:34: key R-O1 is held twice (first at line 5)`,
    ...exclusionClasses.filter((c) => c !== "cmmn").map((c, i) =>
      `${registerFile}:${16 + i}: the disposition of excluded ${c} names R-99, which the register does not hold`),
    `${registerFile}: excluded cmmn rows have no disposition`,
    `${registerFile}: gap rows of an unlisted stage (gap *) have no disposition`,
    `${registerFile}: refused mapped rows (mapped refused) have no disposition`,
    `${registerFile}: register-classified rows citing a CIB-LIM (excluded register-classified CIB-LIM) have no disposition`,
  ]);
});

test("a code disposition without a key, with an unknown or mixed family, a permanent class without its evidence, a repeated or malformed selector turns the register parse red", () => {
  const seeded = [
    "## Out", "", "| Key | Feature | Reason |", "|---|---|---|", "| R-O1 | JUEL | out |", "",
    "## Permanent classes", "", "| Key | Class | Evidence |", "|---|---|---|", "| R-P1 | invalid | CIB: the refusing line |",
    "| R-P2 | mixed | kernel: the refusing rule |", "| R-P3 | odd | none |", "",
    "## Verdicts", "", "| Key | Feature | Risk | Design | Placement |", "|---|---|---|---|---|", "| R-47 | DMN | - | - | [C+G] - |", "",
    "## Admission code dispositions", "", "| Codes | Disposition |", "|---|---|",
    "| `decision.*` | R-47 |", "| `decision.*`, `work.send` | R-47 |", "| `Work Send!` | R-47 |", "| `work.rule` | none yet |",
    "| `work.call` | R-99 |", "| `work.script` | R-O1, R-47 |", "| `work.user` | R-P1: CIB refuses it |",
    "| `work.field` | R-P1: `BpmnParse.java:12` |", "| `work.service` | R-P2: `Kernel/Admission/Work.lean:3` |", "",
  ].join("\n");
  assert.deepEqual(parseRegister(seeded).findings.filter((f) => !f.endsWith("have no disposition")), [
    `${registerFile}:13: R-P3's evidence is "CIB: …" or "kernel: …", not none`,
    `${registerFile}:26: the disposition of decision.* is declared twice`,
    `${registerFile}:27: Work Send! is no code or code family (a.b, a.b.*)`,
    `${registerFile}:28: a code disposition starts with its family keys (R-…), not none yet`,
    `${registerFile}:29: the disposition of work.call names R-99, which the register does not hold`,
    `${registerFile}:30: R-O1 is an Out row, so it is the codes' only family`,
    `${registerFile}:31: R-P1 is a permanent class whose disposition names its CIB evidence (a .java line or a CIB-… entry)`,
  ]);
});

test("a code no disposition selects and a selector no code matches turn the code resolution red", () => {
  const seeded = parseRegister([
    "## Verdicts", "", "| Key | Feature | Risk | Design | Placement |", "|---|---|---|---|---|", "| R-47 | DMN | - | - | - |",
    "| R-48 | script | - | - | - |", "",
    "## Admission code dispositions", "", "| Codes | Disposition |", "|---|---|",
    "| `decision.*` | R-47 |", "| `decision.feel` | R-48 |", "| `work.rule` | R-47 |", "",
  ].join("\n"));
  const { resolutions, findings } = resolveCodes(new Set(["decision.feel", "decision.typeRef", "work.send"]), seeded);
  assert.deepEqual(findings, [
    "admission code work.send resolves to no register disposition (docs/kernel/CONFORMANCE-RISK-REGISTER.md#admission-code-dispositions)",
    `${registerFile}:14: work.rule selects no admission code`,
  ]);
  assert.deepEqual(resolutions.get("decision.feel")?.keys, ["R-48"], "an exact code wins over its family");
  assert.deepEqual(resolutions.get("decision.typeRef")?.keys, ["R-47"]);
});

test("a staged gap without a family, a gap citing an Out row, a cited family an outside class contradicts or an unknown family turns the resolution red", () => {
  const modification = asGapC(rowOf("RuntimeService.createModification(String)"));
  const history = rowOf("HistoryService.createHistoricActivityInstanceQuery()");
  const cached = rowOf("AbstractVariableScope.cachedElContext");
  const filter = rowOf("FilterEntity.id");
  const cascade = rowOf("DeleteProcessDefinitionsBuilder.cascade()");
  const seeded: Row[] = [
    strip(modification),
    citing(modification, "[R-O2]"),
    citing(history, "[R-N1]"),
    citing(cached, "[R-N1]"),
    strip(filter),
    citing(filter, "[R-O2] [R-N1]"),
    citing(cascade, "[R-ZZ]"),
  ];
  assert.deepEqual(resolveRows(seeded, register, refusals).findings, [
    `${at(modification)}: resolves to no register disposition: a gap of stage C cites its Verdicts rows by [R-…]`,
    `${at(modification)}: a gap is in the goal, so it cites no Out or Permanent row (R-O2)`,
    `${at(history)}: class history resolves to R-33, but the row cites R-N1`,
    `${at(cached)}: class implementation-detail is outside conformance, but the row cites R-N1`,
    `${at(filter)}: resolves to no register disposition: an excluded row of class optional-integration cites its Verdicts or Out row by [R-…]`,
    `${at(filter)}: cites the Out row R-O2 beside R-N1; an Out or Permanent row is the row's only family`,
    `${at(cascade)}: cites R-ZZ, which the register does not hold`,
  ]);
  assert.deepEqual(resolveRows([strip(cascade)], register, refusals).findings, [], "a gap of a stage the register does not own resolves to its stage");
});

test("a refused mapped row without a family or an admission code, a CIB-LIM row without a family and a gap citing a permanent class turn the resolution red", () => {
  const property = rowOf("camunda:src@attributeNS#BpmnParse.parsePropertyCustomExtensions");
  const formProperty = rowOf("(none):default@attribute#DefaultFormHandler.parseFormProperties");
  const modification = asGapC(rowOf("RuntimeService.createModification(String)"));
  const asyncThrow = rowOf("camunda:async@attributeNS#BpmnParse.parseSignalEventDefinition");
  const seeded: Row[] = [strip(property), strip(formProperty), citing(modification, "[R-P1]")];
  assert.deepEqual(resolveRows(seeded, register, refusals).findings, [
    `${at(property)}: resolves to no register disposition: a refused mapped row cites its Verdicts, Out or Permanent row by [R-…] or names an admission code in its target`,
    `${at(formProperty)}: resolves to no register disposition: a register-classified row citing a CIB-LIM cites the Verdicts, Out or Permanent row that carries it by [R-…]`,
    `${at(modification)}: a gap is in the goal, so it cites no Out or Permanent row (R-P1)`,
  ]);
  const bare = strip(asyncThrow);
  const { resolutions, findings } = resolveRows([bare], register, refusals);
  assert.deepEqual(findings, [], "a refused mapped row naming an admission code resolves through the code's disposition");
  assert.deepEqual(resolutions.get(bare), { kind: "Verdicts", keys: resolveCodes(refusals.admission, register).resolutions.get("throw.signal.asynchronous")?.keys });
});

test("a register-classified row resolves by the entry its reason classifies by, not by a CIB-LIM it mentions", () => {
  const inert = strip(rowOf("(none):x@attribute#BpmnParse.parseDIBounds"));
  assert.match(inert.reason, /register-classified: CIB-AGR-\d{4}.*CIB-LIM-\d{4}/u);
  const { resolutions, findings } = resolveRows([inert], register, refusals);
  assert.deepEqual(findings, [], "an agreement entry that mentions a CIB-LIM in passing is outside, not per row");
  assert.equal(resolutions.get(inert)?.kind, "outside");
  const limited = { ...inert, reason: inert.reason.replace("CIB-AGR-0028", "CIB-LIM-0078") };
  assert.deepEqual(resolveRows([limited], register, refusals).findings, [
    `${at(limited)}: resolves to no register disposition: a register-classified row citing a CIB-LIM cites the Verdicts, Out or Permanent row that carries it by [R-…]`,
  ]);
});

/** A register of Verdicts rows with the given placement cells, keyed R-01 onward from line 5. */
const placed = (...placements: string[]): string => [
  "## Verdicts", "", "| Key | Feature | Risk | Design | Placement |", "|---|---|---|---|---|",
  ...placements.map((placement, i) => `| R-${String(i + 1).padStart(2, "0")} | feature | - | - | ${placement} |`), "",
].join("\n");

test("a Verdicts row without a placement tag, with an unknown or repeated tag or a word beside a stage turns the register parse red", () => {
  const seeded = placed("[C] Before K5b", "Before K5b", "[later] After K5b", "[C+C] twice", "[permanent+C] mixed", "[no gap] fine", "[C+G+H1] fine");
  assert.deepEqual(parseRegister(seeded).findings.filter((f) => !f.endsWith("have no disposition")), [
    `${registerFile}:6: R-02's placement starts with its tag ([C], [G], [C+G], another stage, [permanent], [no gap] or [resolved]), not Before K5b`,
    `${registerFile}:7: R-03's placement tag holds later, which is no stage (a PLAN stage name) or placement word`,
    `${registerFile}:8: R-04's placement tag names C twice`,
    `${registerFile}:9: R-05's placement tag joins permanent to a stage; a placement word stands alone`,
  ]);
  assert.deepEqual(parseRegister(seeded).families.get("R-07")?.placement, ["C", "G", "H1"]);
});

test("a key PLAN's C or G row lacks or names against the register, or a stage PLAN does not hold, turns the projection red", () => {
  const seeded = parseRegister(placed("[C] before", "[C+G] both", "[G] after", "[A3] elsewhere", "[Q7] nowhere", "[permanent] out"));
  const plan = [
    "## Mechanism tracks, then rows", "",
    "| Stage | Content (design items) | Depends on | Exit | Progress units | Raw (source) |", "|---|---|---|---|---|---|",
    "| A3 value domain | arms | K2 | green | arms (3) | 2.5 h |",
    "| C conformance shapes before K5b | shapes | S | landed | the register rows placed before K5b (2): R-01, R-03 | priced |",
    "| G conformance behaviour after K5b | behaviour | K5b | landed | register rows: R-02, R-03, R-06, R-99 | priced |", "",
  ].join("\n");
  const { findings, text } = planProjection(plan, seeded);
  assert.deepEqual(findings, [
    `${registerFile}:9: R-05 is placed in stage Q7, which PLAN's stage table does not hold`,
    `${planFile}:6: stage C lacks R-02, which the register places before K5b (${registerFile}:6)`,
    `${planFile}:6: stage C names R-03, which the register does not place before K5b`,
    `${planFile}:7: stage G names R-06, which the register does not place after K5b`,
    `${planFile}:7: stage G names R-99, which the register does not hold`,
  ]);
  assert.equal(text.split("\n")[5], "| C conformance shapes before K5b | shapes | S | landed | the register rows placed before K5b (2): R-01, R-02 | priced |");
  assert.equal(text.split("\n")[6], "| G conformance behaviour after K5b | behaviour | K5b | landed | the register rows placed after K5b (2): R-02, R-03 | priced |");
  assert.deepEqual(planProjection(plan.replace("| C conformance", "| X conformance"), seeded).findings.filter((f) => f.startsWith(`${planFile}: `)),
    [`${planFile}: the stage table holds no row of stage C`]);
});
