import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";

import { loadTree, repositoryRoot } from "./kernel-guard-scan.ts";
import { exclusionClasses, loadLedger, type Row } from "./shape-ledger.ts";
import {
  inventoryBlock,
  parseRegister,
  refusalCodes,
  registerFile,
  renderInventory,
  resolveCodes,
  resolveRows,
  uncitedFamilies,
} from "./shape-ledger-register.ts";

const registerText = readFileSync(path.join(repositoryRoot, registerFile), "utf8");
const register = parseRegister(registerText);
const ledger = loadLedger();
const refusals = refusalCodes(loadTree());
const rowOf = (key: string): Row => {
  const row = ledger.rows.find((r) => r.key === key);
  if (row === undefined) throw new Error(`no ledger row ${key}`);
  return row;
};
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
    "## Verdicts", "", "| Key | Feature | Risk | Design | Placement |", "|---|---|---|---|---|", "| R-47 | DMN | - | - | - |", "",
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
  const modification = rowOf("RuntimeService.createModification(String)");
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
  const modification = rowOf("RuntimeService.createModification(String)");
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
