import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";

import { repositoryRoot } from "./kernel-guard-scan.ts";
import { exclusionClasses, loadLedger, type Row } from "./shape-ledger.ts";
import { inventoryBlock, parseRegister, registerFile, renderInventory, resolveRows, uncitedFamilies } from "./shape-ledger-register.ts";

const registerText = readFileSync(path.join(repositoryRoot, registerFile), "utf8");
const register = parseRegister(registerText);
const ledger = loadLedger();
const rowOf = (key: string): Row => {
  const row = ledger.rows.find((r) => r.key === key);
  if (row === undefined) throw new Error(`no ledger row ${key}`);
  return row;
};
const at = (row: Row): string => `${row.file}:${row.line} ${row.key}`;

test("every gap and excluded ledger row resolves to one register disposition", () => {
  assert.deepEqual(register.findings, []);
  assert.deepEqual(resolveRows(ledger.rows, register).findings, []);
});

test("the register's inventory is the generator's output", () => {
  assert.equal(inventoryBlock(registerText), renderInventory(ledger.rows, register),
    `${registerFile}: the inventory is not the generator's output; run node scripts/shape-ledger-register.ts --write`);
});

// A Verdicts row no ledger row cites is reported, not failed: a standards-profile row (an Error leaving a Sub-Process
// compensating its contents, an order-dependent model) has no CIB item in any denominator to cite it.
test("Verdicts rows no ledger row cites are reported", (t) => {
  t.diagnostic(`uncited Verdicts rows: ${uncitedFamilies(ledger.rows, register).join(", ") || "none"}`);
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
  ]);
});

test("a staged gap without a family, a gap citing an Out row, a cited family an outside class contradicts or an unknown family turns the resolution red", () => {
  const modification = rowOf("RuntimeService.createModification(String)");
  const history = rowOf("HistoryService.createHistoricActivityInstanceQuery()");
  const cached = rowOf("AbstractVariableScope.cachedElContext");
  const filter = rowOf("FilterEntity.id");
  const cascade = rowOf("DeleteProcessDefinitionsBuilder.cascade()");
  const strip = (row: Row): Row => ({ ...row, reason: row.reason.replaceAll(/ ?\[R-[0-9A-Z]{2}\]/gu, "") });
  /** The row with `keys` cited in its current reason, ahead of any prior classification. */
  const citing = (row: Row, keys: string): Row => {
    const [current = "", ...prior] = strip(row).reason.split("Prior classification");
    return { ...row, reason: [`${current.trimEnd()} ${keys} `, ...prior].join("Prior classification") };
  };
  const seeded: Row[] = [
    strip(modification),
    citing(modification, "[R-O2]"),
    citing(history, "[R-N1]"),
    citing(cached, "[R-N1]"),
    strip(filter),
    citing(filter, "[R-O2] [R-N1]"),
    citing(cascade, "[R-ZZ]"),
  ];
  assert.deepEqual(resolveRows(seeded, register).findings, [
    `${at(modification)}: resolves to no register disposition: a gap of stage C cites its Verdicts rows by [R-…]`,
    `${at(modification)}: a gap is in the goal, so it cites no Out row (R-O2)`,
    `${at(history)}: class history resolves to R-33, but the row cites R-N1`,
    `${at(cached)}: class implementation-detail is outside conformance, but the row cites R-N1`,
    `${at(filter)}: resolves to no register disposition: an excluded row of class optional-integration cites its Verdicts or Out row by [R-…]`,
    `${at(filter)}: cites the Out row R-O2 beside R-N1; an Out row is the row's only family`,
    `${at(cascade)}: cites R-ZZ, which the register does not hold`,
  ]);
  assert.deepEqual(resolveRows([strip(cascade)], register).findings, [], "a gap of a stage the register does not own resolves to its stage");
});
