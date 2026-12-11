import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";

import { dashboardFindings } from "./register-dashboard.ts";

const entry = (id: string, status: string): string => `### ${id} — title\n\n**Status:** ${status}\n\nBody.\n`;
const dashboard = (agr: string, lim: string): string =>
  `| Lane | Recorded entries | Open candidates | Meaning |\n|---|---:|---:|---|\n` +
  `| Normative agreement records | ${agr} | x |\n| Known CIB limitations within reviewed scope | ${lim} | x |\n`;

test("the register's dashboard counts its live entries", () => {
  assert.deepEqual(dashboardFindings(readFileSync("docs/CIB-BPMN-RELATION-REGISTER.md", "utf8")), []);
});

test("a withdrawn entry is not counted and an open candidate is counted in its own column", () => {
  const entries = entry("CIB-AGR-0001", "Reviewed bounded agreement") + entry("CIB-AGR-0002", "Withdrawn, not an agreement") +
    entry("CIB-LIM-0001", "Candidate limitation") + entry("CIB-LIM-0002", "Known limitation") +
    entry("CIB-LIM-0003", "Superseded by CIB-LIM-0002");
  assert.deepEqual(dashboardFindings(dashboard("1 | 0", "1 | 1") + entries), []);
  assert.deepEqual(dashboardFindings(dashboard("2 | 0", "1 | 0") + entries), [
    "Normative agreement records: the dashboard says 2 recorded and 0 open candidates, the entries hold 1 and 0",
    "Known CIB limitations within reviewed scope: the dashboard says 1 recorded and 0 open candidates, the entries hold 1 and 1",
  ]);
});

test("two entries under one identifier are reported", () => {
  const entries = entry("CIB-LIM-0001", "Reviewed limitation") + entry("CIB-LIM-0001", "Reviewed limitation");
  assert.deepEqual(dashboardFindings(dashboard("0 | 0", "1 | 0") + entries), ["CIB-LIM-0001: 2 entries"]);
});

test("an entry whose lane has no dashboard row is reported", () => {
  assert.deepEqual(dashboardFindings(dashboard("0 | 0", "0 | 0") + entry("CIB-OP-0001", "Permitted detail")), [
    "Permitted operational details: no dashboard row",
  ]);
});
