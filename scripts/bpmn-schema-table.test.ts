/**
 * Locks the BPMN 2.0.2 schema table (`packages/bpmn-source/src/bpmn-2.0.2-schema-table.json`) to its generator, so
 * the reader's `source.schema` check reads exactly the pinned OMG schemas. The schemas are external; their absence
 * fails this guard.
 */
import assert from "node:assert/strict";
import { mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { test } from "node:test";

import { projectRoot, renderTable, schemaDirectory, tablePath } from "./bpmn-schema-table.ts";

test("the committed schema table is the generator's output", () => {
  assert.equal(readFileSync(path.join(projectRoot, tablePath), "utf8"), renderTable(),
    "run node scripts/bpmn-schema-table.ts --write");
});

test("the table reads every pinned XSD, so Diagram Interchange is checked like the model namespace", () => {
  const table = JSON.parse(readFileSync(path.join(projectRoot, tablePath), "utf8")) as Readonly<{
    source: ReadonlyArray<Readonly<{ artifact: string }>>;
  }>;
  assert.deepEqual(table.source.map(({ artifact }) => artifact).sort(),
    readdirSync(schemaDirectory).filter((file) => file.endsWith(".xsd")).sort());
});

test("a schema construct the table cannot express fails generation instead of being skipped", () => {
  const directory = mkdtempSync(path.join(tmpdir(), "bpmn-schema-table-"));
  const schema = (type: string): string => `<xsd:schema xmlns:xsd="http://www.w3.org/2001/XMLSchema" xmlns="urn:t"
  targetNamespace="urn:t" elementFormDefault="qualified">${type}</xsd:schema>`;
  try {
    writeFileSync(path.join(directory, "BPMN20.xsd"), schema(`<xsd:complexType name="t"><xsd:all/></xsd:complexType>`));
    assert.throws(() => renderTable(directory), /xsd:all is not supported/u);
    // A blocked derivation would make the reader's `xsi:type` rule, any derived type, too wide.
    writeFileSync(path.join(directory, "BPMN20.xsd"), schema(`<xsd:complexType name="t" block="extension"/>`));
    assert.throws(() => renderTable(directory), /block is not supported/u);
  } finally {
    rmSync(directory, { recursive: true, force: true });
  }
});
