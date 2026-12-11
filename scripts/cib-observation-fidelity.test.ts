import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import {
  type SchemaDocument, type SchemaSet, classifiedRows, collectFieldArms, fidelityHeading, populationHeading, requiredDefinition,
} from "./cib-observation-fields.ts";

const projectRoot = fileURLToPath(new URL("../", import.meta.url));

test("classifies every canonical CIB state field at schema depth", async () => {
  const [resultSource, scenarioSource, policy] = await Promise.all([
    readFile(`${projectRoot}/contracts/schemas/canonical-result.schema.json`, "utf8"),
    readFile(`${projectRoot}/contracts/schemas/scenario.schema.json`, "utf8"),
    readFile(`${projectRoot}/docs/CIB-OBSERVATION-POLICY.md`, "utf8"),
  ]);
  const result = JSON.parse(resultSource) as SchemaDocument;
  const schemas: SchemaSet = new Map(
    [result, JSON.parse(scenarioSource) as SchemaDocument].map((document) => [document.$id, document]),
  );
  const expectedPaths = collectFieldArms(schemas, result, requiredDefinition(result, "state"));
  assert.deepEqual([...classifiedRows(policy, fidelityHeading).keys()].toSorted(), [...expectedPaths.keys()].toSorted());
});

test("classifies every field of retained CIB population evidence with the comparator's treatment", async () => {
  const [populationSource, scenarioSource, policy] = await Promise.all([
    readFile(`${projectRoot}/contracts/schemas/cibseven-population-evidence.schema.json`, "utf8"),
    readFile(`${projectRoot}/contracts/schemas/scenario.schema.json`, "utf8"),
    readFile(`${projectRoot}/docs/CIB-OBSERVATION-POLICY.md`, "utf8"),
  ]);
  const population = JSON.parse(populationSource) as SchemaDocument;
  // A reference into any other schema is a leaf: the canonical state and outcome are classified by the canonical
  // table, and the evidence envelope's identities by the evidence script that binds them.
  const schemas: SchemaSet = new Map(
    [population, JSON.parse(scenarioSource) as SchemaDocument].map((document) => [document.$id, document]),
  );
  const expectedPaths = collectFieldArms(schemas, population, population);
  assert.deepEqual([...classifiedRows(policy, populationHeading).keys()].toSorted(), [...expectedPaths.keys()].toSorted());
  const section = policy.slice(policy.indexOf(populationHeading));
  const treated = Array.from(section.matchAll(/^\| `[^`]+` \| `[^`]+` \| [^|]*\S[^|]* \| [^|]*\S[^|]* \|$/gmu));
  assert.equal(treated.length, expectedPaths.size, "each population field row states the comparator's treatment and its reason");
});
