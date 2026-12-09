/**
 * Every field the [CIB observation policy](../../../docs/CIB-OBSERVATION-POLICY.md) classifies `not-claimed` is one no
 * comparison against retained CIB evidence reads: `atCibBoundary` drops it from a canonical state, and the population
 * comparator never projects it. The S1-F1 audit (2026-12-09) found the class: `carrier` stood `not-claimed` while the
 * comparator compared it, so a classed input disagreed with evidence that cannot hold a class. Each row is checked by
 * building an observation that holds the field, once for every schema arm that carries it, and asserting the comparison
 * never sees it; a field the comparison reads is classified by the claim it makes, `adapter-decided` at the least.
 */
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import path from "node:path";
import { test } from "node:test";

import { atCibBoundary, comparePopulationResults } from "@bpmn-lean/differential";
import type { PopulationResultDocument } from "@bpmn-lean/differential";

import {
  type ArmKinds, type SchemaDocument, classifiedRows, collectFieldArms, fidelityHeading, populationHeading,
} from "../../../scripts/cib-observation-fields.ts";
import { projectRoot } from "./pipeline-target-support.ts";

type Json = Record<string, unknown>;

const schema = async (name: string): Promise<SchemaDocument> =>
  JSON.parse(await readFile(path.join(projectRoot, "contracts/schemas", name), "utf8")) as SchemaDocument;

/**
 * `document` with `sentinel` at `fieldPath`, entering the first element of each list on the way and giving each object
 * it creates the `kind` its arm requires.
 */
function planted(document: Json, fieldPath: string, arms: ArmKinds, sentinel: string): Json {
  const copy = structuredClone(document);
  const kinds = new Map(arms);
  let target: Json = copy;
  let at = "";
  const segments = fieldPath.split(".");
  for (const [index, segment] of segments.entries()) {
    const list = segment.endsWith("[]");
    const name = list ? segment.slice(0, -2) : segment;
    const memberPath = at.length === 0 ? name : `${at}.${name}`;
    const elementPath = list ? `${memberPath}[]` : memberPath;
    if (index === segments.length - 1) {
      target[name] = list ? [sentinel] : sentinel;
      break;
    }
    const existing = list ? (target[name] as unknown[] | undefined)?.[0] : target[name];
    const child: Json = typeof existing === "object" && existing !== null && !Array.isArray(existing)
      ? existing as Json
      : (kinds.has(elementPath) ? { kind: kinds.get(elementPath) } : {});
    if (list) target[name] = [child, ...((target[name] as unknown[] | undefined) ?? []).slice(1)];
    else target[name] = child;
    target = child;
    at = elementPath;
  }
  return copy;
}

const baseState: Json = { kind: "state", instanceId: "Instance_1", status: "running", logicalTimeMs: 0, variables: [], openWaits: [] };

/** Each not-claimed state field and arm that `boundary` lets through, as `path (arm kinds)`. */
function unenforcedStateFields(
  fields: ReadonlyMap<string, ReadonlyArray<ArmKinds>>,
  notClaimed: ReadonlyArray<string>,
  boundary: (observation: unknown) => unknown,
): string[] {
  return notClaimed.flatMap((field) => [...new Set((fields.get(field) ?? [[]]).map((arms) => JSON.stringify(arms)))]
    .flatMap((arms, index) => {
      const sentinel = `not-claimed-${String(index)}-${field}`;
      const seen = JSON.stringify(boundary(planted(baseState, field, JSON.parse(arms) as ArmKinds, sentinel)));
      return seen.includes(sentinel) ? [`${field} ${arms}`] : [];
    }));
}

const stateInputs = async () => {
  const [result, scenario, policy] = await Promise.all([
    schema("canonical-result.schema.json"), schema("scenario.schema.json"),
    readFile(path.join(projectRoot, "docs/CIB-OBSERVATION-POLICY.md"), "utf8"),
  ]);
  const schemas = new Map([result, scenario].map((document) => [document.$id, document]));
  const fields = collectFieldArms(schemas, result, result.$defs["state"]!);
  const notClaimed = [...classifiedRows(policy, fidelityHeading)].filter(([, fidelity]) => fidelity === "not-claimed").map(([field]) => field);
  return { fields, notClaimed };
};

test("atCibBoundary drops every not-claimed canonical state field, in every arm that carries it", async () => {
  const { fields, notClaimed } = await stateInputs();
  assert.ok(notClaimed.length > 0, "the policy classifies no state field not-claimed");
  assert.deepEqual(notClaimed.filter((field) => !fields.has(field)), [], "a not-claimed row names no schema field");
  assert.deepEqual(unenforcedStateFields(fields, notClaimed, atCibBoundary), []);
});

test("the state check reports every not-claimed field a boundary keeps, and keeps a claimed field", async () => {
  const { fields, notClaimed } = await stateInputs();
  const unenforced = unenforcedStateFields(fields, notClaimed, (observation) => observation);
  assert.deepEqual([...new Set(unenforced.map((entry) => entry.split(" ")[0]))], notClaimed);
  const status = planted(baseState, "variables[].value.value", [["variables[].value", "string"]], "claimed-sentinel");
  assert.ok(JSON.stringify(atCibBoundary(status)).includes("claimed-sentinel"), "the boundary drops a claimed field");
});

/** A kernel population result and the CIB evidence it agrees with at the boundary. */
const kernelPopulation: Json = {
  deployments: [{ deploymentId: 1, definitionRef: "a", versions: [{ key: "P", version: 1 }], outcome: { kind: "deployed" } }],
  steps: [{ commandId: "publish", ordinal: 1, at: 0,
    resolution: { kind: "committed", target: { processInstanceId: "I", elementId: "Receive", activation: 1 } } }],
  processStates: [],
};
const cibPopulation: Json = {
  ...kernelPopulation,
  steps: [{ commandId: "publish", ordinal: 1, at: 0, outcome: "committed",
    resolution: { kind: "committed", target: { processInstanceId: "I", elementId: "Receive", activation: 1 } } }],
};

/**
 * Each not-claimed population evidence field `compare` reads, planted with different values on both sides: a field of
 * the evidence's `result` into both results, an envelope field beside the evidence's result members.
 */
function unenforcedPopulationFields(
  fields: ReadonlyMap<string, ReadonlyArray<ArmKinds>>,
  notClaimed: ReadonlyArray<string>,
  compare: (evidence: PopulationResultDocument, kernel: PopulationResultDocument) => unknown,
): string[] {
  assert.equal(compare(cibPopulation as PopulationResultDocument, kernelPopulation as PopulationResultDocument), null);
  return notClaimed.filter((field) => (fields.get(field) ?? [[]]).some((arms) => {
    const inResult = field.startsWith("result.");
    const local = inResult ? field.slice("result.".length) : field;
    const shifted = arms.map(([at, kind]) => [at.startsWith("result.") ? at.slice("result.".length) : at, kind] as const);
    const evidence = planted(cibPopulation, local, shifted, "cib-sentinel");
    const kernel = inResult ? planted(kernelPopulation, local, shifted, "kernel-sentinel") : kernelPopulation;
    return compare(evidence as PopulationResultDocument, kernel as PopulationResultDocument) !== null;
  }));
}

const populationInputs = async () => {
  const [population, scenario, policy] = await Promise.all([
    schema("cibseven-population-evidence.schema.json"), schema("scenario.schema.json"),
    readFile(path.join(projectRoot, "docs/CIB-OBSERVATION-POLICY.md"), "utf8"),
  ]);
  const schemas = new Map([population, scenario].map((document) => [document.$id, document]));
  const fields = collectFieldArms(schemas, population, population);
  const notClaimed = [...classifiedRows(policy, populationHeading)].filter(([, fidelity]) => fidelity === "not-claimed").map(([field]) => field);
  return { fields, notClaimed };
};

test("the population comparator reads no not-claimed field of retained CIB population evidence", async () => {
  const { fields, notClaimed } = await populationInputs();
  assert.ok(notClaimed.length > 0, "the policy classifies no population field not-claimed");
  assert.deepEqual(unenforcedPopulationFields(fields, notClaimed, (evidence, kernel) => comparePopulationResults(evidence, kernel, 0)), []);
});

test("the population check reports a not-claimed field a comparator reads", async () => {
  const { fields, notClaimed } = await populationInputs();
  const strict = (evidence: PopulationResultDocument, kernel: PopulationResultDocument) => {
    const strip = ({ outcome: _outcome, ...step }: Json) => step;
    const steps = (document: PopulationResultDocument) => document.steps.map((step) => strip(step as Json));
    return JSON.stringify({ ...evidence, steps: steps(evidence) }) === JSON.stringify({ ...kernel, steps: steps(kernel) }) ? null : "differs";
  };
  assert.deepEqual(unenforcedPopulationFields(fields, notClaimed, strict), notClaimed);
});
