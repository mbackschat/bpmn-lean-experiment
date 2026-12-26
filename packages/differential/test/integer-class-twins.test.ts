/**
 * The classed twins of the six `juel.integerCarrier` witnesses (CIB-LIM-0010): each differs from its schedule only by
 * its `id` and a `carrier` on every Integer, and the kernel decides it. A `-long` twin names the class the CIB runner
 * hands a classless Integer over as (CIB-CFG-0009), so CIB's answer to it is its schedule's retained one, which its
 * kernel result must equal at the CIB observation boundary; the behavior oracle compares a twin only with its own
 * evidence, which the hosted evidence batch retains later. `integer-class-contains-integer` names `integer`, the class
 * of `length()`, so it separates the class: CIB's answer differs from the `Long` one retained for its schedule. Both
 * kernels' answers for every twin agree in the behavior oracle.
 */
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import path from "node:path";
import { test } from "node:test";

import { ComparisonKind, DifferentialTarget, compareTargetResults } from "@bpmn-lean/differential";
import { runScenario } from "../../kernel/test/lean-paired.ts";

import { projectRoot } from "./pipeline-target-support.ts";
import { scenarioKernelInput } from "./scenario-discovery.ts";
import type { CanonicalResult, ScenarioDocument } from "./scenario-discovery.ts";

const table = "scenarios/open-rows/juel-core-table";
const schedules = [
  `${table}/integer-class-contains`, `${table}/list-equals-integers`, `${table}/list-index-of-integer`,
  `${table}/map-contains-value-integer`, `${table}/map-equals-integers`, "scenarios/open-rows/juel-core-forms/access-structured-results",
];

const read = async (relativePath: string): Promise<any> => JSON.parse(await readFile(path.join(projectRoot, relativePath), "utf8"));

/** The document without its `id` and without any `carrier`, at every depth. */
const classless = (document: ScenarioDocument): unknown =>
  JSON.parse(JSON.stringify(document, (key, value: unknown) => (key === "carrier" || key === "id" ? undefined : value)));

async function twin(schedule: string, carrier: string): Promise<Readonly<{ result: CanonicalResult; evidence: any }>> {
  const twinPath = `${schedule}-${carrier}.scenario.json`;
  const document = await read(twinPath) as ScenarioDocument;
  const original = await read(`${schedule}.scenario.json`) as ScenarioDocument;
  assert.equal(document.id, `${original.id}-${carrier}`);
  assert.deepEqual(classless(document), classless(original), `${twinPath} differs from its schedule only by its class`);
  const integers = JSON.stringify(document.stimuli).match(/"kind":"integer"/gu)?.length ?? 0;
  assert.ok(integers > 0, `${twinPath} carries an Integer`);
  assert.equal(JSON.stringify(document.stimuli).match(new RegExp(`"carrier":"${carrier}"`, "gu"))?.length, integers,
    `${twinPath} names the class of every Integer`);
  const input = await scenarioKernelInput(twinPath, document.bpmn, document.profile);
  assert.equal(input.kind, "program");
  if (input.kind !== "program") throw new Error(twinPath);
  const result = JSON.parse(JSON.stringify(runScenario(JSON.parse(JSON.stringify(input.program)), document as never))) as CanonicalResult;
  assert.deepEqual(result.outcome, { kind: "semantic", outcome: "committed" }, `${twinPath} is decided`);
  return { result, evidence: await read(`${schedule}.cibseven-evidence.json`) };
}

const atCib = (evidence: any, result: CanonicalResult) => compareTargetResults(
  { target: DifferentialTarget.RetainedCibEvidence, result: evidence.result }, [{ target: DifferentialTarget.KernelTs, result }]);

for (const schedule of schedules) {
  test(`${path.basename(schedule)}-long is decided and equals its schedule's retained CIB answer`, async () => {
    const { result, evidence } = await twin(schedule, "long");
    assert.equal(atCib(evidence, result).kind, ComparisonKind.Agreement, JSON.stringify(atCib(evidence, result)));
  });
}

test("integer-class-contains-integer is decided true, where CIB's retained answer for a Long list is false", async () => {
  const { result, evidence } = await twin(`${table}/integer-class-contains`, "integer");
  const state = result.trace.at(-1) as unknown as Readonly<{ openWaits: ReadonlyArray<Readonly<{ detail: Readonly<{ inputs: unknown }> }>> }>;
  assert.deepEqual(state.openWaits.map((wait) => wait.detail.inputs), [[{ name: "value", value: { kind: "boolean", value: true } }]]);
  const comparison = atCib(evidence, result);
  assert.equal(comparison.kind, ComparisonKind.Disagreement);
  if (comparison.kind === ComparisonKind.Disagreement) {
    assert.deepEqual(comparison.disagreement, {
      kind: "observationValue", path: "trace[2].openWaits[0].detail.inputs[0].value.value", expected: false, actual: true,
    });
  }
});
