/**
 * Trial only, never merged. Writes every input `kernel-behavior-oracle.integration-test.ts` hands to `kernelRun`, and
 * programs whose maps grow large, as one `cases.json` of argument lists: `shared-map-trial-inputs.ts <directory> [members]`.
 */
import { createHash } from "node:crypto";
import { readdir, writeFile } from "node:fs/promises";
import path from "node:path";

import { runScenario } from "@bpmn-lean/kernel";
import type { JsonValue } from "@bpmn-lean/temporal-host/host";
import { withScriptResults } from "@bpmn-lean/temporal-host/testing";

import { itemsModel, orderedModel, releaseModel, subtreeModel } from "./cost-witness-models.ts";
import { catalogProfile, cibCumulativeProfile, readCaseKernelProgram } from "./kernel-program.ts";
import { writeProgram } from "./kernel-targets.ts";
import { projectRoot, scriptTimeoutMs } from "./pipeline-target-support.ts";
import { populationStepDigests } from "./population-digest.ts";
import { populationPrograms } from "./population-programs.ts";
import { DiscoveredKind, discoverScenarios, scenarioKernelInput } from "./scenario-discovery.ts";

type Case = Readonly<{ name: string; group: "scenario" | "population" | "fixture" | "large"; runs: ReadonlyArray<ReadonlyArray<string>> }>;

const [directory = "", largest = "1024", only = ""] = process.argv.slice(2);
if (directory === "") throw new TypeError("usage: shared-map-trial-inputs.ts <directory> [members] [large]");
const wire = (value: unknown): unknown => JSON.parse(JSON.stringify(value)) as unknown;
const cases: Case[] = [];
let refused = 0;

for (const [index, scenario] of (only === "large" ? [] : await discoverScenarios()).entries()) {
  const scenarioPath = path.join(projectRoot, scenario.relativePath);
  const file = (name: string): string => path.join(directory, `${String(index)}-${name}.json`);
  switch (scenario.kind) {
    case DiscoveredKind.PopulationScenario: {
      const sources = await populationPrograms(scenario.relativePath, scenario.document);
      const paths = sources.map((_, deployment) => file(`source-${String(deployment)}`));
      await Promise.all(sources.map((source, deployment) => writeProgram(paths[deployment]!, source)));
      await writeFile(file("digests"), JSON.stringify(populationStepDigests(scenario.document.steps)), "utf8");
      cases.push({ name: scenario.relativePath, group: "population", runs: [["--population", file("digests"), ...paths, scenarioPath]] });
      break;
    }
    case DiscoveredKind.Scenario: {
      const input = await scenarioKernelInput(scenario.relativePath, scenario.document.bpmn, scenario.document.profile);
      if (input.kind === "refused") { refused += 1; break; }
      await writeProgram(file("program"), input.program);
      const document = withScriptResults(wire(input.program) as JsonValue, wire(scenario.document) as JsonValue, { timeoutMs: scriptTimeoutMs });
      await writeFile(file("scenario"), JSON.stringify(document), "utf8");
      cases.push({ name: scenario.relativePath, group: "scenario", runs: [["--host-view", file("program"), file("scenario")], [file("program"), file("scenario")]] });
      break;
    }
  }
}

if (only !== "large") {
  const fixtures = path.join(projectRoot, "packages/kernel/test/fixtures/host-functions");
  for (const name of (await readdir(fixtures)).filter((entry) => entry.endsWith(".kernel-fixture.json")).sort()) {
    cases.push({ name, group: "fixture", runs: [["--fixture", path.join(fixtures, name)]] });
  }
}

/** `total` members made `perAdd` at a time, then up to 100 of them completed one by one, all in one process instance. */
const complete = (commandId: string, elementId: string, activation: number): unknown => (
  { kind: "command", commandId, occurrence: { processInstanceId: "Instance_1", elementId, activation }, action: { kind: "completeUserTask", values: [] } });
const members = Number(largest);
const large = [
  { id: "subtree", model: subtreeModel, perAdd: 16, total: members, member: "SWork", profile: cibCumulativeProfile() },
  { id: "ordered", model: orderedModel, perAdd: 16, total: members, member: "SWork", profile: catalogProfile([], ["CIB-OP-0016"]) },
  { id: "release", model: releaseModel, perAdd: 16, total: members, member: "SWork", profile: cibCumulativeProfile() },
  { id: "items", model: itemsModel, perAdd: 1, total: Math.min(members, 256), member: "Spawn", profile: cibCumulativeProfile() },
];
for (const { id, model, perAdd, total, member, profile } of large) {
  const bytes = new TextEncoder().encode(model);
  const sha256 = createHash("sha256").update(bytes).digest("hex");
  const relativePath = `large-${id}.bpmn`;
  const program = await readCaseKernelProgram({ relativePath, bytes, sha256, overlay: null }, profile);
  const adds = total / perAdd;
  const document = {
    kind: "scenario", id: `large-${id}`, profile, bpmn: { id: `large-${id}`, relativePath, sha256, sourceOverlay: null },
    stimuli: [
      { kind: "start", commandId: "start", instanceId: "Instance_1", variables: [{ name: "n", value: { kind: "integer", value: perAdd } }] },
      ...Array.from({ length: adds }, (_, index) => complete(`add${String(index + 1)}`, "Add", index + 1)),
      ...Array.from({ length: Math.min(100, total) }, (_, index) => complete(`member${String(index + 1)}`, member, index + 1)),
    ],
    provenance: { normativeRefs: [], cibRevision: "none", cibRefs: [] },
  };
  const paths = [path.join(directory, `large-${id}-program.json`), path.join(directory, `large-${id}-scenario.json`)] as const;
  await writeProgram(paths[0], program);
  await writeFile(paths[1], JSON.stringify(document), "utf8");
  cases.push({ name: `large-${id}`, group: "large", runs: [paths] });
  try {
    const answer = wire(runScenario(program, document)) as { outcome: unknown; trace: ReadonlyArray<{ kind: string }> };
    await writeFile(path.join(directory, `large-${id}-typescript.json`), JSON.stringify(answer), "utf8");
    console.log(`LARGE ${id}: ${String(total)} members, ${String(document.stimuli.length)} inputs, outcome ${JSON.stringify(answer.outcome).slice(0, 200)}, trace of ${String(answer.trace.length)}`);
  } catch (error) {
    console.log(`LARGE ${id}: the TypeScript kernel failed: ${String(error).slice(0, 400)}`);
  }
}
await writeFile(path.join(directory, "cases.json"), JSON.stringify(cases), "utf8");
console.log(`INPUTS ${String(cases.length)} cases, ${String(refused)} scenarios whose source the reader refuses (they run no kernel)`);
