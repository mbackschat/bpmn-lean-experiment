/** What an operator is told of an engine population that nobody created or that stands, from the first call that meets it. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { NotTakenError, PopulationGoneError, PopulationStandsError, enginePopulationStandsCode, engineShardLostCode, type EngineHost } from "@bpmn-lean/engine-api";
import { DiagnosedFailure, FailureDiagnosis, withoutPerson } from "@bpmn-lean/platform-contracts";
import { EnginePopulationTrouble, createBpmnEngineGatewayRuntime, populationTrouble } from "@bpmn-lean/platform-engine-gateway";
import { EngineSightingKind, createMemoryEngineHostRuntime } from "@bpmn-lean/platform-engine-gateway/testing";

import { limits, profileRelations, scenarioBytes, sha256, standardProfile } from "./support.ts";

const { diagnosedPopulation } = await import(new URL("../dist/diagnosed-population.js", import.meta.url).href) as typeof import("../src/diagnosed-population.ts");

const command = { commandId: "c", address: { name: "M" }, criteria: [], variables: [], mode: "any" };
const diagnosis = (expected: string) => (error: unknown): boolean => error instanceof DiagnosedFailure && error.diagnosis === expected;

test("every call of a population that nobody created says so", async () => {
  const reported: unknown[] = [];
  const { host } = createMemoryEngineHostRuntime({ created: false });
  const population = diagnosedPopulation(host.population, (error) => { reported.push(error); });
  const gone = diagnosis(FailureDiagnosis.EnginePopulationGone);
  assert.match(FailureDiagnosis.EnginePopulationGone, /check .* first; .*whether the engine ever registered a definition version of this installation.*; if it did, make no new population.*put back Temporal and the platform's database together, each from its backup, the platform's from the older one, .*"Putting back everything"; if it never did, .*create-population/u,
    "a new population is no way back for an installation whose Temporal was emptied");
  await assert.rejects(population.deployments(), gone);
  await assert.rejects(population.deployment("request"), gone);
  await assert.rejects(population.command("publish", command), gone);
  await assert.rejects(population.result("c"), gone);
  await assert.rejects(population.registerDeployment({ deploymentRequestId: "request", label: null, digest: "digest", program: {} }), gone);
  assert.deepEqual(reported, [], "who made the call reports its failure");
});

test("a command is asked for by its content as well", async () => {
  const { host } = createMemoryEngineHostRuntime();
  const asked: unknown[] = [];
  await diagnosedPopulation({ ...host.population, result: async (...given) => { asked.push(given); return { kind: "unknown" }; } }, () => undefined).result("c", "digest");
  assert.deepEqual(asked, [["c", "digest"]]);
});

test("which population the address leads to is told as it is, a missing one too, and a failure to ask is no diagnosis", async () => {
  const sighted = (options: Parameters<typeof createMemoryEngineHostRuntime>[0]) =>
    diagnosedPopulation(createMemoryEngineHostRuntime(options).host.population, () => undefined).sighting();
  assert.deepEqual(await sighted({ created: false }), { kind: EngineSightingKind.Absent });
  assert.equal((await sighted({})).kind, EngineSightingKind.Running);
  const error = new Error("unavailable");
  const { host } = createMemoryEngineHostRuntime();
  await assert.rejects(diagnosedPopulation({ ...host.population, sighting: () => Promise.reject(error) }, () => undefined).sighting(), (thrown) => thrown === error);
});

test("the platform's own registration of a version with a population that nobody created says so", async () => {
  const runtime = createBpmnEngineGatewayRuntime({
    inPersonsTime: withoutPerson,
    ...limits, profileRelations, reportFailure: () => undefined, reportRefusedCompletion: () => undefined,
    servedRequirements: { timers: true, messages: true, effects: true, userTasks: true, calls: true },
    temporalAddress: "unused", temporalTls: null, temporalNamespace: "unused", temporalTaskQueue: "gateway-test", temporalConnectTimeoutMs: 1,
    engineHostRuntime: createMemoryEngineHostRuntime({ taskQueue: "gateway-test", created: false }),
  });
  const bytes = await scenarioBytes("user-task-preserved-notation/process.bpmn");
  await assert.rejects(runtime.gateway.registerDefinitionVersion({ bytes, resources: [], sourceId: "approval", semanticProfile: standardProfile,
    expectedSha256: await sha256(bytes), expectedProcessId: "Process_SequentialUserTask", version: 1 }), diagnosis(FailureDiagnosis.EnginePopulationGone));
});

test("a population that stands is told as such, with a command it took and with one it did not take", async () => {
  const reported: unknown[] = [];
  const failing = (error: Error): EngineHost["population"] =>
    diagnosedPopulation({ ...createMemoryEngineHostRuntime().host.population, command: () => Promise.reject(error) }, (told) => { reported.push(told); });
  await assert.rejects(failing(new PopulationStandsError(enginePopulationStandsCode, "p")).command("publish", command), diagnosis(FailureDiagnosis.EnginePopulationStands));
  assert.deepEqual(reported, []);
  for (const code of [enginePopulationStandsCode, engineShardLostCode]) {
    const refused = new NotTakenError(code);
    await assert.rejects(failing(refused).command("publish", command), (error: unknown) => error === refused);
    assert.ok(diagnosis(FailureDiagnosis.EnginePopulationStands)(reported.at(-1)));
  }
  assert.equal(reported.length, 2);
  const full = new NotTakenError("host.population.queueFull");
  await assert.rejects(failing(full).command("publish", command), (error: unknown) => error === full);
  assert.equal(reported.length, 2, "what ends by itself is no matter for an operator");
});

test("a failure tells whether only whoever runs the platform ends it, before and after it was diagnosed", () => {
  const troubles: readonly (readonly [error: unknown, trouble: EnginePopulationTrouble | null])[] = [
    [new PopulationGoneError("host.population.absent", "p"), EnginePopulationTrouble.Gone],
    [new DiagnosedFailure(FailureDiagnosis.EnginePopulationGone), EnginePopulationTrouble.Gone],
    [new PopulationStandsError(enginePopulationStandsCode, "p"), EnginePopulationTrouble.Stands],
    [new DiagnosedFailure(FailureDiagnosis.EnginePopulationStands), EnginePopulationTrouble.Stands],
    [new NotTakenError(engineShardLostCode), EnginePopulationTrouble.Stands],
    [new NotTakenError("host.population.queueFull"), null],
    [new DiagnosedFailure(FailureDiagnosis.EngineVersionsUntold), null],
    [new Error("no Worker answers"), null],
  ];
  for (const [error, trouble] of troubles) assert.equal(populationTrouble(error), trouble, String(error));
});
