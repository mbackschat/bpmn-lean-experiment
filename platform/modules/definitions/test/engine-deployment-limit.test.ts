/** The engine takes a fixed number of deployments and never forgets one: who deploys learns it in time, and what the matter is after the last. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { DiagnosedFailure, FailureDiagnosis, decodeDefinitionDeployResult } from "@bpmn-lean/platform-contracts";
import { DefinitionDeploymentService, DefinitionHttpRoutes } from "@bpmn-lean/platform-definitions";
import { DefinitionRegistrationStatus, engineDeploymentCapacity, type RegisteredDefinitionVersion } from "@bpmn-lean/platform-engine-gateway";

import { decisionPlatform, files, profile, ruleProcess } from "./support/decision-file-platform.ts";

/** A platform whose engine already took `taken` deployments, and what it answers and tells its operator. */
function platformAfter(taken: number, unreadable: readonly number[] = []) {
  const platform = decisionPlatform();
  const told: unknown[] = [];
  const deployment = new DefinitionDeploymentService(platform.engine, platform.artifacts, platform.definitions, null, undefined, null, (error) => { told.push(error); });
  const earlier: RegisteredDefinitionVersion = {
    processId: "Other", semanticProfile: profile.id, sourceOverlay: null, version: 1, sourceSha256: "a".repeat(64), decisionFiles: [], deploymentId: taken,
  };
  platform.engine.registeredVersions = async () => ({ versions: taken === 0 ? [] : [earlier], unreadable });
  const routes = new DefinitionHttpRoutes(deployment, platform.starts, { operator: () => ({ actorId: "olga" }), maxSourceBytes: 1_000_000, reportInternalFailure: ({ error }) => { told.push(error); } });
  const post = async () => {
    const body = new FormData();
    body.append("bpmn", new Blob([Uint8Array.from(ruleProcess("P"))], { type: "application/xml" }), "p.bpmn");
    for (const { name, bytes } of files) body.append("dmn", new Blob([Uint8Array.from(bytes)], { type: "application/xml" }), name);
    const response = await routes.handle(new Request(`http://platform/api/v1/definitions?sourceId=s&semanticProfile=${encodeURIComponent(profile.id)}`, { method: "POST", body }));
    assert.ok(response !== null);
    return [response.status, await response.json()] as const;
  };
  return { ...platform, deployment, told, post };
}

const diagnoses = (told: readonly unknown[]) => told.map((error) => error instanceof DiagnosedFailure ? error.diagnosis : error);

test("from four fifths of the limit on each deployment tells its sender and the operator how many the engine has taken", async () => {
  for (const [taken, unreadable, notices, told] of [
    [0, [], [], []],
    [3_275, [], [], []],
    [3_276, [], ["3277 of 4096"], [FailureDiagnosis.EngineDeploymentsRunningOut]],
    [12, [4_000], ["4001 of 4096"], [FailureDiagnosis.EngineDeploymentsRunningOut]],
  ] as const) {
    const platform = platformAfter(taken, unreadable);
    const [status, body] = await platform.post();
    const result = decodeDefinitionDeployResult(body);
    assert.ok(status === 201 && result.status === "deployed");
    assert.deepEqual(result.notices.filter(({ code }) => code === "platform.engineDeploymentsRunningOut").map(({ detail }) => detail), notices, String(taken));
    assert.deepEqual(diagnoses(platform.told), told, String(taken));
  }
});

test("any other refusal of the engine's that is for good tells its sender the version, the code and that the file must change", async () => {
  for (const answer of [
    { refused: "host.population.deploymentMessageStartsBound" }, { refused: "host.capacity.stimulus" },
    { refused: "process.notExecutable", earlier: { refused: "process.notExecutable" } }, { refused: "any.later", earlier: { refused: "any.later" } },
  ]) {
    const platform = platformAfter(0);
    platform.host.population.registerDeployment = async () => answer;
    const [status, { error }] = await platform.post() as readonly [number, { error: { code: string; message: string } }];
    assert.deepEqual([status, error.code], [409, "conflict"], answer.refused);
    assert.equal(error.message, `The engine refused version 1 of P for good (${answer.refused}). That version cannot be started and is not listed. ` +
      "Sending the same file again does not help: change what the code names and deploy the changed file.");
  }
});

test("a version whose stored file the engine reads otherwise, or reads no more, tells its sender to send the file again and not to change it", async () => {
  for (const code of ["definitionIdentityDrift", "definitionCompilationRejected"]) {
    const platform = platformAfter(0);
    platform.engine.registerDefinitionVersion = async () => ({ status: DefinitionRegistrationStatus.Unproducible, failure: { code, evidence: "read otherwise" } });
    const [status, { error }] = await platform.post() as readonly [number, { error: { code: string; message: string } }];
    assert.deepEqual([status, error.code, error.message], [409, "conflict", `The engine refused version 1 of P for good (${code}), because it no longer reads the stored file as the platform did. ` +
      "That version cannot be started and is not listed. Send the file again: it becomes a new version, or the answer says what to change in it. If this message comes again, tell whoever operates this platform."]);
  }
});

test("after the last one a deployment is refused with its own code, the limit and what still works", async () => {
  const platform = platformAfter(engineDeploymentCapacity);
  platform.host.population.registerDeployment = async () => ({ refused: "host.population.deploymentCapacity" });
  const [status, { error }] = await platform.post() as readonly [number, { error: { code: string; message: string } }];
  assert.deepEqual([status, error.code], [409, "engineDeploymentsFull"]);
  assert.match(error.message, /all 4,096 deployments[\s\S]*cannot be started and is not listed[\s\S]*can still be started/u);
  assert.deepEqual(platform.told.map((failure) => diagnoses([(failure as Error).cause])), [[FailureDiagnosis.EngineDeploymentsFull]]);
  assert.deepEqual(await platform.deployment.listLatestDefinitions(), { definitions: [], unnamed: 0 });
});
