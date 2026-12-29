/**
 * The registration of a version whose Calls name processes of other deployments (PC-SCOPE-03): the engine assembles it with the
 * newest ones, again while other deployments overtake it, and registers it under the digest of its own document's program.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  EngineDeploymentStatus, engineDeploymentRequestId, engineRecordedVersion, registerEngineDeployment, type EngineDeploymentRequest, type EngineHost,
} from "@bpmn-lean/engine-api";
import { canonicalJson, type JsonValue } from "@bpmn-lean/temporal-host/host";

import { carried, check, document, order, overtaking, version } from "./caller-models.ts";
import { deployed, limits, standardProfile, testHost } from "./support.ts";

const deploymentId = (result: Awaited<ReturnType<typeof registerEngineDeployment>>): unknown =>
  result.status === EngineDeploymentStatus.Registered ? result.deploymentId : result;

test("a caller registers with the newest called process, under the digest of its own program and its own version", async () => {
  const host = testHost();
  await deployed(await check(host, 1));
  await deployed(await check(host, 2));
  const request = await order(host, 1);
  const result = await registerEngineDeployment(request);
  assert.deepEqual(result.status === EngineDeploymentStatus.Registered && [result.deploymentId, result.versions], [3, [["Order", 1]]]);
  assert.deepEqual(await carried(host, 3), [["Check", 2, 2]]);
  // Another population, where the same file finds another called process under another number.
  const other = testHost();
  await deployed(await check(other, 1));
  await deployed(await order(other, 1));
  const id = engineDeploymentRequestId({ ref: { definitionKey: "Order", version: 1, sha256: request.expectedSha256 }, profile: standardProfile.id, sourceOverlay: null });
  const [here, there] = [await host.population.deployment(id), await other.population.deployment(id)];
  assert.ok(here !== null && there !== null);
  assert.equal(here.digest, there.digest);
  const programs = [(await host.population.registered(3))!.program, (await other.population.registered(2))!.program].map((program: JsonValue) => canonicalJson(program));
  assert.notEqual(programs[0], programs[1]);
});

for (const times of [1, 2]) {
  test(`a caller overtaken ${String(times)} times by a newer called process registers with the newest of all`, async () => {
    const host = testHost();
    await deployed(await check(host, 1));
    const busy = overtaking(host, times, async (reading) => deployed(await check(host, 1 + reading)));
    assert.equal(deploymentId(await registerEngineDeployment(await order(busy, 1))), 2 + times);
    assert.deepEqual(await carried(host, 2 + times), [["Check", 1 + times, 1 + times]]);
    assert.equal(busy.readings(), 1 + times);
  });
}

test("a caller overtaken at every try is not taken: it uses no number, nothing is recorded, and the same request registers it later", async () => {
  const host = testHost();
  await deployed(await check(host, 1));
  const busy = overtaking(host, Infinity, async (reading) => deployed(await check(host, 1 + reading)));
  const request = await order(busy, 1);
  assert.deepEqual(await registerEngineDeployment(request), { status: EngineDeploymentStatus.NotTaken, code: "host.population.calledOvertaken" });
  assert.equal(busy.readings(), 3);
  assert.deepEqual(await host.population.deploymentIds(), [1, 2, 3, 4]);
  assert.equal(await engineRecordedVersion(host, { ref: { definitionKey: "Order", version: 1, sha256: request.expectedSha256 }, profile: standardProfile.id, sourceOverlay: null },
    Infinity), null);
  assert.equal(deploymentId(await registerEngineDeployment({ ...request, host })), 5);
  assert.deepEqual(await carried(host, 5), [["Check", 4, 4]]);
});

test("a deployed caller sent again is the version it was, with the called process it had; the next version takes the newest one", async () => {
  const host = testHost();
  await deployed(await check(host, 1));
  const request = await order(host, 1);
  const first = await registerEngineDeployment(request);
  await deployed(await check(host, 2));
  assert.deepEqual(await registerEngineDeployment(request), first);
  // Nothing but its record is asked for, so a called process that is gone since or cannot be read keeps no answer back.
  const unread = { ...host, population: { ...host.population, newestVersions: async () => { throw new Error("not to be read"); } } };
  assert.deepEqual(await registerEngineDeployment({ ...request, host: unread }), first);
  assert.equal(deploymentId(await registerEngineDeployment({ ...request, version: 2 })), 4);
  assert.deepEqual([await carried(host, 2), await carried(host, 4)], [[["Check", 1, 1]], [["Check", 2, 3]]]);
});

test("a caller of a caller carries what that one was deployed with, and a refused deployment does not mislead the numbers", async () => {
  const host = testHost();
  await deployed(await check(host, 1));
  await deployed(await order(host, 1));
  await deployed(await check(host, 2));
  // What the population refuses uses a number and is in no list of its deployments.
  assert.ok("refused" in await host.population.registerDeployment({ deploymentRequestId: "refused", label: null, digest: "refused",
    program: await ownProgram(host, await order(host, 9)) }));
  assert.equal(deploymentId(await registerEngineDeployment(await version(host, "Shop", 1, document("Shop", { target: "t:Order" })))), 5);
  assert.deepEqual(await carried(host, 5), [["Check", 1, 1], ["Order", 1, 2]]);
});

/** The program of the one document of `request`, as the engine sends it for a version without open Calls. */
async function ownProgram(host: EngineHost, request: EngineDeploymentRequest): Promise<JsonValue> {
  const { kernelProfileOptions, readKernelProgram } = await import("@bpmn-lean/bpmn-source");
  assert.equal(request.host, host);
  const read = await readKernelProgram({ bytes: request.bytes, overlay: null, profile: request.profile.id, limits }, kernelProfileOptions(request.profile.relations));
  assert.ok(read.kind === "read");
  return JSON.parse(JSON.stringify(read.program)) as JsonValue;
}

test("a caller whose Call nothing answers is no version the engine can register, and says which process it names", async () => {
  const host = testHost();
  const failure = async (request: EngineDeploymentRequest) => {
    const result = await registerEngineDeployment(request);
    assert.equal(result.status, EngineDeploymentStatus.Unproducible, JSON.stringify(result));
    return "failure" in result ? result.failure : assert.fail();
  };
  assert.equal((await failure(await order(host, 1))).code, "work.call.calledProcessMissing");
  assert.match((await failure(await order(host, 1))).evidence, /`Order`.*`Check`.*not deployed/u);
  await deployed(await check(host, 1));
  const lost = { ...host, population: { ...host.population, registered: async () => null } };
  const gone = await failure(await order(lost, 1));
  assert.equal(gone.code, "host.call.crossDeployment");
  assert.match(gone.evidence, /no longer has `Check` version 1/u);
  const bound = await failure(await order(host, 1, { target: "t:Check", binding: "deployment" }));
  assert.equal(bound.code, "host.call.crossDeployment");
  assert.match(bound.evidence, /binding deployment.*Set the binding to latest/u);
  assert.deepEqual(await host.population.deploymentIds(), [1]);
  assert.equal(deploymentId(await registerEngineDeployment(await order(host, 1))), 2);
});
