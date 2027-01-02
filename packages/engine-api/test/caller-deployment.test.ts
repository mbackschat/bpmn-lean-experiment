/**
 * The registration of a version whose Calls name processes of other deployments (PC-SCOPE-03): the engine assembles it with the
 * newest ones, again while other deployments overtake it, and registers it under the digest of its own document's program.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  EngineDeploymentStatus, engineDeploymentRequestId, engineRecordedVersion, registerEngineDeployment, type EngineDeploymentRequest, type EngineHost,
} from "@bpmn-lean/engine-api";
import { canonicalJson, sendLimitEpochMs, sendingBefore, type JsonValue } from "@bpmn-lean/temporal-host/host";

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

test("what a registration asks about other deployments is sent no longer than the work it belongs to has time", async () => {
  const host = testHost();
  await deployed(await check(host, 1));
  await deployed(await order(host, 1));
  const { labelled } = host.population;
  const limits: number[] = [];
  host.population.labelled = async (id) => {
    limits.push(sendLimitEpochMs());
    return await labelled.call(host.population, id);
  };
  const until = Date.now() + 60_000;
  const request = await order(host, 2);
  assert.equal(deploymentId(await sendingBefore(until, () => registerEngineDeployment(request))), 3);
  assert.deepEqual([...new Set(limits)], [until], "for the version before it, and for the process it calls");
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

test("a version that a later one of its process passed registers no more, also where the later one came between its readings", async () => {
  const host = testHost();
  await deployed(await check(host, 1));
  await deployed(await order(host, 2));
  const passed = { status: EngineDeploymentStatus.Passed, by: 2 };
  assert.deepEqual(await registerEngineDeployment(await order(host, 1)), passed);
  assert.deepEqual(await host.population.deploymentIds(), [1, 2]);
  assert.equal(deploymentId(await registerEngineDeployment(await order(host, 3))), 3);
  const other = testHost();
  await deployed(await check(other, 1));
  const busy = overtaking(other, 1, async () => deployed(await order(other, 2)));
  assert.deepEqual(await registerEngineDeployment(await order(busy, 1)), passed);
  assert.deepEqual(await other.population.deploymentIds(), [1, 2]);
});

test("a version whose number the engine gave another file is passed by that one, and a repetition of that one is not", async () => {
  const host = testHost();
  await deployed(await check(host, 1));
  const theirs = await version(host, "Order", 2, document("Order", { target: "t:Check" }, "Other"));
  await deployed(theirs);
  assert.deepEqual(await registerEngineDeployment(await order(host, 2)), { status: EngineDeploymentStatus.Passed, by: 2 });
  assert.deepEqual(await host.population.deploymentIds(), [1, 2]);
  assert.equal(deploymentId(await registerEngineDeployment(theirs)), 2);
  // Another server registers the very same version after this one found no record of it, before or after it reads what is newest.
  for (const member of ["deployment", "newestVersions"] as const) {
    const other = testHost();
    await deployed(await check(other, 1));
    const busy = overtaking(other, 1, async () => deployed(await order(other, 2)), member);
    assert.equal(deploymentId(await registerEngineDeployment(await order(busy, 2))), 2, member);
    assert.deepEqual(await other.population.deploymentIds(), [1, 2]);
  }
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

test("a registered caller tells which versions it calls, by the engine's numbers and the versions they were deployed as", async () => {
  const host = testHost();
  const calls = async (request: EngineDeploymentRequest) => {
    const result = await registerEngineDeployment(request);
    return result.status === EngineDeploymentStatus.Registered ? result.calls : assert.fail(JSON.stringify(result));
  };
  // The platform's number 5 is the engine's first version of the process.
  const first = await check(host, 5);
  assert.deepEqual(await calls(first), []);
  const checkVersion = { key: "Check", version: 1, deployedAs: { definitionKey: "Check", version: 5, sha256: first.expectedSha256 } };
  const orderRequest = await order(host, 1);
  const orderVersion = { key: "Order", version: 1, deployedAs: { definitionKey: "Order", version: 1, sha256: orderRequest.expectedSha256 } };
  const orderCalls = [{ caller: orderVersion, element: "C", called: checkVersion, within: false }];
  assert.deepEqual(await calls(orderRequest), orderCalls);
  await deployed(await check(host, 6));
  assert.deepEqual(await calls(orderRequest), orderCalls, "asked again after a newer version, it tells what it registered with");
  const shop = await calls(await version(host, "Shop", 1, document("Shop", { target: "t:Order" })));
  assert.deepEqual(shop?.map(({ caller, element, called }) => [caller.key, caller.version, element, called.key, called.version]),
    [["Shop", 1, "C", "Order", 1], ["Order", 1, "C", "Check", 1]]);
  // The program that would tell it is gone; the registration stands.
  assert.equal(await calls({ ...orderRequest, host: { ...host, population: { ...host.population, registered: async () => null } } }), null);
});

/** The program of the one document of `request`, as the engine sends it for a version without open Calls. */
async function ownProgram(host: EngineHost, request: EngineDeploymentRequest): Promise<JsonValue> {
  const { kernelProfileOptions, readKernelProgram } = await import("@bpmn-lean/bpmn-source");
  assert.equal(request.host, host);
  const read = await readKernelProgram({ bytes: request.bytes, overlay: null, profile: request.profile.id, limits }, kernelProfileOptions(request.profile.relations));
  assert.ok(read.kind === "read");
  return JSON.parse(JSON.stringify(read.program)) as JsonValue;
}

test("a caller whose Call nothing answers tells why, and whether another deployment can end that", async () => {
  const host = testHost();
  const failure = async (request: EngineDeploymentRequest, status = EngineDeploymentStatus.CalledUnfit) => {
    const result = await registerEngineDeployment(request);
    assert.equal(result.status, status, JSON.stringify(result));
    return "failure" in result ? result.failure : assert.fail();
  };
  assert.equal((await failure(await order(host, 1))).code, "work.call.calledProcessMissing");
  assert.equal((await failure(await order(host, 1))).evidence, "`Order` calls the process `Check`, which is not deployed. Deploy `Check` first, then `Order` again.");
  await deployed(await check(host, 1));
  const lost = { ...host, population: { ...host.population, registered: async () => null } };
  const gone = await failure(await order(lost, 1));
  assert.equal(gone.code, "host.call.deploymentLost");
  assert.match(gone.evidence, /no longer has `Check` version 1/u);
  const bound = await failure(await order(host, 1, { target: "t:Check", binding: "deployment" }), EngineDeploymentStatus.Unproducible);
  assert.equal(bound.code, "host.call.binding");
  assert.equal(bound.evidence, "`Order` calls `Check` in its own deployment, but the file does not contain it. Put both into one file, or set the binding to `latest`.");
  // No deployment of another file ends that, so it is the document's own defect, whatever became of the called process.
  const fixed = "`Order` calls a fixed version of `Check`. The engine can only call the newest one of another file. Set the binding to `latest`.";
  for (const at of [host, lost]) {
    assert.equal((await failure(await order(at, 1, { target: `t:Check" camunda:calledElementVersion="1`, binding: "version" }), EngineDeploymentStatus.Unproducible)).evidence, fixed);
  }
  assert.deepEqual(await host.population.deploymentIds(), [1]);
  assert.equal(deploymentId(await registerEngineDeployment(await order(host, 1))), 2);
});
