/**
 * Direct start: preparation binds the exact start into an intent and starts nothing, the prepared start dispatches at
 * most once, a retry after a lost response is recognized by the retained intent, and recovery compares that intent.
 */
import assert from "node:assert/strict";
import { readFileSync, readdirSync } from "node:fs";
import { test } from "node:test";

import {
  EngineDefinitionStartIntegrityCode,
  EngineDefinitionStartStatus,
  EngineFailingReason,
  EnginePublicationStatus,
  EngineStartDescriptionStatus,
  describeBpmnDefinitionVersionStart,
  engineDefinitionMessageStartWorkflowId,
  engineDirectStartProtocol,
  engineInstanceIdentityReservedCode,
  engineProcessLocatorForCanonicalProcess,
  engineProcessWorkflowId,
  engineStartAddressHolder,
  engineStartAddressTakenCode,
  observeEngineProcessFlowNodeOccurrences,
  prepareBpmnDefinitionVersionStart,
  serializeEngineProcessLocator,
  startBpmnDefinitionVersion,
  startPreparedBpmnDefinitionVersion,
  type EngineDefinitionStartRequest,
  type EngineHost,
} from "@bpmn-lean/engine-api";

import { populationIdentityForms, startedInstanceId, timerInstanceId } from "@bpmn-lean/kernel";
import { canonicalBytes, chainCapacity } from "@bpmn-lean/temporal-host/host";

import { cibProfile, deployed, heldStart, limits, scenarioBytes, servesEverything, sha256, standardProfile, testHost, testPopulation } from "./support.ts";

async function request(host: EngineHost, processInstanceId = "instance-1"): Promise<EngineDefinitionStartRequest> {
  const bytes = await scenarioBytes("user-task-preserved-notation/process.bpmn");
  return deployed({
    host,
    bytes,
    sourceId: "approval",
    expectedSha256: await sha256(bytes),
    profile: standardProfile,
    expectedProcessId: "Process_SequentialUserTask",
    version: 3,
    processInstanceId,
    initialVariables: [{ name: "requester", value: { kind: "string", value: "ada" } }],
    limits,
  });
}

test("preparation yields an intent and an opaque locator and starts no chain", async () => {
  const host = testHost();
  const prepared = await prepareBpmnDefinitionVersionStart(await request(host));
  assert.equal(prepared.status, EngineDefinitionStartStatus.Admitted);
  if (prepared.status !== EngineDefinitionStartStatus.Admitted) return;
  assert.equal(prepared.intent.protocol, engineDirectStartProtocol);
  assert.match(prepared.intent.intentSha256, /^[0-9a-f]{64}$/u);
  assert.match(serializeEngineProcessLocator(prepared.locator), /^bpmn-process:bpmn-process-sha256%3A[0-9a-f]{64}$/u);
  assert.equal(await host.processes.describe("anything"), null);
  const again = await prepareBpmnDefinitionVersionStart(await request(host));
  assert.deepEqual(again, prepared);
});

test("the prepared start runs once; a retried dispatch is the same start; recovery finds it matching", async () => {
  const host = testHost();
  const prepared = await prepareBpmnDefinitionVersionStart(await request(host));
  if (prepared.status !== EngineDefinitionStartStatus.Admitted) throw new Error("not admitted");
  const started = await startPreparedBpmnDefinitionVersion({ ...await request(host), expectedIntent: prepared.intent, deployment: prepared.deployment });
  assert.equal(started.status, EngineDefinitionStartStatus.Started);
  assert.equal(started.definition.ref.version, 3);
  const retried = await startPreparedBpmnDefinitionVersion({ ...await request(host), expectedIntent: prepared.intent, deployment: prepared.deployment });
  assert.deepEqual([Object.hasOwn(started, "found"), retried], [false, { ...started, found: true }], "only a start that was there already is told as found");
  assert.equal(await describeBpmnDefinitionVersionStart({ host, processInstanceId: "instance-1", expectedIntent: prepared.intent }),
    EngineStartDescriptionStatus.Matching);
  assert.equal(await describeBpmnDefinitionVersionStart({ host, processInstanceId: "instance-2", expectedIntent: prepared.intent }),
    EngineStartDescriptionStatus.Missing);
  assert.equal(await describeBpmnDefinitionVersionStart({
    host, processInstanceId: "instance-1", expectedIntent: { ...prepared.intent, intentSha256: "0".repeat(64) } }),
    EngineStartDescriptionStatus.Divergent);
});

// A platform compares a repeated start by this digest, so a start without a key keeps the one it had before a start could name one.
// The digest also covers the compiled program: where only that changed, the literal is taken anew.
test("a start without a business key keeps the intent it had before a start could name one, and a key makes another start", async () => {
  const host = testHost();
  const intentOf = async (added: Partial<EngineDefinitionStartRequest>) => {
    const prepared = await prepareBpmnDefinitionVersionStart({ ...await request(host), ...added });
    if (prepared.status !== EngineDefinitionStartStatus.Admitted) throw new Error("not admitted");
    return prepared.intent.intentSha256;
  };
  const without = await intentOf({});
  assert.equal(without, "b274ff2da65135fa8d482d4dd6bacaa1f58595ef9f0f40dfd24013d746e8bff2");
  assert.equal(await intentOf({ businessKey: null }), without);
  const named = await intentOf({ businessKey: "4711" });
  assert.notEqual(named, without);
  assert.equal(await intentOf({ businessKey: "4711" }), named);
  assert.notEqual(await intentOf({ businessKey: "4712" }), named);
  await assert.rejects(intentOf({ businessKey: "" }), TypeError);
});

test("the instance publishes the business key its start named, and two instances may have the same one", async () => {
  const host = testHost();
  for (const processInstanceId of ["instance-1", "instance-2"]) {
    const started = await startBpmnDefinitionVersion({ ...await request(host, processInstanceId), businessKey: "4711" });
    if (started.status !== EngineDefinitionStartStatus.Started) throw new Error("not started");
    const page = await observeEngineProcessFlowNodeOccurrences({
      host, locator: engineProcessLocatorForCanonicalProcess(testPopulation, processInstanceId), definition: started.definition, processInstanceId, afterRevision: 0 });
    if (page.status !== EnginePublicationStatus.Available) throw new Error("not published");
    assert.deepEqual(page.batches.flatMap(({ transitions }) => transitions).flatMap(({ instances }) => instances ?? []),
      [{ processInstanceId, definition: null, businessKey: "4711", caller: null }]);
  }
});

for (const verdict of ["commits", "refuses"] as const) {
  test(`a description racing a start the kernel ${verdict} answers pending, then that start's own verdict`, async () => {
    const held = heldStart(testHost());
    const prepared = await prepareBpmnDefinitionVersionStart(await request(held.host));
    if (prepared.status !== EngineDefinitionStartStatus.Admitted) throw new Error("not admitted");
    const describe = () =>
      describeBpmnDefinitionVersionStart({ host: held.host, processInstanceId: "instance-1", expectedIntent: prepared.intent });
    const started = startPreparedBpmnDefinitionVersion({ ...await request(held.host), expectedIntent: prepared.intent, deployment: prepared.deployment });
    await held.reached;
    assert.equal(await describe(), EngineStartDescriptionStatus.Pending);
    held.release(verdict);
    assert.equal((await started).status,
      verdict === "commits" ? EngineDefinitionStartStatus.Started : EngineDefinitionStartStatus.Rejected);
    assert.equal(await describe(),
      verdict === "commits" ? EngineStartDescriptionStatus.Matching : EngineStartDescriptionStatus.NotCommitted);
  });
}

// Such a chain answers no Query, so without the server's count it would read like one without a Worker.
test("a start whose step fails again and again is described as failing, and one of another intent as divergent all the same", async () => {
  const host = testHost();
  const prepared = await prepareBpmnDefinitionVersionStart(await request(host));
  if (prepared.status !== EngineDefinitionStartStatus.Admitted) throw new Error("not admitted");
  await startPreparedBpmnDefinitionVersion({ ...await request(host), expectedIntent: prepared.intent, deployment: prepared.deployment });
  const processes = {
    describe: async (id: string) => { const described = await host.processes.describe(id); return described && { ...described, failing: EngineFailingReason.Failed }; },
    hostView: async () => { throw new Error("the chain answers no Query while its step fails"); },
  } as unknown as EngineHost["processes"];
  const described = (intentSha256: string) => describeBpmnDefinitionVersionStart({
    host: { ...host, processes }, processInstanceId: "instance-1", expectedIntent: { ...prepared.intent, intentSha256 } });
  assert.equal(await described(prepared.intent.intentSha256), EngineStartDescriptionStatus.Failing);
  assert.equal(await described("0".repeat(64)), EngineStartDescriptionStatus.Divergent);
});

test("a direct start the kernel refuses is retained yet described notCommitted, and its retry answers that refusal", async () => {
  const host = testHost();
  // A text over 8,192 bytes is outside the value domain, which the kernel judges at the start and the preparation does not.
  const refusedRequest = { ...await request(host, "refused-instance"),
    initialVariables: [{ name: "requester", value: { kind: "string", value: "x".repeat(8_193) } }] } as const;
  const prepared = await prepareBpmnDefinitionVersionStart(refusedRequest);
  if (prepared.status !== EngineDefinitionStartStatus.Admitted) throw new Error("not admitted");
  const refused = await startPreparedBpmnDefinitionVersion({ ...refusedRequest, expectedIntent: prepared.intent, deployment: prepared.deployment });
  assert.equal(refused.status, EngineDefinitionStartStatus.Rejected);
  if (refused.status === EngineDefinitionStartStatus.Rejected) assert.equal(refused.failure.code, "value-outside-domain");
  assert.equal(await describeBpmnDefinitionVersionStart({ host, processInstanceId: "refused-instance", expectedIntent: prepared.intent }),
    EngineStartDescriptionStatus.NotCommitted);
  const retried = await startPreparedBpmnDefinitionVersion({ ...refusedRequest, expectedIntent: prepared.intent, deployment: prepared.deployment });
  assert.equal(retried.status, EngineDefinitionStartStatus.Rejected);
  if (retried.status === EngineDefinitionStartStatus.Rejected) assert.equal(retried.failure.code, "startNotCommitted");
});

test("a retried dispatch racing its undecided start never answers that start refused", async () => {
  const held = heldStart(testHost());
  const prepared = await prepareBpmnDefinitionVersionStart(await request(held.host));
  if (prepared.status !== EngineDefinitionStartStatus.Admitted) throw new Error("not admitted");
  const dispatch = async () => startPreparedBpmnDefinitionVersion({ ...await request(held.host), expectedIntent: prepared.intent, deployment: prepared.deployment });
  const first = dispatch();
  await held.reached;
  await assert.rejects(dispatch(), /not confirmed yet/u);
  held.release("commits");
  assert.equal((await first).status, EngineDefinitionStartStatus.Started);
  assert.equal((await dispatch()).status, EngineDefinitionStartStatus.Started);
});

test("a start whose content differs from its intent is refused, and so is a different start at a taken address", async () => {
  const host = testHost();
  const prepared = await prepareBpmnDefinitionVersionStart(await request(host));
  if (prepared.status !== EngineDefinitionStartStatus.Admitted) throw new Error("not admitted");
  const drifted = await startPreparedBpmnDefinitionVersion({
    ...await request(host), initialVariables: [], expectedIntent: prepared.intent, deployment: prepared.deployment });
  assert.equal(drifted.status, EngineDefinitionStartStatus.IntegrityFailure);
  if (drifted.status === EngineDefinitionStartStatus.IntegrityFailure) {
    assert.equal(drifted.failure.code, EngineDefinitionStartIntegrityCode.ConstructorDrift);
  }
  assert.equal((await startBpmnDefinitionVersion(await request(host))).status, EngineDefinitionStartStatus.Started);
  const other = await startBpmnDefinitionVersion({ ...await request(host), initialVariables: [] });
  assert.equal(other.status, EngineDefinitionStartStatus.IntegrityFailure);
  if (other.status === EngineDefinitionStartStatus.IntegrityFailure) assert.equal(other.failure.code, engineStartAddressTakenCode);
  const address = engineProcessWorkflowId(testPopulation, "instance-1");
  assert.equal((await engineStartAddressHolder(host, address))?.ref.version, 3);
  assert.equal(await engineStartAddressHolder(host, `${address}-free`), null);
  const processes = { describe: async () => { throw new Error("no answer"); } } as unknown as EngineHost["processes"];
  assert.equal(await engineStartAddressHolder({ ...host, processes }, address), null);
});

// The engine would find such an instance where it looks for its own: at the due occurrence, the started or the called one.
for (const [named, identity] of [
  ["a Timer start's occurrence", timerInstanceId(1, "S", 0)],
  ["an instance a command starts", startedInstanceId("publish-1", 1, "S")],
  ["an instance a Call starts", "call:1:I:1:C:1"],
  ["no instance, in the engine's form", "timer:"],
] as const) {
  test(`a start under the identity the engine gives ${named} is refused before any Workflow starts`, async () => {
    const host = testHost();
    const refused = await startBpmnDefinitionVersion(await request(host, identity));
    assert.equal(refused.status, EngineDefinitionStartStatus.Rejected);
    if (refused.status === EngineDefinitionStartStatus.Rejected) assert.equal(refused.failure.code, engineInstanceIdentityReservedCode);
    assert.equal(await host.processes.describe(engineDefinitionMessageStartWorkflowId(testPopulation, identity)), null);
  });
}

test("an identity that only holds the engine's form further on is a caller's own", async () => {
  const started = await startBpmnDefinitionVersion(await request(testHost(), "order timer:1"));
  assert.equal(started.status, EngineDefinitionStartStatus.Started);
});

test("a deployment that does not serve the definition's needs refuses it with the host refusal code", async () => {
  const host = testHost({ ...servesEverything, userTasks: false });
  const prepared = await prepareBpmnDefinitionVersionStart(await request(host));
  assert.equal(prepared.status, EngineDefinitionStartStatus.Rejected);
  if (prepared.status === EngineDefinitionStartStatus.Rejected) assert.equal(prepared.failure.code, "host.userTasks");
});

test("a deployment without timers refuses a definition with an asynchronous continuation before its start, and starts the same one without it", async () => {
  const start = async (mark: string) => {
    const host = testHost({ ...servesEverything, timers: false });
    const bytes = new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?><bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL"
      xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="D" targetNamespace="urn:t"><bpmn:process id="P" isExecutable="true"><bpmn:startEvent id="Start"/>
      <bpmn:exclusiveGateway id="G"${mark}/><bpmn:endEvent id="End"/><bpmn:sequenceFlow id="F1" sourceRef="Start" targetRef="G"/><bpmn:sequenceFlow id="F2" sourceRef="G" targetRef="End"/>
      </bpmn:process></bpmn:definitions>`);
    const result = await startBpmnDefinitionVersion(await deployed({ host, bytes, sourceId: "gateway", expectedSha256: await sha256(bytes), profile: await cibProfile(),
      expectedProcessId: "P", version: 1, processInstanceId: "instance-1", initialVariables: [], limits }));
    return [result.status, result.status === EngineDefinitionStartStatus.Rejected ? result.failure.code : null,
      await host.processes.describe(engineDefinitionMessageStartWorkflowId(testPopulation, "instance-1")) !== null];
  };
  assert.deepEqual(await start(' camunda:asyncBefore="true"'), [EngineDefinitionStartStatus.Rejected, "host.timers", false]);
  assert.deepEqual(await start(""), [EngineDefinitionStartStatus.Started, null, true]);
});

test("a start of a definition version no registration holds is refused at its preparation, and prepares once it registers", async () => {
  const host = testHost();
  const early = { ...await request(testHost()), host };
  const refused = await prepareBpmnDefinitionVersionStart(early);
  assert.equal(refused.status, EngineDefinitionStartStatus.Rejected);
  if (refused.status === EngineDefinitionStartStatus.Rejected) assert.equal(refused.failure.code, "definition-not-deployed");
  assert.equal((await startBpmnDefinitionVersion(early)).status, EngineDefinitionStartStatus.Rejected);
  assert.equal(await host.processes.describe(engineDefinitionMessageStartWorkflowId(testPopulation, "instance-1")), null);

  await deployed(early);
  assert.equal((await prepareBpmnDefinitionVersionStart(early)).status, EngineDefinitionStartStatus.Admitted);
  assert.equal((await startBpmnDefinitionVersion(early)).status, EngineDefinitionStartStatus.Started);
});

test("a stored definition that no longer compiles, or compiles to another identity, is an integrity failure", async () => {
  const host = testHost();
  const wrongProcess = await prepareBpmnDefinitionVersionStart({ ...await request(host), expectedProcessId: "Other" });
  assert.equal(wrongProcess.status, EngineDefinitionStartStatus.IntegrityFailure);
  if (wrongProcess.status === EngineDefinitionStartStatus.IntegrityFailure) {
    assert.equal(wrongProcess.failure.code, EngineDefinitionStartIntegrityCode.IdentityDrift);
  }
  const wrongBytes = await prepareBpmnDefinitionVersionStart({ ...await request(host), expectedSha256: "0".repeat(64) });
  assert.equal(wrongBytes.status, EngineDefinitionStartStatus.IntegrityFailure);
  if (wrongBytes.status === EngineDefinitionStartStatus.IntegrityFailure) {
    assert.equal(wrongBytes.failure.code, EngineDefinitionStartIntegrityCode.CompilationRejected);
  }
});

test("a value outside the scenario contract is refused before dispatch", async () => {
  const host = testHost();
  const malformed = await prepareBpmnDefinitionVersionStart({
    ...await request(host),
    initialVariables: [{ name: "x", value: { kind: "bogus" } as never }],
  });
  assert.equal(malformed.status, EngineDefinitionStartStatus.Rejected);
  if (malformed.status === EngineDefinitionStartStatus.Rejected) assert.equal(malformed.failure.code, "stimulus.malformed");
});

test("a start at the host's start bound is admitted, one byte more is refused before any Workflow starts", async () => {
  const host = testHost();
  const pad = (characters: number) => ["a", "b", "c", "d", "e"].map((name, index) => ({
    name,
    value: { kind: "list", value: Array.from({ length: 16 }, (_, item) => ({ kind: "string",
      value: "x".repeat(Math.floor(characters / 80) + (index * 16 + item < characters % 80 ? 1 : 0)) })) },
  }));
  // The start stimulus preparation binds, which the host measures (`definition-start.ts`, `prepare`).
  const stimulus = (characters: number) => ({ kind: "start", commandId: "start:instance-1", instanceId: "instance-1", variables: pad(characters) });
  let characters = 60_000;
  characters += chainCapacity.startBytes - canonicalBytes(stimulus(characters));
  assert.equal(canonicalBytes(stimulus(characters)), chainCapacity.startBytes);
  const prepared = (initialVariables: ReturnType<typeof pad>) =>
    request(host).then((base) => prepareBpmnDefinitionVersionStart({ ...base, initialVariables: initialVariables as never }));
  assert.equal((await prepared(pad(characters))).status, EngineDefinitionStartStatus.Admitted);
  const refused = await prepared(pad(characters + 1));
  assert.equal(refused.status, EngineDefinitionStartStatus.Rejected);
  if (refused.status === EngineDefinitionStartStatus.Rejected) assert.equal(refused.failure.code, "host.capacity.start");
  assert.equal(await host.processes.describe("anything"), null);
});

test("the forms a host reserves are those of every function that writes an identity from length-prefixed parts", () => {
  const sources = new URL("../../kernel/src/", import.meta.url);
  const written = readdirSync(sources, { recursive: true, encoding: "utf8" }).filter((file) => file.endsWith(".ts"))
    .flatMap((file) => Array.from(readFileSync(new URL(file, sources), "utf8").matchAll(/`([a-z]+:)\$\{(?:utf8ByteSize|lengthPrefixed)\(/gu), ([, form]) => form));
  assert.deepEqual(written.toSorted(), [...populationIdentityForms].toSorted());
});
