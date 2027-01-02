/**
 * Message starts and Timer start Schedules act only on a stored definition its bytes still compile to; the
 * publication and Schedule addresses are deterministic and domain-separated.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { createMemoryEngineHost, pendingSchedule } from "@bpmn-lean/engine-api/testing";
import {
  BpmnDefinitionMessageStartGateway,
  BpmnDefinitionScheduleGateway,
  BpmnEngineGateway,
  DefinitionCompilationStatus,
  DefinitionMessageStartDescriptionStatus,
  DefinitionMessageStartStatus,
  DefinitionScheduleHostPhase,
  DefinitionStartReadinessStatus,
  definitionScheduleHostId,
  definitionStartProcessInstanceId,
  messageStartPublicationCommandId,
  messageStartPublicationProcessInstanceId,
  messageStartPublicationWorkflowId,
  type DefinitionMessageStartRequest,
  type DefinitionScheduleHostRequest,
  type GatewayContext,
} from "@bpmn-lean/platform-engine-gateway";
import type { MemoryEngineHost } from "@bpmn-lean/engine-api/testing";

import { changedRelations, limits, profileRelations, register, scenarioBytes, sha256, standardProfile, testContext, testHost } from "./support.ts";

async function stored(host: MemoryEngineHost, path: string) {
  const bytes = await scenarioBytes(path);
  const gateway = new BpmnEngineGateway({ ...limits, host, profileRelations });
  const compiled = await gateway.compileDefinition({
    bytes, resources: [], sourceId: "stored", semanticProfile: standardProfile, expectedSha256: await sha256(bytes) });
  if (compiled.status !== DefinitionCompilationStatus.Accepted) throw new Error("not accepted");
  await register(gateway, { bytes, resources: [], sourceId: "stored", expectedSha256: compiled.source.sha256, semanticProfile: standardProfile,
    expectedProcessId: compiled.definition.processId, version: 1 });
  return {
    bytes,
    definition: {
      processId: compiled.definition.processId,
      version: 1,
      source: { id: "stored", sha256: compiled.source.sha256, byteLength: compiled.source.byteLength },
      semanticProfile: standardProfile,
      startCapabilities: compiled.startCapabilities,
    },
  };
}

async function messageStart(host: MemoryEngineHost): Promise<DefinitionMessageStartRequest> {
  const { bytes, definition } = await stored(host, "message-start-event/process.bpmn");
  const [start] = definition.startCapabilities.messageStarts;
  if (start === undefined) throw new Error("no Message start");
  const processInstanceId = messageStartPublicationProcessInstanceId("publication-1");
  return {
    bytes,
    resources: [],
    definition,
    messageStart: start,
    processInstanceId,
    commandId: messageStartPublicationCommandId("publication-1"),
    workflowId: messageStartPublicationWorkflowId(host.population.population, processInstanceId),
  };
}

test("a Message start is prepared, started at most once, and described as matching", async () => {
  const host = testHost();
  const gateway = new BpmnDefinitionMessageStartGateway(testContext(host));
  const request = await messageStart(host);
  const prepared = await gateway.prepare(request);
  assert.equal(prepared.status, DefinitionMessageStartStatus.Admitted);
  if (prepared.status !== DefinitionMessageStartStatus.Admitted) return;
  const ready = await gateway.ready({ ...request, expectedIntent: prepared.intent });
  if (ready.status !== DefinitionStartReadinessStatus.Ready) throw new Error(ready.failure.evidence);
  assert.deepEqual(await gateway.describe({ workflowId: request.workflowId, expectedIntent: prepared.intent }),
    { status: DefinitionMessageStartDescriptionStatus.Missing }, "a start that is ready is not sent");
  const address = async () => (await gateway.describe({ workflowId: request.workflowId, expectedIntent: null })).status;
  assert.equal(await address(), DefinitionMessageStartDescriptionStatus.Missing, "a caller without an intent learns that the address is free");
  assert.deepEqual(await ready.send(), { status: DefinitionMessageStartStatus.Started });
  assert.deepEqual(await ready.send(), { status: DefinitionMessageStartStatus.Started, found: true }, "and one that stood already is told as found");
  assert.deepEqual(await gateway.describe({ workflowId: request.workflowId, expectedIntent: prepared.intent }),
    { status: DefinitionMessageStartDescriptionStatus.Matching });

  assert.equal(await address(), DefinitionMessageStartDescriptionStatus.Divergent, "and that some start holds it");

  const { source } = request.definition;
  await register(new BpmnEngineGateway({ ...limits, host, profileRelations }), { bytes: request.bytes, resources: [], sourceId: source.id, expectedSha256: source.sha256,
    semanticProfile: standardProfile, expectedProcessId: request.definition.processId, version: 2 });
  const other = { ...request, definition: { ...request.definition, version: 2 } };
  const otherPrepared = await gateway.prepare(other);
  if (otherPrepared.status !== DefinitionMessageStartStatus.Admitted) throw new Error("not admitted");
  const otherReady = await gateway.ready({ ...other, expectedIntent: otherPrepared.intent });
  if (otherReady.status !== DefinitionStartReadinessStatus.Ready) throw new Error(otherReady.failure.evidence);
  assert.deepEqual(await otherReady.send(), { status: DefinitionMessageStartStatus.AddressTaken });
  const { status, held } = await gateway.describe({ workflowId: request.workflowId, expectedIntent: otherPrepared.intent });
  assert.deepEqual([status, held?.version, held?.sourceSha256], [DefinitionMessageStartDescriptionStatus.Divergent, 1, source.sha256]);
});

test("a stored start is ready only at the host whose population holds the program it was prepared for", async () => {
  const host = testHost();
  const request = await messageStart(host);
  const prepared = await new BpmnDefinitionMessageStartGateway(testContext(host)).prepare(request);
  if (prepared.status !== DefinitionMessageStartStatus.Admitted) throw new Error(prepared.evidence);
  const answer = async (context: GatewayContext, asked = request) =>
    (await new BpmnDefinitionMessageStartGateway(context).ready({ ...asked, expectedIntent: prepared.intent })).status;
  const { Ready, Undecided, IntegrityFailure } = DefinitionStartReadinessStatus;
  assert.equal(await answer(testContext(host)), Ready);
  assert.equal(await answer(testContext(testHost())), Undecided);
  assert.equal(await answer(testContext(host), { ...request, definition: { ...request.definition, version: 2 } }), Undecided);
  assert.equal(await answer(testContext(host, changedRelations)), IntegrityFailure);
  assert.equal(await answer(testContext(host), { ...request, bytes: new Uint8Array() }), IntegrityFailure);
});

test("a stored definition whose capabilities differ from its bytes is an integrity failure", async () => {
  const host = testHost();
  const request = await messageStart(host);
  const drifted = {
    ...request,
    definition: { ...request.definition, startCapabilities: { messageStarts: [], timerStarts: [] } },
  };
  const result = await new BpmnDefinitionMessageStartGateway(testContext(host)).prepare(drifted);
  assert.equal(result.status, DefinitionMessageStartStatus.IntegrityFailure);
});

/** The memory host deploys at 1,000 ms, so the PT1S start's one occurrence is due one second later. */
const dueAt = new Date(2_000).toISOString();

async function scheduleRequest(host: MemoryEngineHost): Promise<DefinitionScheduleHostRequest> {
  const { bytes, definition } = await stored(host, "timer-start-event/process.bpmn");
  const [timerStart] = definition.startCapabilities.timerStarts;
  if (timerStart === undefined) throw new Error("no Timer start");
  const listed = await new BpmnDefinitionScheduleGateway(testContext(host))
    .occurrences({ bytes, resources: [], definition, timerStart, from: dueAt, limit: 1 });
  if (listed.kind !== "listed" || listed.occurrences[0]?.dueAt !== dueAt) throw new Error("no occurrence at the due instant");
  return {
    bytes,
    definition,
    timerStart,
    dueAt,
    processInstanceId: listed.occurrences[0].processInstanceId,
    hostScheduleId: definitionScheduleHostId({ processId: definition.processId, version: 1, scheduleId: "s" }),
  };
}

test("a stored Timer start validates and its Schedule is created pending, then deleted", async () => {
  const host = testHost();
  host.schedules.stored = (created) => pendingSchedule(created, host.taskQueue);
  const gateway = new BpmnDefinitionScheduleGateway(testContext(host));
  const request = await scheduleRequest(host);
  const validated = await gateway.validateDefinition({
    bytes: request.bytes,
    resources: [],
    sourceId: "stored",
    expectedSha256: request.definition.source.sha256,
    semanticProfile: standardProfile,
    expectedProcessId: request.definition.processId,
  });
  assert.equal(validated.status, "accepted");
  assert.deepEqual(await gateway.createOrCompare(request), { phase: DefinitionScheduleHostPhase.Pending, paused: false });
  assert.equal(host.schedules.created[0]?.firing.dueMs, Date.parse(dueAt));
  await gateway.delete(request);
  assert.deepEqual(host.schedules.deleted, [request.hostScheduleId]);
});

test("occurrences carry the engine's instance identity; another instant is refused as no occurrence", async () => {
  const host = testHost();
  const gateway = new BpmnDefinitionScheduleGateway(testContext(host));
  const request = await scheduleRequest(host);
  // The kernel's `timerInstanceId` of deployment 1, start TimerStart_PT1S and the occurrence due at 2,000 ms.
  assert.equal(request.processInstanceId, "timer:1:1:15:TimerStart_PT1S:2000");
  assert.deepEqual(await gateway.occurrences({ ...request, resources: [], from: new Date(2_001).toISOString(), limit: 5 }),
    { kind: "listed", occurrences: [] });
  const other = await gateway.createOrCompare({ ...request, dueAt: new Date(2_500).toISOString() });
  assert.equal(other.phase, DefinitionScheduleHostPhase.IntegrityFailure);
  await assert.rejects(gateway.createOrCompare({ ...request, dueAt: "1970-01-01T00:00:02Z" }), TypeError,
    "a noncanonical instant is refused before the host is touched");
  assert.deepEqual(host.schedules.created, []);
});

test("a planned start on a date that has no public form is not listed", async () => {
  // PnD with eight digits is what one writes for never: from now it is beyond the year 275760, which JavaScript cannot name.
  for (const now of [1_000, Date.parse("2026-01-01T00:00:00.000Z")]) {
    const host = createMemoryEngineHost({ taskQueue: "gateway-test", now: () => now });
    const never = Buffer.from(Buffer.from(await scenarioBytes("timer-start-event/process.bpmn")).toString("utf8").replace(">PT1S<", ">P99999999D<"), "utf8");
    const gateway = new BpmnEngineGateway({ ...limits, host, profileRelations });
    const compiled = await gateway.compileDefinition({ bytes: never, resources: [], sourceId: "never", semanticProfile: standardProfile, expectedSha256: await sha256(never) });
    if (compiled.status !== DefinitionCompilationStatus.Accepted) throw new Error(JSON.stringify(compiled));
    await register(gateway, { bytes: never, resources: [], sourceId: "never", expectedSha256: compiled.source.sha256, semanticProfile: standardProfile, expectedProcessId: compiled.definition.processId, version: 1 });
    const { startCapabilities } = compiled;
    const [timerStart] = startCapabilities.timerStarts;
    assert.ok(timerStart !== undefined);
    const definition = { processId: compiled.definition.processId, version: 1, source: { id: "never", sha256: compiled.source.sha256, byteLength: compiled.source.byteLength }, semanticProfile: standardProfile, startCapabilities };
    assert.deepEqual(await new BpmnDefinitionScheduleGateway(testContext(host)).occurrences({ bytes: never, resources: [], definition, timerStart, from: new Date(0).toISOString(), limit: 5 }),
      { kind: "listed", occurrences: [] });
  }
});

test("a fired Schedule reports the started instance under the occurrence's identity", async () => {
  let now = 1_000;
  const host = createMemoryEngineHost({ taskQueue: "gateway-test", now: () => now });
  const gateway = new BpmnDefinitionScheduleGateway(testContext(host));
  const request = await scheduleRequest(host);
  await gateway.createOrCompare(request);
  now = Date.parse(dueAt);
  await host.schedules.fire(request.hostScheduleId);
  const started = await gateway.inspect(request);
  assert.equal(started.phase, DefinitionScheduleHostPhase.Started);
  if (started.phase === DefinitionScheduleHostPhase.Started) assert.equal(started.processInstanceId, request.processInstanceId);
  assert.equal((await gateway.inspect({ ...request, processInstanceId: "other" })).phase, DefinitionScheduleHostPhase.IntegrityFailure,
    "an instance identity other than the occurrence's is never accepted");
});

test("publication and Schedule addresses are deterministic and domain-separated", () => {
  assert.equal(messageStartPublicationProcessInstanceId("p"), messageStartPublicationProcessInstanceId("p"));
  assert.notEqual(messageStartPublicationProcessInstanceId("p"), messageStartPublicationProcessInstanceId("q"));
  assert.notEqual(messageStartPublicationProcessInstanceId("p").split(":")[1],
    messageStartPublicationCommandId("p").split(":")[1]);
  const reference = { processId: "P", version: 1, scheduleId: "s" };
  assert.equal(definitionScheduleHostId(reference), definitionScheduleHostId({ ...reference }));
  assert.notEqual(definitionScheduleHostId(reference), definitionScheduleHostId({ ...reference, version: 2 }));
  assert.throws(() => messageStartPublicationProcessInstanceId(""), TypeError);
});

test("a start's instance is named by its whole identity, apart from every other producer's and short whatever the identity's length", () => {
  const start = { processId: "P", version: 1, startId: "s" };
  const named = definitionStartProcessInstanceId(start);
  assert.equal(definitionStartProcessInstanceId({ ...start }), named);
  assert.match(named, /^[0-9a-f]{8}-[0-9a-f]{4}-8[0-9a-f]{3}-[89ab][0-9a-f]{3}-[0-9a-f]{12}$/u);
  // Computed once with another implementation: a stored start is found under this name for ever.
  assert.equal(named, "53c26e18-8a08-8e2e-a086-b689eabbdac7");
  const others = [
    { ...start, processId: "Q" }, { ...start, version: 11 }, { ...start, startId: "t" },
    // The same characters, divided otherwise between the three.
    { processId: "P,1", version: 1, startId: "s" }, { processId: "P", version: 1, startId: "1,s" },
    { processId: 'P",1,"s', version: 1, startId: "s" }, { processId: "P", version: 1, startId: 's",1,"s' },
    { processId: 'P",1,"1', version: 1, startId: "s" }, { processId: "P", version: 1, startId: '1",1,"s' },
  ].map(definitionStartProcessInstanceId);
  assert.equal(new Set([named, ...others]).size, others.length + 1);
  for (const id of [named, "s"]) assert.notEqual(messageStartPublicationProcessInstanceId(id), named);
  assert.equal(definitionStartProcessInstanceId({ processId: "P".repeat(100_000), version: 1, startId: "s".repeat(100_000) }).length, named.length);
  for (const wrong of [{ processId: "" }, { startId: "" }, { startId: "\ud800" }, { version: 0 }]) {
    assert.throws(() => definitionStartProcessInstanceId({ ...start, ...wrong }), TypeError);
  }
});
