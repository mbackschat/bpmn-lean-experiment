/**
 * A start by hand at a Timer start (CIB-EXT-0080): the caller names the Event and begins one instance there. The
 * schedule's occurrences stay due, the engine never chooses the Event for the caller, and it takes no other kind of start.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  EngineDefinitionStartIntegrityCode,
  EngineDefinitionStartSelectionCode,
  EngineDefinitionStartStatus,
  EngineDeploymentStatus,
  EnginePublicationStatus,
  EngineStartDescriptionStatus,
  EngineStartReadinessStatus,
  describeBpmnDefinitionVersionStart,
  engineDefinitionMessageStartWorkflowId,
  engineDirectStartProtocol,
  engineProcessLocatorForCanonicalProcess,
  observeEngineProcessExecution,
  prepareBpmnDefinitionVersionStart,
  readyBpmnDefinitionVersionStart,
  registerEngineDeployment,
  startBpmnDefinitionVersion,
  startPreparedBpmnDefinitionVersion,
  type EngineDefinitionStartRequest,
  type EngineDefinitionStartResult,
  type EngineHost,
} from "@bpmn-lean/engine-api";

import { timerInstanceId } from "@bpmn-lean/kernel";

import { cibProfile, deployed, limits, scenarioBytes, sha256, testHost, testPopulation, type TestHost } from "./support.ts";

const forms = "open-rows/timer-start-forms";
const hourMs = 3_600_000;

type Change = Partial<Pick<EngineDefinitionStartRequest, "startEventId" | "initialVariables" | "processInstanceId" | "version">>;

async function stored(host: EngineHost, model: string | Uint8Array, expectedProcessId: string, change: Change = {}): Promise<EngineDefinitionStartRequest> {
  const bytes = typeof model === "string" ? await scenarioBytes(model) : model;
  return {
    host, bytes, sourceId: "batch", expectedSha256: await sha256(bytes), profile: await cibProfile(), expectedProcessId, version: 1,
    processInstanceId: "by-hand-1", initialVariables: [], limits, ...change,
  };
}

const timerOnly = async (host: EngineHost, change: Change = {}) =>
  deployed(await stored(host, `${forms}/duration-start.bpmn`, "Process_DurationBatch", change));

const code = (result: EngineDefinitionStartResult): string | null => "failure" in result ? result.failure.code : null;

const waiting = async (host: EngineHost, processInstanceId: string): Promise<readonly string[]> =>
  ((await host.processes.observation(engineDefinitionMessageStartWorkflowId(testPopulation, processInstanceId)) as unknown as
    Readonly<{ openWaits: readonly Readonly<{ id: Readonly<{ elementId: string }> }>[] }> | null)?.openWaits ?? []).map(({ id }) => id.elementId);

/** The population's answer to the due occurrence of the duration start, as its Schedule asks for it. */
const occurrence = (host: TestHost, deployedAtMs: number) => host.population.command("timerStart",
  { commandId: "fire", deploymentId: 1, startEvent: "StartAfterDuration", dueMs: deployedAtMs + hourMs });

test("a caller starts a Process at the Timer start it names before the date, with start variables", async () => {
  const host = testHost();
  const request = await timerOnly(host, {
    startEventId: "StartAfterDuration", initialVariables: [{ name: "requestedBy", value: { kind: "string", value: "Ada" } }] });
  assert.equal(code(await startBpmnDefinitionVersion(request)), null);
  assert.deepEqual(await waiting(host, "by-hand-1"), ["ReviewBatch"]);
});

test("the start by hand consumes no occurrence: the timer still starts its own instance", async () => {
  let now = 1_000;
  const host = testHost(undefined, () => now);
  assert.equal(code(await startBpmnDefinitionVersion(await timerOnly(host, { startEventId: "StartAfterDuration" }))), null);
  now += hourMs;
  const fired = await occurrence(host, 1_000);
  assert.match(JSON.stringify(fired), /"kind":"started","instanceId":"timer:/u);
  assert.deepEqual(await waiting(host, "by-hand-1"), ["ReviewBatch"]);
});

for (const [model, processId, startEventId] of [
  [`${forms}/duration-start.bpmn`, "Process_DurationBatch", "StartAfterDuration"],
  [`${forms}/timer-and-message-start.bpmn`, "Process_TimedOrAnnounced", "StartOnTimer"],
] as const) {
  test(`an unnamed start of ${processId} is refused before any Workflow starts, so its caller can add the name under the same identity`, async () => {
    const host = testHost();
    const unnamed = await deployed(await stored(host, model, processId));
    for (const _attempt of [1, 2]) assert.equal(code(await startBpmnDefinitionVersion(unnamed)), "no-start-event");
    assert.equal(await host.processes.describe(engineDefinitionMessageStartWorkflowId(testPopulation, "by-hand-1")), null);
    assert.equal(code(await startBpmnDefinitionVersion({ ...unnamed, startEventId })), null);
  });
}

test("a start stored without a name before its preparation refused it ends as rejected, never undecided", async () => {
  const request = await timerOnly(testHost());
  const readiness = await readyBpmnDefinitionVersionStart({
    ...request, deployment: null, expectedIntent: { protocol: engineDirectStartProtocol, intentSha256: "0".repeat(64) } });
  assert.deepEqual([readiness.status, "failure" in readiness && readiness.failure.code], [EngineStartReadinessStatus.Rejected, "no-start-event"]);
});

test("the same start sent twice is one instance, and the identity with other content is another start", async () => {
  const host = testHost();
  const request = await timerOnly(host, { startEventId: "StartAfterDuration" });
  assert.equal(code(await startBpmnDefinitionVersion(request)), null);
  assert.equal(code(await startBpmnDefinitionVersion(request)), null);
  assert.equal(code(await startBpmnDefinitionVersion({ ...request, initialVariables: [{ name: "x", value: { kind: "integer", value: 1 } }] })), "startAddressTaken");
  assert.deepEqual(await waiting(host, "by-hand-1"), ["ReviewBatch"]);
});

test("a prepared start by hand is sent as it was prepared and found again by its intent", async () => {
  const host = testHost();
  const request = await timerOnly(host, { startEventId: "StartAfterDuration" });
  const prepared = await prepareBpmnDefinitionVersionStart(request);
  if (prepared.status !== EngineDefinitionStartStatus.Admitted) throw new Error("not admitted");
  const send = { ...request, expectedIntent: prepared.intent, deployment: prepared.deployment };
  assert.equal(code(await startPreparedBpmnDefinitionVersion({ ...send, processInstanceId: "by-hand-2" })), EngineDefinitionStartIntegrityCode.ConstructorDrift);
  assert.equal(code(await startPreparedBpmnDefinitionVersion(send)), null);
  assert.equal(await describeBpmnDefinitionVersionStart({ host, processInstanceId: "by-hand-1", expectedIntent: prepared.intent }),
    EngineStartDescriptionStatus.Matching);
});

test("a superseded version is started by hand as any version is", async () => {
  const host = testHost();
  const first = await timerOnly(host, { startEventId: "StartAfterDuration" });
  await deployed(await stored(host, "open-rows/timer-start-population/hourly-start-v2.bpmn", "Process_DurationBatch", { version: 2 }));
  assert.equal(code(await startBpmnDefinitionVersion(first)), null);
  assert.deepEqual(await waiting(host, "by-hand-1"), ["ReviewBatch"]);
});

for (const [kind, model, processId, startEventId] of [
  ["Message", `${forms}/timer-and-message-start.bpmn`, "Process_TimedOrAnnounced", "StartOnMessage"],
  ["Signal", "open-rows/signal-start-compositions/shift-signals.bpmn", "Process_ShiftSignals", "StartShiftOpened"],
  ["Conditional", "open-rows/conditional-start-compositions/large-order.bpmn", "Process_LargeOrder", "StartLargeOrder"],
  ["None", "open-rows/message-start-compositions/request-intake.bpmn", "Process_RequestIntake", "StartManualRequest"],
] as const) {
  test(`a named ${kind} start is refused for its kind before any Workflow starts`, async () => {
    const host = testHost();
    const request = await deployed(await stored(host, model, processId, { startEventId }));
    assert.equal(code(await startBpmnDefinitionVersion(request)), EngineDefinitionStartSelectionCode.NoTimerStart);
    assert.equal(await host.processes.describe(engineDefinitionMessageStartWorkflowId(testPopulation, "by-hand-1")), null);
  });
}

for (const [what, startEventId] of [["no element", "Nowhere"], ["another element", "ReviewBatch"]] as const) {
  test(`a name that denotes ${what} is refused as unknown`, async () => {
    const host = testHost();
    assert.equal(code(await startBpmnDefinitionVersion(await timerOnly(host, { startEventId }))), EngineDefinitionStartSelectionCode.UnknownStartEvent);
    assert.equal(await host.processes.describe(engineDefinitionMessageStartWorkflowId(testPopulation, "by-hand-1")), null);
  });
}

test("beside a Message start the named Timer start begins its own path", async () => {
  const host = testHost();
  const request = await deployed(await stored(host, `${forms}/timer-and-message-start.bpmn`, "Process_TimedOrAnnounced", { startEventId: "StartOnTimer" }));
  assert.equal(code(await startBpmnDefinitionVersion(request)), null);
  assert.deepEqual(await waiting(host, "by-hand-1"), ["HandleTimedBatch"]);
});

test("a Process with two Timer starts, or with one beside a None start, is refused at its deployment", async () => {
  const beside = new TextEncoder().encode(`<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance"
    id="D" targetNamespace="urn:t"><process id="P" isExecutable="true"><startEvent id="Plain"/><startEvent id="Timed"><timerEventDefinition id="T">
    <timeDuration xsi:type="tFormalExpression">PT1H</timeDuration></timerEventDefinition></startEvent><userTask id="U"/><endEvent id="E"/>
    <sequenceFlow id="F1" sourceRef="Plain" targetRef="U"/><sequenceFlow id="F2" sourceRef="Timed" targetRef="U"/><sequenceFlow id="F3" sourceRef="U" targetRef="E"/>
    </process></definitions>`);
  for (const [model, processId] of [[`${forms}/two-timer-starts.bpmn`, "Process_TwoRuns"], [beside, "P"]] as const) {
    const registered = await registerEngineDeployment(await stored(testHost(), model, processId));
    assert.notEqual(registered.status, EngineDeploymentStatus.Registered);
    assert.match(JSON.stringify(registered), /start\.rootCombination/u);
  }
});

// A reader of the published history tells the two apart by the command and by the identity, which only the engine may give.
test("the published history of a start by hand and of an occurrence differ in their command alone", async () => {
  let now = 1_000;
  const host = testHost(undefined, () => now);
  const request = await timerOnly(host, { startEventId: "StartAfterDuration" });
  const started = await startBpmnDefinitionVersion(request);
  now += hourMs;
  await occurrence(host, 1_000);
  const first = async (processInstanceId: string) => {
    const read = await observeEngineProcessExecution({ host, definition: started.definition, processInstanceId, afterRevision: 0,
      locator: engineProcessLocatorForCanonicalProcess(testPopulation, processInstanceId) });
    if (read.status !== EnginePublicationStatus.Available) throw new Error(read.status);
    const [batch] = read.batches;
    if (batch === undefined) throw new Error("no batch");
    return batch;
  };
  const [byHand, fired] = [await first("by-hand-1"), await first(timerInstanceId(1, "StartAfterDuration", 1_000 + hourMs))];
  assert.deepEqual({ ...byHand, commandId: "" }, { ...fired, commandId: "" });
  assert.deepEqual([byHand.commandId.split(":")[0], fired.commandId.split(":")[0]], ["start", "population"]);
});
