/**
 * Incident operations: a technical failure under a profile that turns it into an incident, once its runs pass the
 * default retries, shows as an incident wait with its generation; Retry reopens the effect; an operation naming a generation that is not open reaches the kernel,
 * which rejects it as stale in the same step that would apply it. A step whose answer the host cannot use shows as held, and
 * its release permits one more attempt.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { scriptProtocol } from "@bpmn-lean/kernel";
import {
  EngineDefinitionStartStatus,
  EngineFailingReason,
  EnginePart,
  EngineSignalFailureReason,
  EngineStandCause,
  EngineIncidentObservationStatus,
  EngineIncidentOperationKind,
  engineIncidentOfScript,
  engineScriptFailure,
  EngineUntakenReason,
  EngineWaitingCause,
  cancelEngineProcess,
  engineProcessLocatorForCanonicalProcess,
  failingEngineInstances,
  observeEngineProcessIncidents,
  releaseEngineHold,
  startBpmnDefinitionVersion,
  submitEngineIncidentOperation,
  type EngineHoldId,
  type EngineHost,
} from "@bpmn-lean/engine-api";

import {
  CapacityBound, ChainState, NotTakenError, PendingStand, capacityCode, populationCapacity, startRefusalCodes, untakenAfterMs, type PendingStep, type ProcessDescription,
} from "@bpmn-lean/temporal-host/host";

import { deployed, incidentProfile, limits, sha256, testHost, testPopulation, type TestHost } from "./support.ts";

const occurrence = { processInstanceId: "incident-instance", elementId: "ServiceTask_Record", activation: 1 };
const locator = engineProcessLocatorForCanonicalProcess(testPopulation, "incident-instance");
const workflowId = decodeURIComponent(locator.slice("bpmn-process:".length));

/**
 * The `service-task-effect` probe's process without its `camunda:asyncBefore`, which the incident operations do not read
 * and whose job the start would leave standing before the effect.
 */
const effectProcess = new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn"
  id="Definitions_ServiceTaskEffectProbe" targetNamespace="https://bpmn-lean.local/engine-api/process-operations">
  <bpmn:process id="Process_ServiceTaskEffectProbe" isExecutable="true">
    <bpmn:startEvent id="StartEvent_1"/>
    <bpmn:serviceTask id="ServiceTask_Record" implementation="urn:bpmn-lean:effect:probe-v1"
      camunda:delegateExpression="\${bpmnLeanEffectHandler}"/>
    <bpmn:endEvent id="EndEvent_1"/>
    <bpmn:sequenceFlow id="Flow_StartToService" sourceRef="StartEvent_1" targetRef="ServiceTask_Record"/>
    <bpmn:sequenceFlow id="Flow_ServiceToEnd" sourceRef="ServiceTask_Record" targetRef="EndEvent_1"/>
  </bpmn:process>
</bpmn:definitions>`);

async function begun(bytes = effectProcess): Promise<TestHost> {
  const host = testHost();
  const start = await startBpmnDefinitionVersion(await deployed({
    host,
    bytes,
    sourceId: "effect",
    expectedSha256: await sha256(bytes),
    profile: incidentProfile,
    expectedProcessId: "Process_ServiceTaskEffectProbe",
    version: 1,
    processInstanceId: "incident-instance",
    initialVariables: [],
    limits,
  }));
  assert.equal(start.status, EngineDefinitionStartStatus.Started);
  return host;
}

async function failed(): Promise<TestHost> {
  const host = await begun();
  // CIB's three default retries (`JobEntity.DEFAULT_RETRIES`): the third failed run raises the incident.
  for (const run of [1, 2, 3]) {
    const failure = await host.processes.arrive(workflowId,
      { kind: "effectResult", commandId: `fail-${String(run)}`, occurrence, outcome: { kind: "technicalFailure" } });
    assert.equal(failure.outcome, "committed");
  }
  return host;
}

test("a technical failure shows as one open incident with its generation", async () => {
  const host = await failed();
  const observed = await observeEngineProcessIncidents({ host, locator, hostingProcessInstanceId: "incident-instance" });
  assert.equal(observed.status, EngineIncidentObservationStatus.Observed);
  if (observed.status !== EngineIncidentObservationStatus.Observed) return;
  assert.equal(observed.incidents.length, 1);
  assert.deepEqual(observed.incidents[0]?.id, occurrence);
  assert.equal(observed.incidents[0]?.detail.kind, "incident");
  assert.equal(observed.incidents[0]?.detail["generation"], 1);
});

test("only a Script's incident tells how it failed, and only by the engine's own code", () => {
  const detail = (protocol: string, cause?: string) => ({ kind: "incident", generation: 1, cancellable: true,
    effect: { protocol, operation: "javascript", arguments: [], failures: 1, send: null }, ...(cause === undefined ? {} : { cause }) }) as const;
  assert.deepEqual(["script-error-thrown", "script-memory-exceeded", "script-name-unbindable", "script-process-ended", "script-process-lost", "script-time-exceeded", "script-host-object", "any text", undefined]
    .map((cause) => engineScriptFailure(detail(scriptProtocol, cause))), ["scriptThrew", "scriptMemory", "scriptName", "scriptEnded", "scriptLost", "scriptTime", null, null, null]);
  assert.equal(engineScriptFailure(detail("another", "script-error-thrown")), null);
  assert.equal(engineScriptFailure({ kind: "incident", generation: 1, cancellable: true, job: { phase: "before", flow: null, dueMs: 0 }, cause: "script-error-thrown" }), null);
});

test("an incident of a Script is told as one whether its cause is known or not", () => {
  const incident = { kind: "incident", generation: 1, cancellable: true } as const;
  const detail = (protocol: string, cause?: string) => ({ ...incident, effect: { protocol, operation: "javascript", arguments: [], failures: 1, send: null }, ...(cause === undefined ? {} : { cause }) });
  assert.deepEqual([undefined, "script-error-thrown", "any text"].map((cause) => engineIncidentOfScript(detail(scriptProtocol, cause))), [true, true, true]);
  assert.equal(engineIncidentOfScript(detail("another", "script-error-thrown")), false);
  assert.equal(engineIncidentOfScript({ ...incident, job: { phase: "before", flow: null, dueMs: 0 } }), false);
});

test("Retry of the open generation commits and closes the incident", async () => {
  const host = await failed();
  const retried = await submitEngineIncidentOperation({
    host, locator, hostingProcessInstanceId: "incident-instance",
    operation: { kind: EngineIncidentOperationKind.RetryIncident, commandId: "retry-1", incident: { occurrence, generation: 1 } },
  }, Infinity);
  assert.deepEqual(retried, { kind: "semantic", commandId: "retry-1", outcome: "committed", code: null });
  const observed = await observeEngineProcessIncidents({ host, locator, hostingProcessInstanceId: "incident-instance" });
  assert.deepEqual(observed, { status: EngineIncidentObservationStatus.Observed, incidents: [], holds: [], untaken: { known: true, untaken: [] }, waitingForSlot: 0 });
});

test("an operation on a generation that is not open is rejected by the kernel as stale and changes nothing", async () => {
  const host = await failed();
  const before = await host.processes.hostView(workflowId);
  for (const kind of [EngineIncidentOperationKind.RetryIncident, EngineIncidentOperationKind.CancelIncidentProcess]) {
    const stale = await submitEngineIncidentOperation({
      host, locator, hostingProcessInstanceId: "incident-instance",
      operation: { kind, commandId: `${kind}-2`, incident: { occurrence, generation: 2 } },
    }, Infinity);
    assert.deepEqual(stale, { kind: "semantic", commandId: `${kind}-2`, outcome: "rejected", code: "incident-generation-stale" });
  }
  assert.deepEqual(await host.processes.hostView(workflowId), before);
});

test("an operation for an instance the locator does not name is unknown, sent to nobody, whether the instance there runs or ended", async () => {
  const host = await failed();
  const cancel = (hostingProcessInstanceId: string, commandId: string) => submitEngineIncidentOperation({
    host, locator, hostingProcessInstanceId,
    operation: { kind: EngineIncidentOperationKind.CancelIncidentProcess, commandId, incident: { occurrence, generation: 1 } },
  }, Infinity);
  const before = await host.processes.hostView(workflowId);
  assert.deepEqual(await cancel("another", "cancel-1"), { kind: "processUnknown", commandId: "cancel-1", processInstanceId: "another" });
  assert.deepEqual(await host.processes.hostView(workflowId), before);
  assert.deepEqual(await cancel("incident-instance", "cancel-2"), { kind: "semantic", commandId: "cancel-2", outcome: "committed", code: null });
  assert.deepEqual(await cancel("another", "cancel-3"), { kind: "processUnknown", commandId: "cancel-3", processInstanceId: "another" });
});

test("an instance that ended or halted is closed though its chain still runs, and a halt that could not be read is no answer", async () => {
  /** What the incidents of `host`'s instance read as while its chain runs on for Signals it owes, `hostView` answering so. */
  const observed = async (host: TestHost, hostView: TestHost["processes"]["hostView"]) => {
    const { processes } = host;
    const running: EngineHost["processes"] = {
      ...answeringAs(processes), hostView,
      describe: async (id) => { const described = await processes.describe(id); return described && { ...described, chain: ChainState.Running }; },
    };
    return (await observeEngineProcessIncidents({ host: { ...host, processes: running }, locator, hostingProcessInstanceId: "incident-instance" })).status;
  };
  const open = await failed();
  const halt = { commandId: "host:population", outcome: "unsupported", code: "host.population.registrationCapacity" };
  assert.equal(await observed(open, (id) => open.processes.hostView(id)), EngineIncidentObservationStatus.Observed);
  assert.equal(await observed(open, async (id) => ({ ...await open.processes.hostView(id), halt })), EngineIncidentObservationStatus.Closed);
  assert.equal(await observed(open, () => Promise.reject(new Error("no Worker answers"))), EngineIncidentObservationStatus.Unavailable);
  const ended = await failed();
  await submitEngineIncidentOperation({ host: ended, locator, hostingProcessInstanceId: "incident-instance",
    operation: { kind: EngineIncidentOperationKind.CancelIncidentProcess, commandId: "cancel", incident: { occurrence, generation: 1 } } }, Infinity);
  assert.equal(await observed(ended, (id) => ended.processes.hostView(id)), EngineIncidentObservationStatus.Closed);
});

test("the instances whose step the engine fails to carry out are told by their own names, and a foreign chain is not", async () => {
  const host = await begun();
  const { memo } = (await host.processes.describe(workflowId))!;
  const asked: string[] = [];
  const ingress = { known: true, stands: [], cutSignals: [], failedSignals: [], unansweredMessages: [], unansweredSinceEpochMs: null, waiting: { instances: { held: 0, limit: 8_192 }, addresses: { held: 0, limit: 65_536 } } };
  const failing: EngineHost["processes"]["failing"] = async (taskQueue) => {
    asked.push(taskQueue);
    return { more: true, chains: [
      { workflowId, memo, reason: EngineFailingReason.OtherRelease, sinceMs: 5_000 },
      { workflowId: "of another client", memo: { kind: "something else" }, reason: EngineFailingReason.Failed, sinceMs: null },
    ], population: { more: false, parts: [{ part: EnginePart.Ingress, reason: EngineFailingReason.NotFinished, sinceMs: 6_000 }] } };
  };
  assert.deepEqual(await failingEngineInstances({ ...host, processes: { ...answeringAs(host.processes), failing } }),
    { instances: [{ processInstanceId: "incident-instance", reason: EngineFailingReason.OtherRelease, sinceEpochMs: 5_000 }], more: true,
      engine: { more: false, parts: [{ part: EnginePart.Ingress, reason: EngineFailingReason.NotFinished, sinceEpochMs: 6_000 }], ingress } });
  assert.deepEqual(asked, [testPopulation]);
  assert.deepEqual(await failingEngineInstances(host), { instances: [], more: false, engine: { parts: [], more: false, ingress } });
});

test("what the ingress says of itself is told beside the instances, and its silence takes nothing from them and is reported", async () => {
  const host = await begun();
  const reported: unknown[] = [];
  const asking = async (standing: EngineHost["population"]["standing"]) => (await failingEngineInstances({
    ...host, population: Object.assign(Object.create(host.population) as EngineHost["population"], { standing }), reportFailure: (error) => { reported.push(error); },
  })).engine;
  const waiting = { instances: { held: 8_000, limit: 8_192 }, addresses: { held: 9_000, limit: 65_536 } };
  const cut = { atMs: 5_000, reached: 1_000 };
  const failed = { deploymentId: 4, elementId: "Catch", count: 2, firstMs: 1_000, lastMs: 5_000, senderId: "S", receiver: { kind: "waits" as const, processInstanceId: "R" } };
  const line = { deploymentId: 4, elementId: "Catch", count: 2, firstEpochMs: 1_000, lastEpochMs: 5_000, senderId: "S", receiver: failed.receiver };
  const reasons = [["unknown-variable", EngineSignalFailureReason.DataMissing], ["juel.textCapacity", EngineSignalFailureReason.ResultNotStorable],
    ["host.capacity.state", EngineSignalFailureReason.TooMuchData], ["host.capacity.handOff", EngineSignalFailureReason.TooMuchData], ["host.capacity.scriptRequest", EngineSignalFailureReason.TooMuchForScript], ["identifier-bound", EngineSignalFailureReason.ResultNotStorable],
    ["closure-bound", EngineSignalFailureReason.TooManySteps], ["host.capacity.pendingTimers", EngineSignalFailureReason.TooManyTimers],
    ["correlation-key-unbound", EngineSignalFailureReason.KeyMissing], ["correlation-key-empty", EngineSignalFailureReason.KeyEmpty], ["correlation-key-type", EngineSignalFailureReason.KeyNotText],
    ["host.capacity.updates", EngineSignalFailureReason.InstanceFull], ["host.capacity.history", EngineSignalFailureReason.InstanceFull], ["host.population.instanceIdentityBound", EngineSignalFailureReason.NoIdentity], ["host.population.instanceIdentityInUse", EngineSignalFailureReason.NoIdentity],
    ["host.population.deploymentLost", EngineSignalFailureReason.VersionLost], ["workflow-closed", EngineSignalFailureReason.EndedFromOutside], ["host.population.receiverUnanswered", EngineSignalFailureReason.NoAnswer], ["a code of a later release", EngineSignalFailureReason.StepFailed]] as const;
  assert.deepEqual((await asking(async () => ({ stands: [{ cause: EngineStandCause.StepWaits, sinceMs: 7_000 }], waiting,
    notices: { cut: [{ ...cut, processInstanceId: "ended long ago" }, { ...cut, processInstanceId: null, reached: 890 }],
      failed: reasons.map(([code]) => ({ ...failed, code })) }, unanswered: { sinceMs: null, messages: [] } }))).ingress, {
    known: true, stands: [{ cause: EngineStandCause.StepWaits, sinceEpochMs: 7_000 }], waiting, cutSignals: [
      { atEpochMs: 5_000, processInstanceId: "ended long ago", reached: 1_000 },
      { atEpochMs: 5_000, processInstanceId: null, reached: 890 },
    ], failedSignals: reasons.map(([, reason]) => ({ ...line, reason })), unansweredMessages: [], unansweredSinceEpochMs: null });
  const { memo } = (await host.processes.describe(workflowId))!;
  const waits = async (named: typeof memo) => (await asking(async () => ({ stands: [{ cause: EngineStandCause.InstanceSilent, sinceMs: 7_000, asked: "delivery", chain: { workflowId, memo: named }, others: 2, message: { deploymentId: 4, messageId: "M" } }],
    waiting, notices: { cut: [], failed: [] }, unanswered: { sinceMs: null, messages: [] } }))).ingress.stands;
  assert.deepEqual(await waits(memo), [{ cause: EngineStandCause.InstanceSilent, sinceEpochMs: 7_000, asked: "delivery", processInstanceId: "incident-instance", others: 2, message: { deploymentId: 4, messageId: "M" } }]);
  assert.deepEqual(await waits(null), [{ cause: EngineStandCause.InstanceSilent, sinceEpochMs: 7_000, asked: "delivery", processInstanceId: null, others: 2, message: { deploymentId: 4, messageId: "M" } }]);
  const refused = { deploymentId: 4, messageId: "M", refused: 2, firstMs: 1_000, lastMs: 5_000, answeredMs: null };
  const { unansweredMessages, unansweredSinceEpochMs } = (await asking(async () => ({ stands: [], waiting, notices: { cut: [], failed: [] }, unanswered: { sinceMs: 500, messages: [
    { ...refused, chain: { workflowId, memo } }, { ...refused, messageId: null, answeredMs: 6_000, chain: { workflowId, memo: null } }] } }))).ingress;
  const told = { processInstanceId: "incident-instance", deploymentId: 4, messageId: "M", refused: 2, firstEpochMs: 1_000, lastEpochMs: 5_000, answeredEpochMs: null };
  assert.deepEqual([unansweredSinceEpochMs, unansweredMessages], [500, [told, { ...told, processInstanceId: null, messageId: null, answeredEpochMs: 6_000 }]]);
  const silent = new Error("no Worker answers");
  assert.deepEqual(await asking(() => Promise.reject(silent)), { parts: [], more: false, ingress: { known: false, stands: [], waiting: null, cutSignals: [], failedSignals: [], unansweredMessages: [], unansweredSinceEpochMs: null } });
  assert.deepEqual(reported, [silent]);
});

/** The members of `processes` as an object that can be spread. */
function answeringAs(processes: EngineHost["processes"]): EngineHost["processes"] {
  return {
    start: (request) => processes.start(request), command: (...given) => processes.command(...given), deliver: (...given) => processes.deliver(...given),
    release: (...given) => processes.release(...given), observation: (id) => processes.observation(id),
    taskObservation: (...given) => processes.taskObservation(...given), hostView: (id) => processes.hostView(id),
    publication: (...given) => processes.publication(...given), describe: (id) => processes.describe(id), failing: (taskQueue) => processes.failing(taskQueue), instancesSince: (...given) => processes.instancesSince(...given), endedSince: (...given) => processes.endedSince(...given), startVerdict: (workflowId) => processes.startVerdict(workflowId), retentionMs: () => processes.retentionMs(),
  };
}

test("a step no Worker has taken for five minutes is told beside the incidents, and not having learned it takes nothing from them", async (t) => {
  const host = await begun();
  const { processes } = host;
  const now = Date.now();
  const ends = (await processes.hostView(workflowId)).view?.openWaits[0]?.ends;
  assert.ok(ends?.by === "host" && ends.input === "effectResult");
  const handler = { protocol: ends.effect.protocol, operation: ends.effect.operation };
  const described = await processes.describe(workflowId);
  assert.ok(described !== null);
  const step: PendingStep = { id: "1", activity: "executeEffect", taskQueue: JSON.stringify(["bpmn-lean-effect", described.taskQueue, handler.protocol, handler.operation]),
    stand: PendingStand.Waiting, attempt: 1, scheduledAtMs: now - untakenAfterMs, notBegun: false, unanswered: false, lost: false };
  /** The reading while the server's descriptions tell `answers`, one after the other; `null` in their place is a failure. */
  const observed = async (...answers: readonly (Partial<ProcessDescription> | null)[]) => {
    const left = [...answers];
    const answering = { describe: async () => {
      const next = left.shift();
      if (next === null || next === undefined) throw new Error("the server is gone");
      return { ...described, ...next };
    }, observation: (id: string) => processes.observation(id), hostView: (id: string) => processes.hostView(id) } as unknown as EngineHost["processes"];
    const result = await observeEngineProcessIncidents({ host: { ...host, processes: answering }, locator, hostingProcessInstanceId: "incident-instance" }, now);
    assert.ok(result.status === EngineIncidentObservationStatus.Observed);
    assert.deepEqual([result.incidents, result.holds, left], [[], [], []]);
    return result.untaken;
  };
  const untaken = [{ handler, reason: EngineUntakenReason.NotTaken, steps: 1, sinceMs: now - untakenAfterMs, elements: [{ elementId: "ServiceTask_Record", calledProcessId: null }], among: false }];
  assert.deepEqual(await observed({ pending: [step] }, { pending: [step] }), { known: true, untaken });
  assert.deepEqual(await observed({ pending: [{ ...step, scheduledAtMs: now }] }), { known: true, untaken: [] });
  assert.deepEqual(await observed({ pending: [step] }, { chain: ChainState.Ended }), { known: true, untaken: [] });
  assert.deepEqual(await observed({ pending: [step] }, null), { known: false, untaken: [] });
  assert.deepEqual(await observed({ pending: null }), { known: false, untaken: [] });

  // The engine client has no deadline of its own, so a second answer that never comes would cost the whole reading.
  t.mock.timers.enable({ apis: ["setTimeout"] });
  let asked = 0;
  let silent = (): void => undefined;
  const secondAsked = new Promise<void>((resolve) => { silent = resolve; });
  const hanging = { describe: () => {
    asked += 1;
    if (asked === 1) return Promise.resolve({ ...described, pending: [step] });
    silent();
    return new Promise(() => undefined);
  }, observation: (id: string) => processes.observation(id),
  hostView: async (id: string) => ({ ...await processes.hostView(id), slots: { waiting: 5, givenBack: [] } }) } as unknown as EngineHost["processes"];
  const reading = observeEngineProcessIncidents({ host: { ...host, processes: hanging }, locator, hostingProcessInstanceId: "incident-instance" }, now);
  await secondAsked;
  await new Promise(setImmediate);
  t.mock.timers.tick(2_000);
  const result = await Promise.race([reading, new Promise((resolve) => { setImmediate(() => { setImmediate(() => { resolve("still waiting"); }); }); })]);
  assert.deepEqual(result, { status: EngineIncidentObservationStatus.Observed, incidents: [], holds: [], untaken: { known: false, untaken: [] }, waitingForSlot: 5 });
});

test("the steps that wait are told beside the incidents once they are a minute late", async () => {
  const host = await begun();
  const { processes } = host;
  // No host of this process lets a step wait, so the answer of one that does stands in.
  const step = (elementId: string, dueMs: number) => ({ cause: EngineWaitingCause.Calls, occurrence: { ...occurrence, elementId }, dueMs }) as const;
  const waitingSteps = { steps: [step("Remind", 1_000), step("Close", 100_000)], moreSteps: 2, awaitedCalls: [occurrence], moreAwaitedCalls: 0 } as const;
  const telling = { ...answeringAs(processes), hostView: async (id: string) => ({ ...await processes.hostView(id), waitingSteps }) };
  const told = async (nowEpochMs: number) => {
    const observed = await observeEngineProcessIncidents({ host: { ...host, processes: telling }, locator, hostingProcessInstanceId: "incident-instance" }, nowEpochMs);
    assert.ok(observed.status === EngineIncidentObservationStatus.Observed);
    return observed.waitingSteps;
  };
  assert.deepEqual(await told(160_000), waitingSteps);
  // The host sorts by date, so where a listed step is too young, so is every step beyond the list.
  assert.deepEqual(await told(159_999), { ...waitingSteps, steps: [waitingSteps.steps[0]], moreSteps: 0 });
  assert.equal(await told(60_999), undefined);
});

test("Cancel ends the process when the profile lets an incident cancel it, and sent again is told so", async () => {
  const host = await failed();
  const cancel = (commandId: string) => submitEngineIncidentOperation({
    host, locator, hostingProcessInstanceId: "incident-instance",
    operation: { kind: EngineIncidentOperationKind.CancelIncidentProcess, commandId, incident: { occurrence, generation: 1 } },
  }, Infinity);
  const committed = { kind: "semantic", commandId: "cancel-1", outcome: "committed", code: null };
  assert.deepEqual(await cancel("cancel-1"), committed);
  assert.deepEqual(await observeEngineProcessIncidents({ host, locator, hostingProcessInstanceId: "incident-instance" }),
    { status: EngineIncidentObservationStatus.Closed });
  assert.deepEqual(await cancel("cancel-1"), committed);
  assert.deepEqual(await cancel("cancel-2"),
    { kind: "processClosed", commandId: "cancel-2", receipt: { processInstanceId: "incident-instance", status: "cancelled" } });
});

const cancelInstance = (host: EngineHost, commandId: string, hostingProcessInstanceId = "incident-instance", sendBeforeEpochMs = Infinity) =>
  cancelEngineProcess({ host, locator, hostingProcessInstanceId, commandId }, sendBeforeEpochMs);

test("a running instance is cancelled without an incident, once: sent again it is told the commit, and another finds it closed", async () => {
  const host = await begun();
  const committed = { kind: "semantic", commandId: "cancel-1", outcome: "committed", code: null };
  assert.deepEqual(await cancelInstance(host, "cancel-1"), committed);
  assert.deepEqual(await cancelInstance(host, "cancel-1"), committed);
  assert.deepEqual(await cancelInstance(host, "cancel-2"),
    { kind: "processClosed", commandId: "cancel-2", receipt: { processInstanceId: "incident-instance", status: "cancelled" } });
});

test("a halted instance is closed to every operation, and its last status stays running", async (t) => {
  // An instance that waits for a Message registers with its population, which has room for none.
  const room: { registrations: number } = populationCapacity;
  t.mock.property(room, "registrations", 0);
  const host = await begun(new TextEncoder().encode(new TextDecoder().decode(effectProcess)
    .replace("<bpmn:process ", '<bpmn:message id="Message_1" name="Paid"/><bpmn:process ')
    .replace("</bpmn:process>", `<bpmn:receiveTask id="Receive" messageRef="Message_1"/>
      <bpmn:sequenceFlow id="Flow_StartToReceive" sourceRef="StartEvent_1" targetRef="Receive"/>
      <bpmn:sequenceFlow id="Flow_ReceiveToEnd" sourceRef="Receive" targetRef="EndEvent_1"/></bpmn:process>`)));
  const { halt, view, firstRunId } = await host.processes.hostView(workflowId);
  assert.deepEqual([halt?.code, view?.status], ["host.population.registrationCapacity", "running"]);
  const closed = (commandId: string) => ({ kind: "processClosed", commandId, receipt: { processInstanceId: "incident-instance", status: "running" } });
  assert.deepEqual(await cancelInstance(host, "cancel"), closed("cancel"));
  for (const kind of [EngineIncidentOperationKind.RetryIncident, EngineIncidentOperationKind.CancelIncidentProcess]) {
    assert.deepEqual(await submitEngineIncidentOperation({ host, locator, hostingProcessInstanceId: "incident-instance",
      operation: { kind, commandId: kind, incident: { occurrence, generation: 1 } } }, Infinity), closed(kind));
  }
  assert.deepEqual(await releaseEngineHold({ host, locator, hostingProcessInstanceId: "incident-instance", commandId: "release",
    hold: { life: firstRunId, number: 1, occurrence } }, Infinity), closed("release"));
});

test("a cancellation finds an instance that ended by itself completed, and sends nothing to an address of another or of none", async () => {
  const ended = await begun();
  assert.equal((await ended.processes.arrive(workflowId, { kind: "effectResult", commandId: "answer", occurrence, outcome: { kind: "success", outputs: [] } })).outcome, "committed");
  assert.deepEqual(await cancelInstance(ended, "cancel"),
    { kind: "processClosed", commandId: "cancel", receipt: { processInstanceId: "incident-instance", status: "completed" } });
  const running = await begun();
  const before = await running.processes.hostView(workflowId);
  assert.deepEqual(await cancelInstance(running, "cancel", "another"), { kind: "processUnknown", commandId: "cancel", processInstanceId: "another" });
  assert.deepEqual(await running.processes.hostView(workflowId), before);
  assert.deepEqual(await cancelInstance(testHost(), "cancel"), { kind: "processUnknown", commandId: "cancel", processInstanceId: "incident-instance" });
});

test("a cancellation's lost answer is thrown, a chain without room is not taken, and its caller's time limit is told", async () => {
  const host = await begun();
  const sent: unknown[] = [];
  const at = (answer: () => Promise<unknown>): EngineHost => ({ ...host, processes: { ...host.processes,
    command: (...given: readonly unknown[]) => { sent.push(given.at(-1)); return answer(); } } as unknown as EngineHost["processes"] });
  await assert.rejects(cancelInstance(at(() => Promise.reject(new Error("connection refused"))), "c"), /connection refused/u);
  assert.deepEqual(await cancelInstance(at(() => Promise.reject(new NotTakenError("host.capacity.updatesInFlight"))), "c", "incident-instance", 5),
    { kind: "notTaken", commandId: "c", code: "host.capacity.updatesInFlight" });
  assert.deepEqual(await cancelInstance(at(() => Promise.resolve({ outcome: "rejected", code: "host.capacity.publicationBatch", revision: null })), "c"),
    { kind: "semantic", commandId: "c", outcome: "rejected", code: "host.capacity.publicationBatch" });
  assert.deepEqual(sent, [Infinity, 5, Infinity]);
});

/** An instance whose effect answered what the kernel cannot read, and its one held step. */
async function held() {
  const host = await begun();
  const answers = (outcome: unknown) => host.processes.arrive(workflowId, { kind: "effectResult", commandId: "answer", occurrence, outcome } as never);
  assert.equal((await answers({ kind: "success", outputs: "no list" })).outcome, "held");
  const observed = await observeEngineProcessIncidents({ host, locator, hostingProcessInstanceId: "incident-instance" });
  if (observed.status !== EngineIncidentObservationStatus.Observed) throw new Error(observed.status);
  const [step, ...others] = observed.holds;
  assert.deepEqual([observed.incidents, others], [[], []]);
  const release = (hold: EngineHoldId, commandId = "release", at: EngineHost = host, hostingProcessInstanceId = "incident-instance", sendBeforeEpochMs = Infinity) =>
    releaseEngineHold({ host: at, locator, hostingProcessInstanceId, commandId, hold }, sendBeforeEpochMs);
  return { host, step: step!, release, answers };
}

test("a step whose answer the kernel cannot read shows as held, and its release permits one more attempt, once", async () => {
  const { host, step, release, answers } = await held();
  const { firstRunId, revision } = await host.processes.hostView(workflowId);
  assert.deepEqual([step.id, step.reason, step.received], [{ life: firstRunId, number: 1, occurrence }, "answerUnreadable", "answer"]);
  const receipt = { kind: "released", commandId: "release", revision };
  assert.deepEqual(await release(step.id), receipt);
  assert.deepEqual(await observeEngineProcessIncidents({ host, locator, hostingProcessInstanceId: "incident-instance" }),
    { status: EngineIncidentObservationStatus.Observed, incidents: [], holds: [], untaken: { known: true, untaken: [] }, waitingForSlot: 0 });
  assert.deepEqual([await release(step.id), await release(step.id, "another")], [receipt, { kind: "over", commandId: "another" }]);
  assert.equal((await answers({ kind: "success", outputs: [] })).outcome, "committed");
  assert.deepEqual([await release(step.id), await release(step.id, "late")],
    [receipt, { kind: "processClosed", commandId: "late", receipt: { processInstanceId: "incident-instance", status: "completed" } }]);
});

test("a cancellation ends an instance with a held step, whose release then finds it closed", async () => {
  const { host, step, release } = await held();
  assert.deepEqual(await cancelInstance(host, "cancel"), { kind: "semantic", commandId: "cancel", outcome: "committed", code: null });
  assert.deepEqual(await observeEngineProcessIncidents({ host, locator, hostingProcessInstanceId: "incident-instance" }), { status: EngineIncidentObservationStatus.Closed });
  assert.deepEqual(await release(step.id),
    { kind: "processClosed", commandId: "release", receipt: { processInstanceId: "incident-instance", status: "cancelled" } });
});

test("a release that names another life, number or step is over, and one of another instance is sent to nobody", async () => {
  const { host, step, release } = await held();
  for (const wrong of [{ life: "another" }, { number: 2 }, { occurrence: { ...occurrence, activation: 2 } }]) {
    assert.deepEqual(await release({ ...step.id, ...wrong }), { kind: "over", commandId: "release" });
  }
  const sent: unknown[] = [];
  const processes = { ...host.processes, release: async (...given: unknown[]) => { sent.push(given); return { kind: "over", commandId: "release" }; } } as unknown as EngineHost["processes"];
  assert.deepEqual(await release(step.id, "r", { ...host, processes }, "another"), { kind: "processUnknown", commandId: "r", processInstanceId: "another" });
  for (const number of [0, 1.5]) await assert.rejects(release({ ...step.id, number }, "r", { ...host, processes }), RangeError);
  assert.deepEqual(sent, []);
  await release(step.id, "r", { ...host, processes }, "incident-instance", 5);
  assert.deepEqual(sent, [[workflowId, { ...step.id, commandId: "r" }, 5]], "the time its caller waits is told");
  assert.equal((await host.processes.hostView(workflowId)).holds.length, 1);
});

test("a release's lost answer is thrown, a chain without room is not taken, and any other refusal is told as one", async () => {
  const { host, step, release } = await held();
  const at = (answer: () => Promise<unknown>): EngineHost => ({ ...host, processes: { ...host.processes, release: answer } as unknown as EngineHost["processes"] });
  await assert.rejects(release(step.id, "r", at(() => Promise.reject(new Error("connection refused")))), /connection refused/u);
  assert.deepEqual(await release(step.id, "r", at(() => Promise.reject(new NotTakenError("host.capacity.updatesInFlight")))),
    { kind: "notTaken", commandId: "r", code: "host.capacity.updatesInFlight" });
  assert.deepEqual(await release(step.id, "r", at(() => Promise.resolve({ kind: "refused", code: "workflow-unknown" }))),
    { kind: "processUnknown", commandId: "r", processInstanceId: "incident-instance" });
  assert.deepEqual(await release(step.id, "r", at(() => Promise.resolve({ kind: "refused", code: "host.capacity.stimulus" }))),
    { kind: "refused", commandId: "r", code: "host.capacity.stimulus" });
});

test("no code that the host refuses a start or a step with is told as a step that failed by chance", async () => {
  const host = await begun();
  const reasonOf = async (code: string) => {
    const standing: EngineHost["population"]["standing"] = async () => ({ stands: [], waiting: null, unanswered: { sinceMs: null, messages: [] }, notices: { cut: [], failed: [
      { deploymentId: 1, elementId: "Begin", code, count: 1, firstMs: 1, lastMs: 1, senderId: "S", receiver: { kind: "start", processId: "Order" } }] } });
    const { engine } = await failingEngineInstances({ ...host, population: Object.assign(Object.create(host.population) as EngineHost["population"], { standing }) });
    return engine.ingress.failedSignals[0]?.reason;
  };
  const byChance: string[] = [];
  for (const code of [...startRefusalCodes, ...Object.values(CapacityBound).map(capacityCode)]) {
    if (await reasonOf(code) === EngineSignalFailureReason.StepFailed) byChance.push(code);
  }
  // A handler that no Worker can register is a step that the engine cannot carry out, as the reason says. None of the others
  // reaches a receiver: they refuse a deployment, whoever threw the Signal, an effect's result or a caller's request.
  assert.deepEqual(byChance.toSorted(), ["handlerKey", "program", "elementIdentifier", "commandIdentifier", "start", "stimulus", "effectResult", "updatesInFlight"]
    .map((bound) => `host.capacity.${bound}`).toSorted());
});
