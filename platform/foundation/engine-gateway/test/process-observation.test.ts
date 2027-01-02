/** Incident operations and publication pages through the gateway's serialized locators and Product 2 stimuli. */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  BpmnEngineGateway,
  BpmnProcessExecutionPublicationGateway,
  BpmnProcessFlowNodeOccurrenceGateway,
  BpmnProcessOperationsGateway,
  BpmnProcessWorkGateway,
  BpmnDefinitionCorrelatedMessageGateway,
  DefinitionCorrelatedMessageCapabilityStatus,
  DefinitionCorrelatedMessagePublicationStatus,
  DefinitionCompilationStatus,
  DefinitionStartStatus,
  ProcessIncidentObservationStatus,
  createBpmnEngineGatewayRuntime,
} from "@bpmn-lean/platform-engine-gateway";
import {
  DefinitionCorrelatedMessageResolutionKind,
  DefinitionCorrelatedMessageSemanticOutcomeKind,
  decodeFlowNodeOccurrencePublicationResult,
  decodeHeldSteps,
  decodeUntakenStepsReading, decodeWaitingStepsReading,
  decodePublicEffectIncident,
  decodePublicWorkTaskId,
  withoutPerson,
} from "@bpmn-lean/platform-contracts";
import { engineInstanceTooLargeCode, engineProcessLocatorForCanonicalProcess } from "@bpmn-lean/engine-api";
import type { MemoryEngineHost } from "@bpmn-lean/engine-api/testing";
import { sendingOnce } from "@bpmn-lean/platform-engine-gateway/testing";

import {
  register,
  correlationProfile,
  incidentProfile,
  limits,
  profileRelations,
  scenarioBytes,
  sha256,
  standardProfile,
  testContext,
  testHost,
} from "./support.ts";

/**
 * The `service-task-effect` probe's process without its `camunda:asyncBefore`, which the incident operations do not read:
 * under the incident profile's default `orderInvariant` schedule admission refuses an effect host's mark no job stands
 * for (`job.asynchronous.effectHost`, OD-1).
 */
async function unmarkedEffectProbe(): Promise<Uint8Array> {
  const text = new TextDecoder().decode(await scenarioBytes("service-task-effect/process.bpmn"));
  const mark = /\s+camunda:asyncBefore="true"/gu;
  assert.equal(text.match(mark)?.length, 1);
  return new TextEncoder().encode(text.replace(mark, ""));
}

/** Fails the probe's effect once, which opens its incident: this catalog's incident profile selects no job retries. */
async function failEffect(host: MemoryEngineHost, workflowId: string, processInstanceId: string): Promise<void> {
  const failure = await host.processes.arrive(workflowId, {
    kind: "effectResult", commandId: "fail", outcome: { kind: "technicalFailure" },
    occurrence: { processInstanceId, elementId: "ServiceTask_Record", activation: 1 },
  });
  assert.equal(failure.outcome, "committed");
}

async function start(host: MemoryEngineHost, path: string | Uint8Array, processId: string, profile: string,
  processInstanceId: string) {
  const bytes = typeof path === "string" ? await scenarioBytes(path) : path;
  const sourceSha256 = await sha256(bytes);
  const gateway = new BpmnEngineGateway({ ...limits, host, profileRelations });
  const version = { bytes, resources: [], sourceId: "s", expectedSha256: sourceSha256, semanticProfile: profile, expectedProcessId: processId, version: 2 };
  await register(gateway, version);
  const started = await gateway.startDefinitionVersion({ ...version, processInstanceId, initialVariables: [] });
  assert.equal(started.status, DefinitionStartStatus.Started);
  return { sourceSha256, locator: new BpmnProcessWorkGateway(host).canonicalLocator(processInstanceId) };
}

test("a technical failure shows as an incident that a Retry stimulus resolves", async () => {
  const host = testHost();
  const processInstanceId = "incident-instance";
  const { locator } = await start(host, await unmarkedEffectProbe(), "Process_ServiceTaskEffectProbe",
    incidentProfile, processInstanceId);
  const effectId = { processInstanceId, elementId: "ServiceTask_Record", activation: 1 };
  await failEffect(host, decodeURIComponent(locator.slice("bpmn-process:".length)), processInstanceId);
  const operations = new BpmnProcessOperationsGateway(host);
  const observed = await operations.observeIncidents({ locator, hostingProcessInstanceId: processInstanceId });
  assert.equal(observed.status, ProcessIncidentObservationStatus.Observed);
  if (observed.status !== ProcessIncidentObservationStatus.Observed) return;
  const incidentId = { effectId, generation: 1 };
  assert.equal(observed.incidents.length, 1);
  assert.equal(observed.incidents[0]?.incident.kind, "effectExecutionFailed");
  assert.deepEqual(observed.incidents[0]?.incident.id, incidentId);
  assert.deepEqual(observed.incidents[0]?.interactions[0], { kind: "retryIncident", incidentId });
  const retried = await operations.submitIncidentOperation({
    locator, hostingProcessInstanceId: processInstanceId,
    stimulus: { kind: "retryIncident", commandId: "retry-1", incidentId: { effectId, generation: 1 } },
  }, Infinity);
  assert.deepEqual(retried, { kind: "semantic", commandId: "retry-1", outcome: "committed", code: null });
});

test("a step whose answer the engine could not read shows as held beside no incident, and is released once", async () => {
  const host = testHost();
  const processInstanceId = "held-instance";
  const { locator } = await start(host, await unmarkedEffectProbe(), "Process_ServiceTaskEffectProbe", incidentProfile, processInstanceId);
  const occurrence = { processInstanceId, elementId: "ServiceTask_Record", activation: 1 };
  await host.processes.arrive(decodeURIComponent(locator.slice("bpmn-process:".length)), {
    kind: "effectResult", commandId: "unreadable", outcome: { kind: "secret of the handler" }, occurrence,
  });
  const operations = new BpmnProcessOperationsGateway(host);
  const at = { locator, hostingProcessInstanceId: processInstanceId };
  const observed = await operations.observeIncidents(at);
  assert.ok(observed.status === ProcessIncidentObservationStatus.Observed);
  assert.deepEqual([observed.incidents, observed.unsupportedIncidents], [[], []]);
  const [held, ...others] = observed.heldSteps;
  assert.ok(held !== undefined && others.length === 0);
  assert.deepEqual({ ...held, heldAt: null, id: { ...held.id, life: null } },
    { id: { life: null, number: 1, occurrence }, heldAt: null, reason: "answerUnreadable", received: "answer" });
  assert.equal(JSON.stringify(observed.heldSteps), JSON.stringify(decodeHeldSteps(observed.heldSteps)));

  const release = async (commandId: string) => await operations.releaseHeldStep({ ...at, commandId, heldStepId: held.id }, Infinity);
  const released = await release("allow-1");
  assert.deepEqual([released.kind, "commandId" in released && released.commandId], ["released", "allow-1"]);
  const after = await operations.observeIncidents(at);
  assert.deepEqual(after, { status: "observed", incidents: [], unsupportedIncidents: [], heldSteps: [], untakenSteps: { known: true, untaken: [] } });
  assert.deepEqual(await release("allow-1"), released, "a repeat of the release is answered as the first");
  assert.deepEqual(await release("allow-2"), { kind: "over", commandId: "allow-2" });
});

test("a step no Worker has taken is handed over by the handler it waits for, in the contract's words", async () => {
  const host = testHost();
  const processInstanceId = "untaken-instance";
  const { locator } = await start(host, await unmarkedEffectProbe(), "Process_ServiceTaskEffectProbe", incidentProfile, processInstanceId);
  const workflowId = decodeURIComponent(locator.slice("bpmn-process:".length));
  const [described, { view }] = [await host.processes.describe(workflowId), await host.processes.hostView(workflowId)];
  const ends = view?.openWaits[0]?.ends;
  assert.ok(described !== null && ends?.by === "host" && ends.input === "effectResult");
  const { protocol, operation } = ends.effect;
  const scheduledAtMs = Date.now() - 600_000;
  const step = { id: "1", activity: "executeEffect", taskQueue: JSON.stringify(["bpmn-lean-effect", described.taskQueue, protocol, operation]),
    stand: "waiting", attempt: 2, scheduledAtMs, unanswered: false, lost: false };
  let pending = [step];
  const answering = { ...host, processes: {
    describe: async () => ({ ...described, pending }),
    observation: (id: string) => host.processes.observation(id), hostView: (id: string) => host.processes.hostView(id),
  } } as unknown as MemoryEngineHost;
  const told = async () => {
    const observed = await new BpmnProcessOperationsGateway(answering).observeIncidents({ locator, hostingProcessInstanceId: processInstanceId });
    assert.ok(observed.status === ProcessIncidentObservationStatus.Observed);
    assert.deepEqual(decodeUntakenStepsReading(observed.untakenSteps), observed.untakenSteps);
    return observed.untakenSteps;
  };
  const line = { handler: { protocol, operation }, steps: 1, since: new Date(scheduledAtMs).toISOString(), elements: [{ elementId: "ServiceTask_Record", calledProcessId: null }], among: false };
  assert.deepEqual(await told(), { known: true, untaken: [{ ...line, reason: "nextAttemptNotTaken" }] });
  // The pauses before the sixth attempt are 31 seconds together.
  pending = [{ ...step, stand: "taken", attempt: 6, scheduledAtMs: scheduledAtMs + 31_000, unanswered: true }];
  assert.deepEqual(await told(), { known: true, untaken: [{ ...line, reason: "unanswered" }] }, "a service that does not answer");
  pending = [{ ...step, stand: "taken", attempt: 6, scheduledAtMs: scheduledAtMs + 31_000, lost: true }];
  assert.deepEqual(await told(), { known: true, untaken: [{ ...line, reason: "workerLost" }] }, "a Worker that was lost each time");
});

test("the steps that wait are handed over in the contract's words, and what cannot be worked up of them costs nothing else", async () => {
  const host = testHost();
  const processInstanceId = "waiting-instance";
  const { locator } = await start(host, await unmarkedEffectProbe(), "Process_ServiceTaskEffectProbe", incidentProfile, processInstanceId);
  const call = { processInstanceId, elementId: "ServiceTask_Record", activation: 1 };
  const due = { processInstanceId, elementId: "Remind", activation: 2, role: "job" } as const;
  // No host of this process lets a step wait, so the answer of one that does stands in.
  const waiting = (dueMs: number) => [
    { occurrence: due, dueMs, cause: "calls" }, { occurrence: call, dueMs, cause: "earlierDates", follows: due }, { occurrence: due, dueMs, cause: "earlierSignals" },
  ];
  const observedWith = async (dueMs: number, steps: object[] = waiting(dueMs)) => {
    const telling = { ...host, processes: {
      describe: (id: string) => host.processes.describe(id), observation: (id: string) => host.processes.observation(id),
      hostView: async (id: string) => ({ ...await host.processes.hostView(id), waitingSteps: { steps, moreSteps: 2, awaitedCalls: [call], moreAwaitedCalls: 3 } }),
    } } as unknown as MemoryEngineHost;
    const observed = await new BpmnProcessOperationsGateway(telling).observeIncidents({ locator, hostingProcessInstanceId: processInstanceId });
    assert.ok(observed.status === ProcessIncidentObservationStatus.Observed);
    return observed;
  };
  const observed = await observedWith(1_000);
  const at = "1970-01-01T00:00:01.000Z";
  assert.deepEqual(observed.waitingSteps, { steps: [
    { occurrence: due, dueAt: at, cause: "calls" }, { occurrence: call, dueAt: at, cause: "earlierDates", follows: due }, { occurrence: due, dueAt: at, cause: "earlierSignals" },
  ], moreSteps: 2, awaitedCalls: [call], moreAwaitedCalls: 3 });
  assert.deepEqual(decodeWaitingStepsReading(observed.waitingSteps), observed.waitingSteps);
  assert.equal(observed.stepsFailure, undefined);
  // A cause that a later engine knows and this platform does not.
  const later = await observedWith(1_000, [{ occurrence: due, dueMs: 1_000, cause: "somethingNew" }]);
  assert.deepEqual([later.waitingSteps, later.incidents, later.stepsFailure !== undefined], ["notKnown", observed.incidents, true]);
  // A date before any that a clock can name: one to come would be left out as not late.
  const unworkable = await observedWith(-Number.MAX_SAFE_INTEGER);
  assert.deepEqual([unworkable.waitingSteps, unworkable.incidents, unworkable.stepsFailure?.cause instanceof RangeError], ["notKnown", observed.incidents, true]);
});

test("a running instance is cancelled once, a repeat is answered as the first, and an ended one tells how it ended", async () => {
  const host = testHost();
  const processInstanceId = "healthy-instance";
  const { locator } = await start(host, "user-task-preserved-notation/process.bpmn", "Process_SequentialUserTask", standardProfile, processInstanceId);
  const operations = new BpmnProcessOperationsGateway(host);
  const cancel = async (commandId: string) =>
    await operations.cancelInstance({ locator, hostingProcessInstanceId: processInstanceId, commandId }, Infinity);
  const cancelled = await cancel("cancel-1");
  assert.deepEqual(cancelled, { kind: "semantic", commandId: "cancel-1", outcome: "committed", code: null });
  assert.deepEqual(await cancel("cancel-1"), cancelled);
  const late = await cancel("cancel-2");
  assert.equal(late.kind, "processClosed");
  assert.equal(late.kind === "processClosed" && late.receipt.status, "cancelled");
});

test("only the engine's own word that too much is open for one publication is told as too many open steps", async () => {
  const host = testHost();
  const refusing = (code: string) => ({ ...host, processes: {
    command: async () => ({ outcome: "rejected", code, revision: null }),
  } }) as unknown as MemoryEngineHost;
  const at = { locator: new BpmnProcessWorkGateway(host).canonicalLocator("I"), hostingProcessInstanceId: "I", commandId: "c" };
  assert.equal(engineInstanceTooLargeCode, "host.capacity.publicationBatch");
  assert.deepEqual(await new BpmnProcessOperationsGateway(refusing(engineInstanceTooLargeCode)).cancelInstance(at, Infinity),
    { kind: "tooManyOpenSteps", commandId: "c" });
  assert.deepEqual(await new BpmnProcessOperationsGateway(refusing("host.capacity.stimulus")).cancelInstance(at, Infinity),
    { kind: "semantic", commandId: "c", outcome: "rejected", code: "host.capacity.stimulus" });
});

test("a refused completion is told by a reason of the platform's own, and a code that names none is told as none", async () => {
  const host = testHost();
  const at = { locator: new BpmnProcessWorkGateway(host).canonicalLocator("I"), hostingProcessInstanceId: "I" };
  const stimulus = { kind: "completeUserTaskInstance", commandId: "c", taskId: { processInstanceId: "I", elementId: "T", activation: 1 }, submittedValues: [] } as const;
  for (const [code, reason] of [
    ["host.capacity.stimulus", "valueTooLarge"], ["host.capacity.state", "tooMuchData"], ["host.capacity.publicationBatch", "tooManySteps"], ["closure-bound", "tooManySteps"],
    ["host.capacity.continuation", "tooMuchData"], ["host.capacity.effectRequest", "tooMuchData"], ["host.capacity.scriptRequest", "tooMuchForScript"], ["host.capacity.handOff", "tooMuchData"], ["host.capacity.pendingTimers", "tooManyTimers"],
    ["correlation-key-unbound", "keyMissing"], ["correlation-key-empty", "keyEmpty"], ["correlation-key-type", "keyNotText"],
    ["host.capacity.handlerKey", null], ["exclusive-gateway-no-outgoing-flow", null],
  ] as const) {
    const refusing = { ...host, processes: { command: async () => ({ outcome: "unsupported", code, revision: null }) } } as unknown as MemoryEngineHost;
    assert.deepEqual(await new BpmnProcessWorkGateway(refusing).completeWork({ ...at, stimulus }, Infinity),
      { kind: "semantic", commandId: "c", outcome: "unsupported", reason }, code);
  }
});

test("a completion, an incident operation, a release and a cancellation hand the engine the moment from which nothing may be sent any more", async () => {
  const told: (number | undefined)[] = [];
  const host = testHost();
  const notSent = (sendBeforeEpochMs: number | undefined) => {
    told.push(sendBeforeEpochMs);
    return Promise.reject(new Error("not sent"));
  };
  const bounded = { ...host, processes: {
    command: (...[, , , sendBeforeEpochMs]: Parameters<typeof host.processes.command>) => notSent(sendBeforeEpochMs),
    release: (...[, , sendBeforeEpochMs]: Parameters<typeof host.processes.release>) => notSent(sendBeforeEpochMs),
  } } as unknown as MemoryEngineHost;
  const work = new BpmnProcessWorkGateway(bounded);
  const at = { locator: work.canonicalLocator("I"), hostingProcessInstanceId: "I" };
  const occurrence = { processInstanceId: "I", elementId: "E", activation: 1 };
  await assert.rejects(work.completeWork({ ...at,
    stimulus: { kind: "completeUserTaskInstance", commandId: "c", taskId: occurrence, submittedValues: [] } }, 750), /not sent/u);
  await assert.rejects(new BpmnProcessOperationsGateway(bounded).submitIncidentOperation({ ...at,
    stimulus: { kind: "retryIncident", commandId: "r", incidentId: { effectId: occurrence, generation: 1 } } }, 751), /not sent/u);
  await assert.rejects(new BpmnProcessOperationsGateway(bounded).releaseHeldStep({ ...at,
    commandId: "h", heldStepId: { life: "l", number: 1, occurrence } }, 752), /not sent/u);
  await assert.rejects(new BpmnProcessOperationsGateway(bounded).cancelInstance({ ...at, commandId: "x" }, 753), /not sent/u);
  assert.deepEqual(told, [750, 751, 752, 753]);
});

// Product 2 compares engine-observed identities with stored ones by their JSON text, so the gateway must hand them over
// in the contract decoders' form; the memory host, like the Temporal client, delivers paged Query answers with sorted keys.
test("observed task and incident identities arrive in the platform contract's decoded form", async () => {
  const host = testHost();
  const { locator: workLocator } = await start(host, "user-task-preserved-notation/process.bpmn",
    "Process_SequentialUserTask", standardProfile, "work-instance");
  const work = new BpmnProcessWorkGateway(host);
  const open = await work.observeOpenWork({ locator: workLocator, hostingProcessInstanceId: "work-instance" });
  assert.equal(open.status, "open");
  if (open.status !== "open") return;
  const task = open.openUserTasks[0];
  assert.ok(task !== undefined);
  assert.equal(JSON.stringify(task.id), JSON.stringify(decodePublicWorkTaskId(task.id, "task.id")));
  const detail = await work.readWorkDetail({
    locator: workLocator, hostingProcessInstanceId: "work-instance", taskId: task.id, inputVariableNames: [],
  });
  assert.equal(detail.status, "found");
  if (detail.status !== "found") return;
  assert.equal(JSON.stringify(detail.detail.task), JSON.stringify(task));

  const { locator } = await start(host, await unmarkedEffectProbe(), "Process_ServiceTaskEffectProbe",
    incidentProfile, "incident-instance");
  await failEffect(host, decodeURIComponent(locator.slice("bpmn-process:".length)), "incident-instance");
  const observed = await new BpmnProcessOperationsGateway(host)
    .observeIncidents({ locator, hostingProcessInstanceId: "incident-instance" });
  assert.equal(observed.status, ProcessIncidentObservationStatus.Observed);
  if (observed.status !== ProcessIncidentObservationStatus.Observed) return;
  const incident = observed.incidents[0]?.incident;
  assert.equal(JSON.stringify(incident), JSON.stringify(decodePublicEffectIncident(incident)));
  assert.equal(JSON.stringify(observed.incidents[0]?.interactions[0]),
    JSON.stringify({ kind: "retryIncident", incidentId: decodePublicEffectIncident(incident).id }));
});

test("execution and occurrence pages read from revision 0 under Product 2's publication identity", async () => {
  const host = testHost();
  const processInstanceId = "published";
  const processId = "Process_SequentialUserTask";
  const { sourceSha256, locator } = await start(host, "user-task-preserved-notation/process.bpmn", processId,
    standardProfile, processInstanceId);
  const definition = {
    ref: { definitionKey: processId, version: 2, sha256: sourceSha256 },
    profile: standardProfile,
    sourceOverlay: null,
  };
  const request = { locator, definition, processInstanceId, afterRevision: 0 };
  const execution = await new BpmnProcessExecutionPublicationGateway(host).observe(request);
  assert.equal(execution.kind, "available");
  if (execution.kind !== "available") return;
  assert.deepEqual(execution.page.definition, definition);
  assert.equal(execution.page.requestedAfterRevision, 0);
  assert.equal(execution.page.pageThroughRevision, execution.page.headRevision);
  assert.equal(execution.page.current?.revision, execution.page.headRevision);
  assert.equal(execution.page.current?.state.status, "running");
  const occurrences = await new BpmnProcessFlowNodeOccurrenceGateway(host).observe(request);
  assert.equal(occurrences.kind, "available");
  if (occurrences.kind !== "available") return;
  assert.deepEqual(occurrences.page.batches.map((batch) => batch.throughRevision),
    execution.page.batches.map((batch) => batch.throughRevision));
  // The engine's own page passes Product 2's strict decoder, so a producer field its consumer does not know fails here.
  assert.deepEqual(decodeFlowNodeOccurrencePublicationResult(occurrences, { definition, processInstanceId, afterRevision: 0 }),
    occurrences);
  assert.deepEqual(occurrences.page.batches[0]?.transitions[0]?.instances,
    [{ processInstanceId, definition: null, businessKey: null, caller: null }], "the start publishes the root instance's record");
  const pausing = { ...host, processes: { describe: (id: string) => host.processes.describe(id),
    publication: async () => ({ kind: "pending", paused: true }) } as unknown as MemoryEngineHost["processes"] };
  for (const gateway of [new BpmnProcessExecutionPublicationGateway(pausing), new BpmnProcessFlowNodeOccurrenceGateway(pausing)]) {
    assert.deepEqual(await gateway.observe(request), { kind: "unavailable", paused: true });
  }
  const otherProfile = await new BpmnProcessExecutionPublicationGateway(host).observe({
    ...request, definition: { ...definition, profile: incidentProfile } });
  assert.equal(otherProfile.kind, "integrityFailure");
  const otherVersion = await new BpmnProcessExecutionPublicationGateway(host).observe({
    ...request, definition: { ...definition, ref: { ...definition.ref, version: 1 } } });
  assert.equal(otherVersion.kind, "integrityFailure");
});

async function storedCorrelated(host: MemoryEngineHost) {
  const bytes = await scenarioBytes("message-key-correlation/process.bpmn");
  const gateway = new BpmnEngineGateway({ ...limits, host, profileRelations });
  const compiled = await gateway.compileDefinition({
    bytes, resources: [], sourceId: "s", semanticProfile: correlationProfile, expectedSha256: undefined });
  assert.equal(compiled.status, DefinitionCompilationStatus.Accepted);
  if (compiled.status !== DefinitionCompilationStatus.Accepted) throw new Error("not accepted");
  await register(gateway, { bytes, resources: [], sourceId: "s", expectedSha256: compiled.source.sha256, semanticProfile: correlationProfile,
    expectedProcessId: compiled.definition.processId, version: 1 });
  return {
    bytes,
    definition: {
      processId: compiled.definition.processId,
      version: 1,
      source: { id: "s", sha256: compiled.source.sha256, byteLength: compiled.source.byteLength },
      semanticProfile: correlationProfile,
      startCapabilities: compiled.startCapabilities,
    },
  };
}

const settlementChannel = {
  kind: "operationMessage",
  interfaceId: "Interface_ClearingHouse",
  interfaceOperationId: "Operation_ConfirmSettlement",
  messageId: "Message_SettlementConfirmed",
} as const;

test("a correlated Message is described from the definition and delivered to the one instance whose key matches", async () => {
  const host = testHost();
  const { bytes, definition } = await storedCorrelated(host);
  const gateway = new BpmnDefinitionCorrelatedMessageGateway(testContext(host));
  const described = await gateway.describe({ bytes, resources: [], definition });
  const message = { catches: [{ elementId: "MessageCatch_CorrelatedSettlement" }], channel: settlementChannel,
    correlationKeyId: "CorrelationKey_SettlementReference" } as const;
  assert.deepEqual(described, { status: DefinitionCorrelatedMessageCapabilityStatus.Available, messages: [message] });

  const started = await new BpmnEngineGateway({ ...limits, host, profileRelations }).startDefinitionVersion({
    bytes, resources: [], sourceId: "s", expectedSha256: definition.source.sha256, semanticProfile: correlationProfile,
    expectedProcessId: definition.processId, version: 1, processInstanceId: "settlement-a", initialVariables: [] });
  assert.equal(started.status, DefinitionStartStatus.Started);
  const workflowId = decodeURIComponent(engineProcessLocatorForCanonicalProcess(host.population.population, "settlement-a").slice("bpmn-process:".length));
  assert.equal((await host.processes.deliver(workflowId, {
    kind: "deliver", commandId: "initialize", trigger: { kind: "message", channel: settlementChannel },
    occurrence: { processInstanceId: "settlement-a", elementId: "MessageCatch_InitialSettlement", activation: 1 },
    payload: { kind: "string", value: "ref-1" },
  })).outcome, "committed");

  const publish = (commandId: string, value: string) =>
    gateway.publish({ bytes, resources: [], definition, message, commandId, payload: { kind: "string", value } });
  assert.deepEqual(await publish("message-1", "ref-1"), {
    status: DefinitionCorrelatedMessagePublicationStatus.Resolved,
    resolution: {
      kind: DefinitionCorrelatedMessageResolutionKind.Semantic,
      commandId: "message-1",
      ingressOrdinal: 1,
      outcome: { kind: DefinitionCorrelatedMessageSemanticOutcomeKind.Committed, target: { processInstanceId: "settlement-a" } },
    },
  });
  assert.deepEqual(await publish("message-2", "ref-1"), {
    status: DefinitionCorrelatedMessagePublicationStatus.Resolved,
    resolution: {
      kind: DefinitionCorrelatedMessageResolutionKind.Semantic,
      commandId: "message-2",
      ingressOrdinal: 2,
      outcome: { kind: DefinitionCorrelatedMessageSemanticOutcomeKind.RejectedNoMatch },
    },
  });
  assert.deepEqual(await publish("message-1", "ref-2"), { status: DefinitionCorrelatedMessagePublicationStatus.IdentityConflict });
  const drifted = await gateway.describe({ bytes, resources: [], definition: { ...definition, processId: "Other" } });
  assert.equal(drifted.status, DefinitionCorrelatedMessageCapabilityStatus.IntegrityFailure);
});

test("a deployment that serves no Messages answers correlated Messages as unavailable with its refusal code", async () => {
  const host = { ...testHost(), served: { timers: true, messages: false, effects: true, userTasks: true, calls: true } };
  const { bytes, definition } = await storedCorrelated(host);
  const gateway = new BpmnDefinitionCorrelatedMessageGateway(testContext(host));
  const described = await gateway.describe({ bytes, resources: [], definition });
  assert.equal(described.status === DefinitionCorrelatedMessageCapabilityStatus.Unavailable && described.code, "host.messages");
  const published = await gateway.publish({
    bytes, resources: [], definition, commandId: "message-1", payload: { kind: "string", value: "ref-1" },
    message: { catches: [{ elementId: "MessageCatch_CorrelatedSettlement" }], channel: settlementChannel,
      correlationKeyId: "CorrelationKey_SettlementReference" },
  });
  assert.equal(published.status === DefinitionCorrelatedMessagePublicationStatus.Unavailable && published.code, "host.messages");
});

test("a runtime whose engine host cannot be reached answers unavailable and tells its owner why", async () => {
  const told: unknown[] = [];
  const runtime = createBpmnEngineGatewayRuntime({
    inPersonsTime: withoutPerson,
    ...limits, profileRelations,
    servedRequirements: { timers: true, messages: true, effects: true, userTasks: true, calls: true },
    temporalAddress: "127.0.0.1:1", temporalTls: null, temporalNamespace: "default", temporalTaskQueue: "unreachable", temporalConnectTimeoutMs: 100,
    reportFailure: (error) => { told.push(error); },
    reportRefusedCompletion: () => undefined,
  });
  try {
    const observed = await sendingOnce(() => runtime.processOperations.observeIncidents({
      locator: runtime.processWork.canonicalLocator("I"), hostingProcessInstanceId: "I",
    }));
    assert.equal(observed.status, ProcessIncidentObservationStatus.Unavailable);
    assert.equal(told.length, 1);
    assert.ok(told[0] instanceof Error);
  } finally {
    await runtime.close();
  }
});
