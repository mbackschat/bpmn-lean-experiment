/**
 * Hosted witnesses of the generic Temporal host (W0.3b), run in hosted CI only: start, command, delivery, timer and
 * effect once each on durable scheduling, the jobs of asynchronous continuations, a Continue-As-New handoff, a Script's committed result reused by a
 * replacement Worker (PC-AUTO-06), replay determinism of every captured history, and the scenario runner on external
 * scheduling against the TypeScript kernel's own canonical result.
 *
 * Programs are read from the retained scenarios' BPMN by `bpmn-source` at test time, so they follow the kernel IL as
 * it changes. The scenario models' timers are due at logical 1000 ms, which the local server reaches in real time.
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { readFile } from "node:fs/promises";
import { fileURLToPath } from "node:url";
import { after, before, test } from "node:test";

import { assembleProgram, kernelProfileOptions, readKernelProgram, type KernelJson } from "@bpmn-lean/bpmn-source";
import { decodeProgram, runScenario as runKernelScenario, startedInstanceId, timerInstanceId } from "@bpmn-lean/kernel";
import { admit } from "@bpmn-lean/kernel/admission";
import { Context } from "@temporalio/activity";
import { ApplicationFailure, QueryNotRegisteredError, ServiceError, WorkflowNotFoundError, WorkflowUpdateFailedError, WorkflowUpdateStage, isGrpcServiceError, type WorkflowHandle } from "@temporalio/client";
import { MockActivityEnvironment, type TestWorkflowEnvironment } from "@temporalio/testing";
import { NativeConnection, Worker } from "@temporalio/worker";

import {
  PageKind,
  PopulationClient,
  ProcessClient,
  ResultKind,
  ScheduleClient,
  Scheduling,
  inputUpdateId,
  processInstanceWorkflowId,
  type HostConfig,
  type HostSnapshot,
  type JsonValue,
} from "@bpmn-lean/temporal-host/client";
import { ScheduleCreation, SchedulePhase, assessSchedule, timerFiringWorkflowId, timerFiringWorkflowType, type CommandAnswer, type StoredSchedule } from "@bpmn-lean/temporal-host/host";
import { chainHistories, createCachedLocalEnvironment, replayClosedRuns, runScenario } from "@bpmn-lean/temporal-host/testing";
import { EffectResultKind, createHostActivities, createHostWorker, loadWorkflowBundle, replayHistory, type HandlerRequest, type HostWorker } from "@bpmn-lean/temporal-host/worker";

import { boundarySequence, startedBy, wireProgram } from "./fixtures/boundary-sequence.ts";
import { completeTask, instanceId, scenarioProgram } from "./fixtures/capacity-journey.ts";
import * as closing from "./fixtures/closed-receiver.ts";
import { effectOf, firesAt } from "./fixtures/host-views.ts";
import { hasUserTask, probe, servedBy, until } from "./fixtures/live-instance.ts";
import { asyncAfter, asyncBefore, failingJob, flows, model, retryBeside, service, timer, user } from "./fixtures/service-tasks.ts";
import { firstDisagreement } from "./large-values.ts";
import { createdPopulation } from "./fixtures/created-population.ts";

const { createPopulationActivities } = await import(new URL("../dist/population-activities.js", import.meta.url).href) as
  typeof import("../src/population-activities.ts");
const { ChainState } = await import(new URL("../dist/process-port.js", import.meta.url).href) as
  typeof import("../src/process-port.ts");
const { deliveryUpdateId, deploymentWorkflowId } = await import(new URL("../dist/population-address.js", import.meta.url).href) as
  typeof import("../src/population-address.ts");
const { deliverUpdate, emitSettledSignal, emitWakeUpdate, populationDeliverUpdate, settleUpdate } = await import(new URL("../dist/protocol.js", import.meta.url).href) as typeof import("../src/protocol.ts");

const { EngineWorker } = await import(new URL("../dist/engine-worker.js", import.meta.url).href) as typeof import("../src/engine-worker.ts");
const { handlerQueue, waitingQueue } = await import(new URL("../dist/handler-queue.js", import.meta.url).href) as typeof import("../src/handler-queue.ts");
const { openWorker } = await import(new URL("../dist/sdk-worker.js", import.meta.url).href) as typeof import("../src/sdk-worker.ts");
const { openWorkers } = await import(new URL("../dist/worker-group.js", import.meta.url).href) as typeof import("../src/worker-group.ts");
const { populationPort } = await import(new URL("../dist/population-port.js", import.meta.url).href) as typeof import("../src/population-port.ts");

const projectRoot = new URL("../../../", import.meta.url);
const taskQueue = "bpmn-lean-temporal-host-test";
/** gRPC's FAILED_PRECONDITION. */
const failedPrecondition = 9;
/** Whether the server refused a Query, saying `details`, by which the host knows a closed Run that never answers one (`deployment-read.ts`). */
const refusedQuery = (error: unknown, details: string): boolean =>
  error instanceof ServiceError && isGrpcServiceError(error.cause) && error.cause.code === failedPrecondition && error.cause.details === details;
/** `temporal.api.enums.v1.WorkflowTaskFailedCause`, what a Worker reports whose code does not replay a history. */
const nonDeterministicError = 24;
/** `temporal.api.enums.v1.TaskQueueType`. */
const workflowTasks = 1;
const activityTasks = 2;

/** JSON serialization erases what a wire value cannot carry, as every Temporal payload does. */
const wire = (value: unknown): JsonValue => JSON.parse(JSON.stringify(value)) as JsonValue;

type ScenarioDocument = Readonly<{
  profile: string;
  bpmn: Readonly<{ id: string; sha256: string; relativePath: string; sourceOverlay: null }>;
  stimuli: ReadonlyArray<JsonValue>;
}>;

async function readJson<T>(relativePath: string): Promise<T> {
  return JSON.parse(await readFile(new URL(relativePath, projectRoot), "utf8")) as T;
}

async function profileOptions(profileId: string) {
  const profile = await readJson<Readonly<{ bpmn?: Readonly<{ relationships?: ReadonlyArray<string> }> }>>(
    `profiles/${profileId}/profile.json`);
  return kernelProfileOptions(profile.bpmn?.relationships ?? []);
}

async function programOf(profileId: string, bpmn: ScenarioDocument["bpmn"]): Promise<JsonValue> {
  const read = await readKernelProgram({
    bytes: await readFile(new URL(bpmn.relativePath, projectRoot)),
    expectedSha256: bpmn.sha256,
    overlay: null,
    profile: profileId,
    limits: { maxBytes: 1024 * 1024 },
  }, await profileOptions(profileId));
  if (read.kind === "refused") throw new Error(`${bpmn.relativePath}: kernel reader refused ${read.code}`);
  return wire(read.program);
}

async function retainedCase(relativePath: string): Promise<Readonly<{ program: JsonValue; scenario: ScenarioDocument }>> {
  const scenario = await readJson<ScenarioDocument>(relativePath);
  return { program: await programOf(scenario.profile, scenario.bpmn), scenario };
}

function stimulus(scenario: ScenarioDocument, index: number): JsonValue {
  const found = scenario.stimuli[index];
  if (found === undefined) throw new Error(`scenario has no stimulus ${String(index)}`);
  return found;
}

function durable(scenario: ScenarioDocument, historyEventBudget: number | null = null): HostConfig {
  return {
    scheduling: Scheduling.Durable,
    historyEventBudget,
  };
}

let environment: TestWorkflowEnvironment;
let worker: HostWorker;
let running: Promise<void>;
let client: ProcessClient;
const effectRequests: HandlerRequest[] = [];
/** The runs of the one effect that fails at first (`retryBeside`). */
const slowRuns = (): readonly HandlerRequest[] => effectRequests.filter((request) => request.occurrence.elementId === "Slow");
const finished: string[] = [];
const workflowId = (label: string): string => `temporal-host-${label}-${randomUUID()}`;

async function startWorker(): Promise<void> {
  worker = await createHostWorker({
    connection: environment.nativeConnection,
    taskQueue,
    scriptTimeoutMs: 1_000,
    effects: [{
      ...probe,
      handler: async (request) => {
        effectRequests.push(request);
        const firstRunOfSlow = request.occurrence.elementId === "Slow" && slowRuns().length === 1;
        return firstRunOfSlow ? { kind: EffectResultKind.TechnicalFailure } : { kind: EffectResultKind.Success, outputs: [] };
      },
    }],
  });
  running = worker.run();
}

before(async () => {
  environment = await createCachedLocalEnvironment({
    identity: "bpmn-lean-temporal-host-test",
    downloadDirectory: fileURLToPath(new URL(".cache/temporal-cli/", projectRoot)),
  });
  await startWorker();
  client = new ProcessClient(environment.client, taskQueue);
});

after(async () => {
  worker.shutdown();
  await running;
  await environment.teardown();
});

test("start, effect and command: the host runs the effect as one Activity, a refused command changes nothing, and an ended chain is closed, not unknown", async () => {
  const { program, scenario } = await retainedCase("scenarios/configured-task/scenario.json");
  const id = workflowId("effect");
  assert.equal((await client.start({ workflowId: id, program, config: durable(scenario), start: stimulus(scenario, 0) })).outcome,
    "committed");

  const review = await until("the effect's result", () => client.hostView(id), hasUserTask("UserTask_Review"));
  const effects = effectRequests.filter((request) => request.occurrence.elementId === "ConfiguredTask_Probe");
  assert.equal(effects.length, 1);
  const page = await client.publication(id, 0);
  assert.equal(page.kind, PageKind.Available);
  assert.ok(page.kind === PageKind.Available &&
    page.execution.some((batch) => batch.commandId.startsWith("host:effect:")));

  const complete = stimulus(scenario, 2) as Readonly<{ occurrence: Readonly<Record<string, JsonValue>> }>;
  const stale = await client.command(id, wire({ ...complete, occurrence: { ...complete.occurrence, activation: 2 } }));
  assert.equal(stale.outcome, "rejected");
  assert.equal((await client.hostView(id)).revision, review.revision);

  assert.equal((await client.command(id, stimulus(scenario, 2))).outcome, "committed");
  const result = await client.result(id);
  assert.equal(result.kind, ResultKind.Ended);
  assert.equal(result.kind === ResultKind.Ended ? result.status : null, "completed");
  // Temporal raises `WorkflowNotFoundError` for both Updates; only describing the address tells them apart.
  assert.deepEqual(await client.command(id, stimulus(scenario, 2)), { outcome: "rejected", code: "workflow-closed", revision: null });
  assert.deepEqual(await client.command(workflowId("never-started"), stimulus(scenario, 2)),
    { outcome: "rejected", code: "workflow-unknown", revision: null });
  finished.push(id);
});

test("malformed start: a value or a program the codec cannot read is refused to its caller, and the Run ends", async () => {
  const { program, scenario } = await retainedCase("scenarios/configured-task/scenario.json");
  const start = stimulus(scenario, 0) as Readonly<Record<string, JsonValue>>;
  const unreadableValue = { ...start, variables: [{ name: "x", value: { kind: "integer", value: "7" } }] };
  for (const [label, sent, outcome, code] of [
    ["malformed-value", { program, start: unreadableValue }, "rejected", /^malformed-stimulus: .*Integer expected/u],
    ["malformed-program", { program: { format: "none" }, start }, "unsupported", /^malformed-program: /u],
  ] as const) {
    const id = workflowId(label);
    const answer = await client.start({ workflowId: id, config: durable(scenario), ...sent });
    assert.deepEqual([answer.outcome, answer.revision], [outcome, null]);
    assert.match(answer.code ?? "", code);
    assert.equal((await client.describe(id))?.chain, ChainState.Ended);
    assert.equal((await client.start({ workflowId: id, program, config: durable(scenario), start })).code, "workflow-already-started");
    finished.push(id);
  }
});

test("delivery: a Message delivery is an Update routed by the subscription's occurrence identity", async () => {
  const { program, scenario } = await retainedCase("scenarios/intermediate-catch-message/scenario.json");
  const id = workflowId("delivery");
  await client.start({ workflowId: id, program, config: durable(scenario), start: stimulus(scenario, 0) });
  assert.equal((await client.command(id, stimulus(scenario, 1))).code, "wrong-update");
  assert.equal((await client.deliver(id, stimulus(scenario, 1))).outcome, "committed");
  assert.ok(hasUserTask("UserTask_Approve")(await client.hostView(id)));
  assert.equal((await client.command(id, stimulus(scenario, 2))).outcome, "committed");
  assert.equal((await client.result(id)).kind, ResultKind.Ended);
  finished.push(id);
});

test("timer: a durable timer fires the boundary deadline, and a client's timer firing is refused", async () => {
  const { program, scenario } = await retainedCase("scenarios/activity-boundary-timer/deadline-wins.scenario.json");
  const id = workflowId("timer");
  await client.start({ workflowId: id, program, config: durable(scenario), start: stimulus(scenario, 0) });
  assert.equal((await client.timerFire(id, stimulus(scenario, 1))).code, "host-scheduled-input");
  await until("the boundary deadline", () => client.hostView(id), hasUserTask("BoundaryTask"));
  const history = await environment.client.workflow.getHandle(id).fetchHistory();
  assert.ok(history.events?.some((event) => event.timerFiredEventAttributes != null));
  const page = await client.publication(id, 0);
  assert.ok(page.kind === PageKind.Available && page.occurrences.some((batch) => batch.transitions.some((transition) =>
    transition.ended.some((ended) => ended.occurrence.elementId === "BoundedTask" && ended.terminal === "cancelled"))));
  assert.equal((await client.command(id, stimulus(scenario, 2))).outcome, "committed");
  assert.equal((await client.result(id)).kind, ResultKind.Ended);
  finished.push(id);
});

const withoutScenario: HostConfig = { scheduling: Scheduling.Durable, historyEventBudget: null };
const firstStart: JsonValue = { kind: "start", commandId: "start", instanceId, variables: [] };
const isOpenTask = (name: string) => (snapshot: HostSnapshot): boolean =>
  snapshot.view?.openWaits.some(({ id, userTask }) => id.elementId === name && userTask !== undefined) ?? false;

for (const [where, marked] of [["before", asyncBefore], ["after", asyncAfter]] as const) {
  test(`job: the host runs the asynchronous continuation ${where} a User Task, and the instance goes on without a caller`, async () => {
    const id = workflowId(`job-${where}`);
    const program = await model(marked(user("T")), user("V"), flows(["Start", "T"], ["T", "V"], ["V", "End"]));
    assert.equal((await client.start({ workflowId: id, program, config: withoutScenario, start: firstStart })).outcome, "committed");
    await until("the User Task", () => client.hostView(id), isOpenTask("T"));
    assert.equal((await client.command(id, completeTask("complete-t", "T", 1))).outcome, "committed");
    await until("the User Task behind it", () => client.hostView(id), isOpenTask("V"));
    const history = await environment.client.workflow.getHandle(id).fetchHistory();
    assert.equal(history.events?.filter((event) => event.timerFiredEventAttributes != null).length, 1, "one durable timer ran the job");
    assert.equal((await client.command(id, completeTask("complete-v", "V", 1))).outcome, "committed");
    assert.equal((await client.result(id)).kind, ResultKind.Ended);
    finished.push(id);
  });
}

test("job: a failing job runs again as its retry cycle states until its incident, which a person's retry runs once more", async () => {
  const id = workflowId("job-retry");
  const program = await model(failingJob("R2/PT2S"), flows(["Start", "Check"]));
  assert.equal((await client.start({ workflowId: id, program, config: withoutScenario, start: firstStart })).outcome, "committed");
  const wait = (snapshot: HostSnapshot) => snapshot.view?.openWaits.find(({ id: { elementId } }) => elementId === "Check");
  const first = wait(await client.hostView(id));
  assert.ok(first !== undefined);
  const standing = await until("the incident", () => client.hostView(id), (snapshot) => wait(snapshot)?.incident !== undefined);
  assert.deepEqual([wait(standing)?.incident, firesAt(wait(standing))], [{ generation: 1, cancellable: true }, undefined]);
  const fired = (await environment.client.workflow.getHandle(id).fetchHistory()).events?.filter((event) => event.timerFiredEventAttributes != null).length;
  assert.equal(fired, 2, "the first run and the one the cycle set");
  assert.equal((await client.command(id, { kind: "command", commandId: "ready", occurrence: first.id,
    action: { kind: "setVariables", values: [{ name: "ready", value: { kind: "boolean", value: true } }] } } as unknown as JsonValue)).outcome, "committed");
  assert.equal((await client.command(id, { kind: "command", commandId: "retry", occurrence: first.id,
    action: { kind: "retryIncident", generation: 1 } } as unknown as JsonValue)).outcome, "committed");
  assert.equal((await client.result(id)).kind, ResultKind.Ended);
  finished.push(id);
});

test("chain handoff: a Run past its history budget continues as new with its state and publication cursor", async () => {
  const { program, scenario } = await retainedCase("scenarios/intermediate-catch-message/scenario.json");
  const id = workflowId("chain");
  await client.start({ workflowId: id, program, config: durable(scenario, 5), start: stimulus(scenario, 0) });
  const delivered = await client.deliver(id, stimulus(scenario, 1));
  assert.equal(delivered.outcome, "committed");
  const handed = await until("the next Run", () => environment.client.workflow.getHandle(id).fetchHistory(),
    (history) => history.events?.[0]?.workflowExecutionStartedEventAttributes?.continuedExecutionRunId != null);
  assert.ok(hasUserTask("UserTask_Approve")(await client.hostView(id)));
  const approve = { processInstanceId: "MessageInstance_1", elementId: "UserTask_Approve", activation: 1 };
  assert.deepEqual(await client.taskObservation(id, approve, ["absent"]), { state: await client.observation(id), values: [] });
  const retainedAfter = delivered.revision ?? -1;
  const earlier = await until("the first Run's publication", () => client.publication(id, 0), ({ kind }) => kind !== "pending");
  assert.ok(earlier.kind === PageKind.Available && earlier.headRevision === retainedAfter && earlier.execution.at(-1)?.throughRevision === retainedAfter);

  assert.equal((await client.command(id, stimulus(scenario, 2))).outcome, "committed");
  const page = await client.publication(id, retainedAfter);
  assert.ok(page.kind === PageKind.Available && page.execution[0]?.fromRevision === retainedAfter);
  assert.equal((await client.result(id)).kind, ResultKind.Ended);
  const previousRun = handed.events?.[0]?.workflowExecutionStartedEventAttributes?.continuedExecutionRunId ?? "";
  await replayHistory(await environment.client.workflow.getHandle(id, previousRun).fetchHistory(), id);
  finished.push(id);
});

test("chain handoff beside a waiting retry: Runs continue as new and start other effects before the retry is due", async () => {
  const id = workflowId("waiting-retry");
  const config: HostConfig = { scheduling: Scheduling.Durable, historyEventBudget: 5 };
  const program = await retryBeside("PT8S");
  await client.start({ workflowId: id, program, config, start: { kind: "start", commandId: "start", instanceId, variables: [] } });
  const failed = await until("the failed run", () => client.hostView(id),
    (snapshot) => snapshot.view?.openWaits.some((wait) => effectOf(wait)?.dueMs != null) ?? false);
  const dueMs = effectOf(failed.view?.openWaits.find((wait) => effectOf(wait)?.dueMs != null))?.dueMs ?? 0;
  assert.equal((await client.command(id, completeTask("complete-u", "U", 1))).outcome, "committed");
  await until("the effect beside the retry", () => client.hostView(id), hasUserTask("V"));
  assert.equal(slowRuns().length, 1, "V waits while the retry is not due");
  await until("the retry", () => client.hostView(id), (snapshot) => snapshot.view?.openWaits.every(({ id: { elementId } }) => elementId === "V") ?? false);
  assert.ok(Date.now() >= dueMs, "the retry kept its due time");
  assert.equal((await client.command(id, completeTask("complete-v", "V", 1))).outcome, "committed");
  assert.equal((await client.result(id)).kind, ResultKind.Ended);
  assert.equal(slowRuns().length, 2, "no run is lost and none made twice");
  const histories = await chainHistories(environment.client, id);
  assert.ok(histories.length > 2, "the retry's wait crossed Runs");
  assert.deepEqual([...new Set(histories.map(({ events }) =>
    Number(events[0]?.workflowExecutionStartedEventAttributes?.workflowTaskTimeout?.seconds)))], [30], "every Run keeps the start's `instanceTaskTimeout`");
  assert.deepEqual(histories.flatMap(({ events }) => events.flatMap(({ activityTaskScheduledEventAttributes: scheduled }) =>
    scheduled?.activityType?.name === "executeEffect" ? [scheduled.taskQueue?.name] : [])),
  [1, 2, 3].map(() => handlerQueue(taskQueue, probe)), "every run in every Run went to the handler's queue");
  await replayClosedRuns(id, histories);
});

test("cancellation: an operator ends an instance whose handler hangs beside a Timer and a held step, and is told so again after the end", async () => {
  const queue = `${taskQueue}-cancellation-${randomUUID()}`;
  const id = workflowId("cancellation");
  const processes = new ProcessClient(environment.client, queue);
  const program = await model(`<bpmn:parallelGateway id="Split"/><bpmn:endEvent id="E2"/><bpmn:endEvent id="E3"/>`, service("Hanging"),
    `<bpmn:boundaryEvent id="Late" attachedToRef="Hanging">${timer("PT1H")}</bpmn:boundaryEvent><bpmn:serviceTask id="Held" camunda:type="external" camunda:topic="held"/>`,
    flows(["Start", "Split"], ["Split", "Hanging"], ["Split", "Held"], ["Hanging", "End"], ["Held", "E2"], ["Late", "E3"]));
  let begun = 0;
  let release = (): void => undefined;
  const released = new Promise<void>((resolve) => { release = resolve; });
  await servedBy(environment.nativeConnection, queue, [
    { ...probe, timeoutMs: 60_000, handler: async () => { begun += 1; await released; return { kind: EffectResultKind.Success, outputs: [] }; } },
    { protocol: "urn:bpmn-lean:effect-protocol:camunda-external-task-v1", operation: "held", handler: async () => ({ kind: EffectResultKind.Success, outputs: "no list" }) as never },
  ], async () => {
    try {
      assert.equal((await processes.start({ workflowId: id, program, config: withoutScenario, start: firstStart })).outcome, "committed");
      const { firstRunId, holds: [step] } = await until("the held step beside the hanging handler", () => processes.hostView(id), ({ holds }) => holds.length === 1 && begun === 1);
      const send = (commandId: string) => {
        const stimulus = { kind: "cancelInstance", commandId, processInstanceId: instanceId, externallyTerminated: true };
        return processes.command(id, stimulus, inputUpdateId("command", stimulus));
      };
      const cancelled = await send("cancel");
      assert.equal(cancelled.outcome, "committed");
      assert.deepEqual(await processes.result(id), { kind: ResultKind.Ended, status: "cancelled", revision: cancelled.revision });
      assert.deepEqual(await send("cancel"), cancelled);
      assert.equal((await send("another")).code, "workflow-closed");
      assert.deepEqual(await processes.release(id, { life: firstRunId, number: step!.number, occurrence: step!.occurrence, commandId: "release" }, Infinity),
        { kind: "refused", code: "workflow-closed" });
      assert.deepEqual([(await processes.hostView(id)).holds, begun], [[], 1]);
    } finally {
      release();
    }
  });
  const { events } = await environment.client.workflow.getHandle(id).fetchHistory();
  assert.deepEqual([events?.filter((event) => event.timerCanceledEventAttributes != null).length,
    events?.filter((event) => event.activityTaskCancelRequestedEventAttributes != null).length,
    events?.filter((event) => event.activityTaskCompletedEventAttributes != null).length], [1, 1, 0]);
  finished.push(id);
});

test("Workers opened beside one that cannot be are ended without a poll, so that their connection closes", async () => {
  const connection = await NativeConnection.connect({ address: environment.address });
  const queues = ["engine", "handler"].map((part) => `${taskQueue}-unrun-${part}-${randomUUID()}`);
  const activities = { probe: async () => undefined };
  const [engine, handler] = [
    { connection, taskQueue: queues[0]!, activities, workflowBundle: await loadWorkflowBundle() },
    { connection, taskQueue: queues[1]!, activities },
  ];
  const single = await openWorker(engine);
  await assert.rejects(connection.close(), /hold a reference/u, "a Worker that never ran holds its connection");
  await single.discard();
  const reason = new Error("one Worker cannot be opened");
  await assert.rejects(openWorkers([() => openWorker(engine), () => Promise.reject(reason), () => openWorker(handler)]), (error) => error === reason);
  await connection.close();
  const { workflowService, options: { namespace } } = environment.client;
  for (const name of queues) {
    for (const taskQueueType of [workflowTasks, activityTasks]) {
      const { pollers } = await workflowService.describeTaskQueue({ namespace, taskQueue: { name }, taskQueueType });
      assert.deepEqual(pollers, [], `${name} was never polled`);
    }
  }
});

// The ingress repeats a delivery whose answer it never received with the same request, so running the Activity twice and
// dropping the first answer is that case. The model catches *signal-one*, throws *signal-two* and waits at *Acknowledge*.
for (const [run, historyEventBudget] of [["the Run that closed", null], ["an earlier Run than the one that closed", 5]] as const) {
  test(`repeated delivery: a chain closed since answers the delivery ${run} took, with the Signals it threw`, async () => {
    const program = await scenarioProgram("scenarios/open-rows/signal-broadcast-population/cascade-relay.bpmn");
    const id = workflowId("repeated-delivery");
    const started = await client.start({ workflowId: id, program, config: { scheduling: Scheduling.Durable, historyEventBudget },
      start: { kind: "start", commandId: "start", instanceId, variables: [] } });
    assert.equal(started.outcome, "committed");
    const deliveryId = `${id}#1`;
    const deliver = () => new MockActivityEnvironment(undefined, { client: environment.client }).run(createPopulationActivities().deliverInOrder, {
      reach: "a reach", workflowId: id, deliveryId, performing: null,
      delivery: { signal: { address: { tag: "named", name: "signal-one" }, variables: [], issuer: null,
        target: { processInstanceId: instanceId, element: "CatchRelaySignalOne", activation: 1 } } },
    });
    const { outcome: lost } = await deliver();
    assert.ok(lost.kind === "committed" && lost.intents.length === 1, JSON.stringify(lost));
    const lastRunTookIt = async (): Promise<boolean> => (await environment.client.workflow.getHandle(id).fetchHistory()).events
      ?.some((event) => event.workflowExecutionUpdateAcceptedEventAttributes?.protocolInstanceId === deliveryUpdateId(deliveryId)) ?? false;
    if (historyEventBudget !== null) await until("the next Run", lastRunTookIt, (took) => !took);
    assert.equal((await client.command(id, completeTask("acknowledge", "Acknowledge", 1))).outcome, "committed");
    assert.equal((await client.result(id)).kind, ResultKind.Ended);
    assert.equal(await lastRunTookIt(), historyEventBudget === null, "the Run that took the delivery");
    assert.deepEqual((await deliver()).outcome, lost);
    finished.push(id);
  });
}

// A receiver answers a delivery with its commit, though a Worker never ends the registration of its waits, and the ingress
// goes on (`closed-receiver.test.ts` decides the orders). A caller's Update waits for that registration, and Temporal fails
// the accepted one when the Run closes, for every repeat as well.
test("closed receiver: a population whose receiver is terminated before it registers its waits delivers its Signals and serves the next command", async () => {
  const queue = `${taskQueue}-closed-receiver`;
  let held: string | null = null;
  const activities = withoutEffects();
  const holding = await workerOf(queue, { ...activities, registerPopulation: (request: Parameters<typeof activities.registerPopulation>[0]) =>
    request.registration.workflowId === held ? Context.current().cancelled : activities.registerPopulation(request) });
  await holding.runUntil(async () => {
    const processes = new ProcessClient(environment.client, queue);
    const config: HostConfig = { scheduling: Scheduling.Durable, historyEventBudget: null };
    const name = `witness-${randomUUID()}`;
    const population = await createdPopulation(environment.client, queue, name, config);
    const chains = { receiver: workflowId("closed-receiver"), listener: workflowId("closed-receiver-listener") };
    for (const [role, deploymentId] of [["receiver", 1], ["listener", 2]] as const) {
      const program = closing[role];
      const deployed = await population.registerDeployment({ deploymentRequestId: role, label: null, digest: role, program });
      assert.equal("deploymentId" in deployed && deployed.deploymentId, deploymentId);
      assert.equal((await processes.start({ workflowId: chains[role], program, config, population: { population: name, deploymentId },
        start: { kind: "start", commandId: "start", instanceId: role, variables: [] } })).outcome, "committed");
    }
    const publish = async (commandId: string, message: string) => {
      const answer = await population.command("publish", { commandId, address: { name: message }, criteria: [], variables: [], mode: "executionsOnly" });
      if ("refused" in answer) throw new Error(answer.refused);
      const { kind, target, cascade } = answer.resolution as { readonly kind: string; readonly target?: { readonly processInstanceId: string };
        readonly cascade?: readonly { readonly kind: string }[] };
      return [kind, target?.processInstanceId, cascade?.map((entry) => entry.kind)];
    };
    held = chains.receiver;
    assert.deepEqual(await publish("first", "N"), ["committed", "receiver", ["delivered"]], "the delivery waits for no registration of the receiver");
    const chain = environment.client.workflow.getHandle(chains.receiver);
    // A caller's Update does wait for it, so this one is accepted and unanswered as the receiver goes.
    const unanswered = await chain.startUpdate(settleUpdate, { updateId: "unanswered", waitForStage: WorkflowUpdateStage.ACCEPTED });
    await chain.terminate("the receiver goes before it registers its waits");
    assert.deepEqual(await publish("second", "Z"), ["committed", "listener", undefined]);
    // The rule the stand-in states for a closed Run's accepted Update (`temporal-stand-in.ts`, `endUpdates`).
    for (const ask of [() => unanswered.result(), () => chain.executeUpdate(settleUpdate, { updateId: "unanswered" })]) {
      await assert.rejects(ask, (error: unknown) => error instanceof WorkflowUpdateFailedError && error.cause instanceof ApplicationFailure &&
        error.cause.type === "AcceptedUpdateCompletedWorkflow");
    }
  });
});

// The offer of `First` is held back, so the ingress learns of it by the refusal of its delivery alone, whose details the server
// carries (`interleaving-cured.ts` decides the orders).
test("order of Signals: a broadcast that meets an instance whose earlier Signal is still on its way performs that one first", async () => {
  const queue = `${taskQueue}-signal-order`;
  const event = (element: string, id: string, signal: string): string =>
    `<bpmn:${element} id="${id}"><bpmn:signalEventDefinition id="${id}D" signalRef="${signal}"/></bpmn:${element}>`;
  const inLine = (...ids: readonly string[]): string => flows(...ids.slice(1).map((target, index) => [ids[index]!, target] as const));
  const programs = [
    await wireProgram("signal", ["One", "M", "Two"], [user("Task"), event("intermediateThrowEvent", "ThrowOne", "One"),
      event("intermediateCatchEvent", "Catch", "M"), event("intermediateThrowEvent", "ThrowTwo", "Two"), inLine("Start", "Task", "ThrowOne", "Catch", "ThrowTwo", "End")].join("")),
    await wireProgram("signal", ["One", "Two"], [event("intermediateCatchEvent", "HearOne", "One"), event("intermediateCatchEvent", "HearTwo", "Two"),
      inLine("Start", "HearOne", "HearTwo", "End")].join(""), null, { key: "Hears" }),
  ];
  const [offered, answered] = [Promise.withResolvers<void>(), Promise.withResolvers<void>()];
  const activities = withoutEffects();
  const holding = await workerOf(queue, { ...activities, offerEmit: async (request: Parameters<typeof activities.offerEmit>[0]) => {
    offered.resolve();
    await answered.promise;
    return activities.offerEmit(request);
  } });
  await holding.runUntil(async () => {
    const processes = new ProcessClient(environment.client, queue);
    const config: HostConfig = { scheduling: Scheduling.Durable, historyEventBudget: null };
    const name = `witness-${randomUUID()}`;
    const population = await createdPopulation(environment.client, queue, name, config);
    const chains = [workflowId("signal-order-throws"), workflowId("signal-order-hears")] as const;
    for (const [index, program] of programs.entries()) {
      const deployed = await population.registerDeployment({ deploymentRequestId: String(index), label: null, digest: "d", program });
      assert.equal("deploymentId" in deployed && deployed.deploymentId, index + 1);
      assert.equal((await processes.start({ workflowId: chains[index]!, program, config, population: { population: name, deploymentId: index + 1 },
        start: { kind: "start", commandId: "start", instanceId: index === 0 ? instanceId : "hears", variables: [] } })).outcome, "committed");
    }
    const completed = processes.command(chains[0], completeTask("task", "Task", 1));
    await offered.promise;
    const answer = await population.command("broadcast", { commandId: "send", address: { name: "M" }, variables: [] });
    answered.resolve();
    assert.equal((await completed).outcome, "committed");
    if ("refused" in answer) throw new Error(answer.refused);
    assert.equal((answer.resolution as { readonly entries: readonly unknown[] }).entries.length, 2, JSON.stringify(answer.resolution));
    assert.equal((await processes.result(chains[1])).kind, ResultKind.Ended);
  });
});

const withoutEffects = () => createHostActivities({ effects: async () => { throw new Error("no effect runs"); }, scriptTimeoutMs: 1_000 });
/** The host's Workflows and `activities` on `queue` and on the queue of those that wait for the ingress, for as long as some work runs. */
const workerOf = async (queue: string, activities: object = withoutEffects()): Promise<Pick<Worker, "runUntil">> => {
  const [engine, waiting] = await Promise.all([
    EngineWorker.create({ connection: environment.nativeConnection, taskQueue: queue, workflowBundle: await loadWorkflowBundle(), activities }),
    Worker.create({ connection: environment.nativeConnection, taskQueue: waitingQueue(queue), activities }),
  ]);
  return { runUntil: <T>(work: Promise<T> | (() => Promise<T>)): Promise<T> => waiting.runUntil(() => engine.runUntil(work)) };
};

/** A population whose ingress and whose instances but those of another `queue` run on `home`, with the Process `closing.receiver`. */
async function receivers(home: string) {
  const name = `witness-${randomUUID()}`;
  const config: HostConfig = { scheduling: Scheduling.Durable, historyEventBudget: null };
  const population = await createdPopulation(environment.client, home, name, config);
  const deployed = await population.registerDeployment({ deploymentRequestId: "receiver", label: null, digest: "receiver", program: closing.receiver });
  assert.equal("deploymentId" in deployed && deployed.deploymentId, 1);
  return {
    /** Starts `instanceId`, which waits for the Message `N` and is registered once this returns. */
    start: async (instanceId: string, queue = home) => {
      const id = workflowId(`closed-scan-${instanceId}`);
      assert.equal((await new ProcessClient(environment.client, queue).start({ workflowId: id, program: closing.receiver, config,
        population: { population: name, deploymentId: 1 }, start: { kind: "start", commandId: "start", instanceId, variables: [] } })).outcome, "committed");
      return environment.client.workflow.getHandle(id);
    },
    publish: async (commandId: string) => {
      const answer = await population.command("publish", { commandId, address: { name: "N" }, criteria: [], variables: [], mode: "executionsOnly" });
      if ("refused" in answer) throw new Error(answer.refused);
      const { kind, target } = answer.resolution as { readonly kind: string; readonly target?: { readonly processInstanceId: string } };
      return [kind, target?.processInstanceId];
    },
  };
}

test("closed scan: a publication finds no receiver in a registered instance that was terminated, and reaches a live one beside it", async () => {
  const queue = `${taskQueue}-closed-scan`;
  const worker = await workerOf(queue);
  await worker.runUntil(async () => {
    const { start, publish } = await receivers(queue);
    const dead = await start("dead");
    await dead.terminate("an operator ends it");
    assert.equal((await new ProcessClient(environment.client, queue).describe(dead.workflowId))?.chain, ChainState.EndedOutside);
    assert.deepEqual(await publish("alone"), ["noMatch", undefined]);
    await start("live");
    assert.deepEqual(await publish("beside"), ["committed", "live"]);
  });
});

/** The Workflow Task Events around the Update `name`, taken once: the last one before its acceptance, and those until its answer. */
async function tasksAround(chain: WorkflowHandle, name: string) {
  const events = (await chain.fetchHistory()).events ?? [];
  const accepted = events.flatMap((event, index) => event.workflowExecutionUpdateAcceptedEventAttributes?.acceptedRequest?.input?.name === name
    ? [{ index, updateId: event.workflowExecutionUpdateAcceptedEventAttributes.protocolInstanceId }] : []);
  assert.equal(accepted.length, 1, `${name} was accepted once`);
  const [{ index: from, updateId } = assert.fail()] = accepted;
  const to = events.findIndex((event) => event.workflowExecutionUpdateCompletedEventAttributes?.meta?.updateId === updateId);
  assert.ok(to > from, `${name} was answered after its acceptance`);
  const tasks = (part: typeof events) => part.flatMap((event) => event.workflowTaskScheduledEventAttributes ? ["scheduled"]
    : event.workflowTaskStartedEventAttributes ? ["started"] : event.workflowTaskCompletedEventAttributes ? ["completed"]
    : event.workflowTaskFailedEventAttributes ? ["failed"] : event.workflowTaskTimedOutEventAttributes ? ["timedOut"] : []);
  return { before: tasks(events.slice(0, from)).at(-1), between: tasks(events.slice(from, to)) };
}

// The caller's input waits for the registration of the instance's next wait, an Activity, so its answer needs a later task.
test("an Update whose handler waits for nothing is accepted and answered by one Workflow Task, and one that waits for an Activity is answered by a later one", async () => {
  const queue = `${taskQueue}-update-task`;
  const worker = await workerOf(queue);
  await worker.runUntil(async () => {
    const { start } = await receivers(queue);
    const chain = await start("thrower");
    assert.equal((await new ProcessClient(environment.client, queue).deliver(chain.workflowId, { kind: "deliver", commandId: "deliver-first",
      occurrence: { processInstanceId: "thrower", elementId: "First", activation: 1 },
      trigger: { kind: "message", channel: { kind: "directMessage", messageId: "N" } } })).outcome, "committed");
    await until("the settlement of its Signal", () => chain.fetchHistory(), ({ events }) => events?.some((event) =>
      event.workflowExecutionSignaledEventAttributes?.signalName === emitSettledSignal.name) ?? false);
    await chain.executeUpdate(emitWakeUpdate, { args: [{ run: "none", revisions: [] }] });
    assert.deepEqual(await tasksAround(chain, emitWakeUpdate.name), { before: "completed", between: [] });
    const waited = await tasksAround(chain, deliverUpdate.name);
    assert.equal(waited.before, "completed");
    assert.ok(waited.between.includes("completed"), waited.between.join(" "));
  });
});

// The two answers a population waits for, by the handlers that give them: an instance closed right after one still shows it.
test("a delivery and a population start are answered by the Workflow Task that commits them, and their waits are found though no instance registers", async () => {
  const queue = `${taskQueue}-hand-over`;
  let holds = false;
  const activities = withoutEffects();
  const worker = await workerOf(queue, { ...activities, registerPopulation: (request: Parameters<typeof activities.registerPopulation>[0]) =>
    holds ? Context.current().cancelled : activities.registerPopulation(request) });
  await worker.runUntil(async () => {
    const name = `witness-${randomUUID()}`;
    const config: HostConfig = { scheduling: Scheduling.Durable, historyEventBudget: null };
    const population = await createdPopulation(environment.client, queue, name, config);
    for (const [digest, program, deploymentId] of [["receiver", closing.receiver, 1], ["started", await startedBy("message", "B", "M"), 2]] as const) {
      const deployed = await population.registerDeployment({ deploymentRequestId: digest, label: null, digest, program });
      assert.equal("deploymentId" in deployed && deployed.deploymentId, deploymentId);
    }
    const receiverId = processInstanceWorkflowId(name, "receiver");
    assert.equal((await new ProcessClient(environment.client, queue).start({ workflowId: receiverId, program: closing.receiver, config,
      population: { population: name, deploymentId: 1 }, start: { kind: "start", commandId: "start", instanceId: "receiver", variables: [] } })).outcome, "committed");
    holds = true;
    const publish = async (commandId: string, message: string, mode: string) => {
      const answer = await population.command("publish", { commandId, address: { name: message }, criteria: [], variables: [], mode });
      if ("refused" in answer) throw new Error(answer.refused);
      return answer.resolution as { readonly kind: string; readonly entries?: readonly { readonly kind: string }[]; readonly target?: { readonly processInstanceId: string } };
    };
    assert.equal((await publish("delivers", "N", "executionsOnly")).kind, "committed");
    assert.deepEqual((await publish("starts", "B", "any")).entries?.map(({ kind }) => kind), ["started"]);
    const started = startedInstanceId("starts", 2, "Start");
    for (const [id, update] of [[receiverId, "populationDeliver"], [processInstanceWorkflowId(name, started), "populationStart"]] as const) {
      assert.deepEqual(await tasksAround(environment.client.workflow.getHandle(id), update), { before: "completed", between: [] }, update);
    }
    for (const [commandId, message, instance] of [["second", "Q", "receiver"], ["then", "M", started]] as const) {
      const { kind, target } = await publish(commandId, message, "executionsOnly");
      assert.deepEqual([kind, target?.processInstanceId], ["committed", instance], message);
    }
  });
});

/** Whether the current Run of `chain` completed a Workflow Task, by the Event that says so. */
const firstTaskOf = async (chain: WorkflowHandle) => (await chain.fetchHistory()).events?.find((event) => event.workflowTaskCompletedEventAttributes);

/**
 * Closes a chain whose Task Queue nobody polls in a Run that completed no Workflow Task: a Reset to the first one of its
 * current Run gives it a new Run with the same argument, which is terminated, as one is right after a Continue-As-New.
 */
async function closeUntasked(chain: WorkflowHandle): Promise<void> {
  const first = await firstTaskOf(chain);
  assert.ok(first?.eventId, "its first Workflow Task completed");
  await environment.client.workflowService.resetWorkflowExecution({
    namespace: environment.client.options.namespace, workflowExecution: { workflowId: chain.workflowId }, requestId: randomUUID(),
    reason: "a Run without a Workflow Task", workflowTaskFinishEventId: first.eventId,
  });
  await chain.terminate("before a Worker takes its first task");
  await assert.rejects(new ProcessClient(environment.client, "nobody").hostView(chain.workflowId),
    (error: unknown) => refusedQuery(error, "Workflow execution closed before WorkflowTaskStarted event"));
}

test("closed scan: a publication is answered beside a registered instance whose Run closed before its first Workflow Task", async () => {
  const [home, away] = [`${taskQueue}-closed-scan-home`, `${taskQueue}-closed-scan-away`];
  const worker = await workerOf(home);
  await worker.runUntil(async () => {
    const { start, publish } = await receivers(home);
    const dead = await (await workerOf(away)).runUntil(() => start("dead", away));
    await closeUntasked(dead);
    assert.deepEqual(await publish("alone"), ["noMatch", undefined]);
    await start("live");
    assert.deepEqual(await publish("beside"), ["committed", "live"]);
  });
});

// The Activity reads the argument of the closed Run over the Worker's own connection, which only a server shows.
test("closed scan: a start finds its identity in use by a caller's instance whose Run closed before its first Workflow Task, and the population serves on", async () => {
  const [home, away] = [`${taskQueue}-closed-start-home`, `${taskQueue}-closed-start-away`];
  const worker = await workerOf(home);
  await worker.runUntil(async () => {
    const name = `witness-${randomUUID()}`;
    const config: HostConfig = { scheduling: Scheduling.Durable, historyEventBudget: null };
    const population = await createdPopulation(environment.client, home, name, config);
    const program = await startedBy("message", "N");
    const deployed = await population.registerDeployment({ deploymentRequestId: "started", label: null, digest: "started", program });
    assert.equal("deploymentId" in deployed && deployed.deploymentId, 1);
    const publish = async (commandId: string) => {
      const answer = await population.command("publish", { commandId, address: { name: "N" }, criteria: [], variables: [], mode: "any" });
      if ("refused" in answer) throw new Error(answer.refused);
      return (answer.resolution as { readonly entries: readonly { readonly kind: string; readonly code?: string }[] }).entries
        .map(({ kind, code }) => [kind, code]);
    };
    const derived = startedInstanceId("first", 1, "Start");
    const id = processInstanceWorkflowId(name, derived);
    await (await workerOf(away)).runUntil(async () => {
      assert.equal((await new ProcessClient(environment.client, away).start({ workflowId: id, program: closing.receiver, config,
        start: { kind: "start", commandId: "start", instanceId: derived, variables: [] } })).outcome, "committed");
    });
    await closeUntasked(environment.client.workflow.getHandle(id));
    assert.deepEqual(await publish("first"), [["failed", "host.population.instanceIdentityInUse"]]);
    assert.deepEqual(await publish("later"), [["started", undefined]]);
  });
});

test("closed scan: an input sent again is told the first answer once its chain rolled over and closed before a Workflow Task", async () => {
  const away = `${taskQueue}-closed-input`;
  const processes = new ProcessClient(environment.client, away);
  const id = workflowId("closed-input");
  const chain = environment.client.workflow.getHandle(id);
  const program = await boundarySequence("message", true, ["T1", []], ["T2", []]);
  const input = completeTask("complete-1", "T1", 1);
  const name = inputUpdateId("command", input);
  const first = await (await workerOf(away)).runUntil(async () => {
    assert.equal((await processes.start({ workflowId: id, program, config: { scheduling: Scheduling.Durable, historyEventBudget: 5 },
      start: { kind: "start", commandId: "start", instanceId, variables: [] } })).outcome, "committed");
    const answer = await processes.command(id, input, name);
    await until("a Run that did not take the input and completed a Workflow Task", async () =>
      await acceptedByLastRun(id, name) === 0 && await firstTaskOf(chain) !== undefined, (reached) => reached);
    return answer;
  });
  assert.equal(first.outcome, "committed");
  await closeUntasked(chain);
  assert.deepEqual(await processes.command(id, input, name), first);
  assert.equal((await processes.command(id, completeTask("complete-2", "T2", 1), "other")).code, "workflow-closed");
});

/** Deletes a running Workflow, which is gone at once; one that has closed can take the server a minute (`capacity/host-capacity.temporal-test.ts`). */
async function deleteWorkflow(workflow: WorkflowHandle): Promise<void> {
  await environment.client.workflowService.deleteWorkflowExecution({
    namespace: environment.client.options.namespace, workflowExecution: { workflowId: workflow.workflowId } });
  await until("the Workflow's removal", () => workflow.describe().then(() => false, (error: unknown) => {
    if (error instanceof WorkflowNotFoundError) return true;
    throw error;
  }), (gone) => gone);
}

const losses = [["was deleted", deleteWorkflow], ["closed before the first Workflow Task of its Run", closeUntasked]] as const;
for (const [how, lose] of losses) {
  test(`lost deployment: a Message is refused while the deployment's Workflow ${how}, and a new version starts by it again`, async () => {
    const queue = `${taskQueue}-lost-${randomUUID()}`;
    const name = `witness-${randomUUID()}`;
    const population = await createdPopulation(environment.client, queue, name, { scheduling: Scheduling.Durable, historyEventBudget: null });
    const program = await startedBy("message", "N");
    const deploy = async (request: string) => {
      const deployed = await population.registerDeployment({ deploymentRequestId: request, label: null, digest: "started", program });
      return "deploymentId" in deployed ? deployed.deploymentId : assert.fail(JSON.stringify(deployed));
    };
    const publish = async (commandId: string) => {
      const answer = await population.command("publish", { commandId, address: { name: "N" }, criteria: [], variables: [], mode: "any" });
      return "refused" in answer ? assert.fail(answer.refused) : answer.resolution;
    };
    await (await workerOf(queue)).runUntil(async () => { assert.equal(await deploy("first"), 1); });
    await lose(environment.client.workflow.getHandle(deploymentWorkflowId(name, 1)));
    await (await workerOf(queue)).runUntil(async () => {
      assert.deepEqual(await publish("before"), { kind: "rejected", code: "host.population.deploymentLost" });
      assert.equal(await deploy("again"), 2);
      assert.deepEqual((await population.deployments()).map(({ deploymentId }) => deploymentId), [2]);
      const { entries } = await publish("after") as { readonly entries: readonly { readonly kind: string; readonly deploymentId?: number }[] };
      assert.deepEqual(entries.map(({ kind, deploymentId }) => [kind, deploymentId]), [["started", 2]]);
    });
  });
}

// A Run holds its own program (docs/TEMPORAL-PROCESS-LIFECYCLE-SPEC.md, "The program in every Run").
for (const [how, lose] of losses) {
  test(`lost deployment: its running instance is replayed by a new Worker, changes its Run and ends though the deployment's Workflow ${how}`, async () => {
    const queue = `${taskQueue}-outlives-${randomUUID()}`;
    const name = `witness-${randomUUID()}`;
    const id = processInstanceWorkflowId(name, instanceId);
    const chain = environment.client.workflow.getHandle(id);
    const processes = new ProcessClient(environment.client, queue);
    const population = await createdPopulation(environment.client, queue, name, { scheduling: Scheduling.Durable, historyEventBudget: null });
    const program = await model(user("T1"), user("T2"), user("T3"), flows(["Start", "T1"], ["T1", "T2"], ["T2", "T3"], ["T3", "End"]));
    /** Ends in a Run that took no input and so stays, and that completed a Workflow Task, so the next Worker has something to replay. */
    const completeAndChangeRun = async (task: string): Promise<void> => {
      const input = completeTask(`complete-${task}`, task, 1);
      assert.equal((await processes.command(id, input)).outcome, "committed");
      await until("a Run that did not take the input and completed a Workflow Task", async () =>
        await acceptedByLastRun(id, inputUpdateId("command", input)) === 0 && await firstTaskOf(chain) !== undefined, (reached) => reached);
    };
    await (await workerOf(queue)).runUntil(async () => {
      const deployed = await population.registerDeployment({ deploymentRequestId: "first", label: null, digest: "outlived", program });
      assert.ok("deploymentId" in deployed, JSON.stringify(deployed));
      assert.equal((await processes.start({ workflowId: id, program, config: { scheduling: Scheduling.Durable, historyEventBudget: 5 },
        population: { population: name, deploymentId: deployed.deploymentId },
        start: { kind: "start", commandId: "start", instanceId, variables: [] } })).outcome, "committed");
      await completeAndChangeRun("T1");
    });
    await lose(environment.client.workflow.getHandle(deploymentWorkflowId(name, 1)));
    assert.equal(await population.registered(1), null, "nobody can read the deployment any more");
    await (await workerOf(queue)).runUntil(async () => {
      await completeAndChangeRun("T2");
      assert.equal((await processes.command(id, completeTask("complete-T3", "T3", 1))).outcome, "committed");
      assert.equal((await processes.result(id)).kind, ResultKind.Ended);
    });
    // Without a server: a copied history needs nothing beside itself.
    await replayClosedRuns(id, await chainHistories(environment.client, id));
  });
}

// `overdue-timers.test.ts` decides the orders; here the server fires the Timers, and the history is replayed.
test("missed dates: an instance whose Worker was away for 20 s beside a Timer of each second hands its Signals on one at a time", async () => {
  const queue = `${taskQueue}-missed-dates`;
  const name = `witness-${randomUUID()}`;
  const id = processInstanceWorkflowId(name, instanceId);
  const config: HostConfig = { scheduling: Scheduling.Durable, historyEventBudget: null };
  const processes = new ProcessClient(environment.client, queue);
  const population = await createdPopulation(environment.client, queue, name, config);
  const program = await wireProgram("signal", ["S"], [user("U"), `<bpmn:boundaryEvent id="Tick" attachedToRef="U" cancelActivity="false"><bpmn:timerEventDefinition id="TickD"><bpmn:timeCycle>R/PT1S</bpmn:timeCycle></bpmn:timerEventDefinition></bpmn:boundaryEvent>`,
    `<bpmn:intermediateThrowEvent id="Throw"><bpmn:signalEventDefinition id="ThrowD" signalRef="S"/></bpmn:intermediateThrowEvent><bpmn:endEvent id="End2"/>`,
    flows(["Start", "U"], ["U", "End"], ["Tick", "Throw"], ["Throw", "End2"])].join(""));
  /** For each Signal the instance offered the ingress, how many were not settled then, itself among them. */
  const underWay = async (): Promise<readonly number[]> => {
    let open = 0;
    return ((await environment.client.workflow.getHandle(id).fetchHistory()).events ?? []).flatMap((event) => {
      if (event.workflowExecutionSignaledEventAttributes?.signalName === emitSettledSignal.name) open -= 1;
      if (event.activityTaskScheduledEventAttributes?.activityType?.name !== "offerEmit") return [];
      open += 1;
      return [open];
    });
  };
  await (await workerOf(queue)).runUntil(async () => {
    const deployed = await population.registerDeployment({ deploymentRequestId: "reminds", label: null, digest: "reminds", program });
    assert.ok("deploymentId" in deployed, JSON.stringify(deployed));
    assert.equal((await processes.start({ workflowId: id, program, config, population: { population: name, deploymentId: deployed.deploymentId },
      start: { kind: "start", commandId: "start", instanceId, variables: [] } })).outcome, "committed");
  });
  const before = (await underWay()).length;
  await new Promise((resolve) => setTimeout(resolve, 20_000));
  await (await workerOf(queue)).runUntil(async () => {
    const offers = await until("fifteen of the missed dates", underWay, ({ length }) => length >= before + 15, 60_000);
    // The first of them was set before the Worker went, so it was in time and waited for nothing.
    assert.deepEqual(offers.slice(before + 1, before + 15), Array.from({ length: 14 }, () => 1));
    assert.equal((await processes.command(id, completeTask("complete", "U", 1))).outcome, "committed");
    assert.equal((await processes.result(id)).kind, ResultKind.Ended);
  });
  await replayClosedRuns(id, await chainHistories(environment.client, id));
});

/** Fails `times` Workflow Tasks of `queue`, whose Worker is gone, as one that cannot run their chain does. */
async function failTasks(queue: string, times: number): Promise<void> {
  const { options: { namespace }, workflowService } = environment.client;
  const identity = "a Worker that cannot run the chain";
  for (let failed = 0; failed < times; failed += 1) {
    // The server refuses a poll without a deadline, and answers one that found no task with an empty token.
    const { taskToken } = await environment.client.withDeadline(Date.now() + 30_000, () =>
      workflowService.pollWorkflowTaskQueue({ namespace, taskQueue: { name: queue }, identity }));
    assert.ok(taskToken.length > 0, `no Workflow Task to fail after ${failed}`);
    await workflowService.respondWorkflowTaskFailed({ namespace, taskToken, identity, cause: nonDeterministicError });
  }
}

/** A Worker of `queue` that can read no payload, so every activation of a chain fails, a Query's replay included. */
const brokenWorkerOf = async (queue: string): Promise<Worker> => Worker.create({
  connection: environment.nativeConnection, taskQueue: queue, workflowBundle: await loadWorkflowBundle(),
  dataConverter: { payloadCodecs: [{ encode: async (payloads) => payloads, decode: async () => { throw new Error("no payload can be read"); } }] },
});

/** How an operator comes to terminate a chain that no Worker can run any more, and what a Query of it fails with from then on. */
const unreadable = [
  ["whose Workflow Task failed three times", async (chain: WorkflowHandle, queue: string) => {
    // An attempt that fails on the sticky queue of the Worker that is gone is not counted.
    await environment.client.workflowService.resetStickyTaskQueue({ namespace: environment.client.options.namespace, execution: { workflowId: chain.workflowId } });
    await chain.signal("anything");
    await failTasks(queue, 3);
    await chain.terminate("its Worker cannot run it");
  }, (work: () => Promise<void>, _queue: string) => work(),
  (error: unknown) => refusedQuery(error, "Unable to query workflow due to Workflow Task in failed state.")],
  ["whose replay fails", async (chain: WorkflowHandle) => { await chain.terminate("its Worker cannot run it"); },
    async (work: () => Promise<void>, queue: string) => (await brokenWorkerOf(queue)).runUntil(work),
    (error: unknown) => error instanceof QueryNotRegisteredError],
] as const;

// The Query's failure tells nothing of the chain; the argument of its last Run and the Updates that Run took do.
for (const [how, close, serving, refusal] of unreadable) {
  test(`closed scan: a delivery sent again to a terminated chain ${how} is told what an earlier Run did, and one it never took that it is gone`, async () => {
    const queue = `${taskQueue}-unreadable-${randomUUID()}`;
    const program = await scenarioProgram("scenarios/open-rows/signal-broadcast-population/cascade-relay.bpmn");
    const id = workflowId("unreadable");
    const chain = environment.client.workflow.getHandle(id);
    const processes = new ProcessClient(environment.client, queue);
    const deliver = (deliveryId: string) => new MockActivityEnvironment(undefined, { client: environment.client }).run(createPopulationActivities().deliverInOrder, {
      reach: "a reach", workflowId: id, deliveryId, performing: null,
      delivery: { signal: { address: { tag: "named", name: "signal-one" }, variables: [], issuer: null,
        target: { processInstanceId: instanceId, element: "CatchRelaySignalOne", activation: 1 } } },
    });
    const { outcome: lost } = await (await workerOf(queue)).runUntil(async () => {
      assert.equal((await processes.start({ workflowId: id, program, config: { scheduling: Scheduling.Durable, historyEventBudget: 5 },
        start: { kind: "start", commandId: "start", instanceId, variables: [] } })).outcome, "committed");
      const answer = await deliver("taken");
      await until("a Run that did not take the delivery and completed a Workflow Task", async () =>
        await acceptedByLastRun(id, deliveryUpdateId("taken")) === 0 && await firstTaskOf(chain) !== undefined, (reached) => reached);
      return answer;
    });
    assert.ok(lost.kind === "committed" && lost.intents.length === 1, JSON.stringify(lost));
    await close(chain, queue);
    await serving(async () => {
      await assert.rejects(processes.hostView(id), refusal);
      assert.deepEqual(await deliver("taken"), { outcome: lost, registration: null });
      assert.deepEqual(await deliver("another"), { outcome: { kind: "gone" }, registration: null });
    }, queue);
  });
}

// The Run is started without the Update that asks for its start, as one is whose Update a moving shard lost.
for (const [what, programOf, kept] of [["committed", () => closing.quiet("timer"), "committed"], ["found its program refused", () => ({ format: "none" }), "failed"]] as const) {
  test(`closed scan: a population start that ${what} and that nobody asked about is told by its closed Run though its replay fails`, async () => {
    const queue = `${taskQueue}-unasked-${randomUUID()}`;
    const [name, instance] = [`witness-${randomUUID()}`, "unasked"];
    const id = processInstanceWorkflowId(name, instance);
    const config: HostConfig = { scheduling: Scheduling.Durable, historyEventBudget: null };
    const activities = { ...withoutEffects(),
      registerPopulation: () => Context.current().cancelled };
    const request = populationPort.timerStartRequest(instance, "Start");
    const worker = await workerOf(queue, activities);
    const chain = await worker.runUntil(async () => {
      const started = await environment.client.workflow.start("runProcess", { workflowId: id, taskQueue: queue,
        args: [{ kind: "populationStart", program: await programOf(), config, population: { population: name, deploymentId: 1 }, request }] });
      await until("its first Workflow Task", () => firstTaskOf(started), (completed) => completed !== undefined);
      return started;
    });
    if (kept === "committed") await chain.terminate("its Worker cannot run it");
    await (await brokenWorkerOf(queue)).runUntil(async () => {
      await assert.rejects(new ProcessClient(environment.client, queue).hostView(id), QueryNotRegisteredError);
      const { outcome, registration } = await new MockActivityEnvironment({ taskQueue: queue }, { client: environment.client })
        .run(createPopulationActivities().startPopulation, { reach: "a reach", population: name, config, deploymentId: 1, instanceId: instance, request });
      assert.deepEqual([outcome.kind, registration], [kept, null]);
      if (outcome.kind === "committed") assert.equal(outcome.intents.length, 1, "with the Signal it threw");
      if (outcome.kind === "failed") assert.match(populationPort.failureCode(outcome.failure), /^malformed-program: /u);
    });
  });
}

/** How often the current Run of `id` accepted the Update `updateId`. */
const acceptedByLastRun = async (id: string, updateId: string): Promise<number> => (await environment.client.workflow.getHandle(id).fetchHistory()).events
  ?.filter((event) => event.workflowExecutionUpdateAcceptedEventAttributes?.protocolInstanceId === updateId).length ?? 0;

for (const [runs, historyEventBudget] of [["one Run", null], ["a chain of Runs", 5]] as const) {
  test(`an input sent again under its content's name is told the first answer by ${runs}, before and after the instance ended`, async () => {
    const id = workflowId("answer-once");
    const program = await boundarySequence("message", true, ["T1", []], ["T2", []]);
    const started = await client.start({ workflowId: id, program, config: { scheduling: Scheduling.Durable, historyEventBudget },
      start: { kind: "start", commandId: "start", instanceId, variables: [] } });
    assert.equal(started.outcome, "committed");
    const send = (stimulus: JsonValue) => client.command(id, stimulus, inputUpdateId("command", stimulus));
    const [first, second] = [completeTask("complete-1", "T1", 1), completeTask("complete-2", "T2", 1)];
    const [one, other] = await Promise.all([send(first), send(first)]);
    assert.equal(one.outcome, "committed");
    assert.deepEqual(other, one, "two callers at once");
    const taken = () => acceptedByLastRun(id, inputUpdateId("command", first));
    if (historyEventBudget !== null) await until("the next Run", taken, (times) => times === 0);
    assert.deepEqual(await send(first), one, "while the instance runs");
    if (historyEventBudget === null) assert.equal(await taken(), 1, "the server joined every repeat to the first Update");
    const last = await send(second);
    assert.equal(last.outcome, "committed");
    assert.equal((await client.result(id)).kind, ResultKind.Ended);
    assert.deepEqual([await send(first), await send(second)], [one, last], "after the end");
    const closed = { outcome: "rejected", code: "workflow-closed", revision: null };
    assert.deepEqual([await client.command(id, first), await send(completeTask("complete-1", "T2", 1))], [closed, closed],
      "an input without a name, and other content under the command identifier");
    await replayClosedRuns(id, await chainHistories(environment.client, id));
  });
}

test("a Run that continued as new answers the input it took when that is sent to it again, and finds no other", async () => {
  const id = workflowId("answered-by-its-run");
  const program = await boundarySequence("message", true, ["T1", []], ["T2", []]);
  await client.start({ workflowId: id, program, config: { scheduling: Scheduling.Durable, historyEventBudget: 5 },
    start: { kind: "start", commandId: "start", instanceId, variables: [] } });
  const [first, second] = [completeTask("complete-1", "T1", 1), completeTask("complete-2", "T2", 1)];
  const chain = environment.client.workflow.getHandle(id);
  // The Run that takes the input is the current one of the call, which a rollover due since the start may have replaced already.
  const answer = await client.command(id, first, inputUpdateId("command", first));
  assert.equal(answer.outcome, "committed");
  let took: string | undefined;
  for (let runId: string | undefined = (await until("the next Run", () => chain.describe(), ({ raw, runId: current }) =>
    raw.workflowExecutionInfo?.firstRunId !== current)).raw.workflowExecutionInfo?.firstRunId ?? undefined; took === undefined && runId;) {
    const { events } = await environment.client.workflow.getHandle(id, runId).fetchHistory();
    if (events?.some((event) => event.workflowExecutionUpdateAcceptedEventAttributes?.protocolInstanceId === inputUpdateId("command", first))) took = runId;
    runId = events?.at(-1)?.workflowExecutionContinuedAsNewEventAttributes?.newExecutionRunId ?? undefined;
  }
  await until("the end of the Run that took the input", () => environment.client.workflow.getHandle(id, took).describe(), ({ status }) => status.name === "CONTINUED_AS_NEW");
  const run = environment.client.workflow.getHandle(id, took);
  const again = await run.startUpdate("command", { args: [first], updateId: inputUpdateId("command", first), waitForStage: "ACCEPTED" });
  assert.deepEqual(await again.result(), answer);
  await assert.rejects(run.startUpdate("command", { args: [second], updateId: inputUpdateId("command", second), waitForStage: "ACCEPTED" }), WorkflowNotFoundError);
  await assert.rejects(run.getUpdateHandle(inputUpdateId("command", second)).result(), WorkflowNotFoundError);
  assert.equal((await client.command(id, second, inputUpdateId("command", second))).outcome, "committed", "the client goes on to the Run that is current");
  finished.push(id);
});

test("Temporal forgets the Update ID of an input the validator refused, so the same input may commit later in the Run", async () => {
  const id = workflowId("refused-then-committed");
  const program = await boundarySequence("message", true, ["T1", []], ["T2", []]);
  await client.start({ workflowId: id, program, config: { scheduling: Scheduling.Durable, historyEventBudget: null },
    start: { kind: "start", commandId: "start", instanceId, variables: [] } });
  const send = (stimulus: JsonValue) => client.command(id, stimulus, inputUpdateId("command", stimulus));
  const early = completeTask("complete-2", "T2", 1);
  assert.equal((await send(early)).outcome, "rejected");
  assert.equal((await send(completeTask("complete-1", "T1", 1))).outcome, "committed");
  assert.equal((await send(early)).outcome, "committed");
  finished.push(id);
});

test("chain handoff mid-population: Multi-Instance bodies continue as new with the kernel's canonical result", async () => {
  // PC-MI-04 and PC-MI-05: the body's slots, instance scopes and counters cross every handoff, and each Run replays.
  for (const path of [
    "scenarios/open-rows/multi-instance-sub-process/parallel-sixteen-bodies-reversed.scenario.json",
    "scenarios/open-rows/multi-instance-sub-process/sequential-two-bodies.scenario.json",
  ]) {
    const { program, scenario } = await retainedCase(path);
    const prefix = workflowId("mi-chain");
    const hosted = await runScenario(program, wire(scenario), { client, workflowIdPrefix: prefix, historyEventBudget: 12 });
    assert.equal(firstDisagreement(wire(hosted), wire(runKernelScenario(program, scenario))), null, path);
    let runs = 0;
    for (let runId: string | undefined = undefined; ; runs += 1) {
      const history = await environment.client.workflow.getHandle(`${prefix}-1`, runId).fetchHistory();
      await replayHistory(history, `${prefix}-1`);
      runId = history.events?.[0]?.workflowExecutionStartedEventAttributes?.continuedExecutionRunId ?? undefined;
      if (runId === undefined || runId === "") break;
    }
    assert.ok(runs > 0, `${path}: the chain continued as new at least once`);
  }
});

/** A population of its own with the Timer start scenario registered once per `registrations` request ID. */
async function timerPopulation(...registrations: readonly string[]) {
  const { program, scenario } = await retainedCase("scenarios/timer-start-event/scenario.json");
  const config = durable(scenario);
  const name = `witness-${randomUUID()}`;
  const population = await createdPopulation(environment.client, taskQueue, name, config);
  const deployments = [];
  for (const request of registrations) {
    const answer = await population.registerDeployment({ deploymentRequestId: request, label: null, digest: request, program });
    if (!("deploymentId" in answer)) throw new Error(`deployment refused: ${answer.refused}`);
    deployments.push(answer);
  }
  return { name, config, population, deployments, program, scenario };
}

/** The firing of the PT1S Timer start's first occurrence of `deployment`, counted from its deploy time. */
function firstFiring(name: string, config: HostConfig, deployment: Readonly<{ deploymentId: number; deployedAtMs: number }>) {
  return { population: name, config, deploymentId: deployment.deploymentId, startEvent: "TimerStart_PT1S", dueMs: deployment.deployedAtMs + 1_000 };
}

async function firedAnswer(schedules: ScheduleClient, scheduleId: string): Promise<CommandAnswer> {
  const taken = await until("the Schedule's action", () => schedules.describe(scheduleId),
    (stored) => (stored?.recentWorkflowIds.length ?? 0) > 0);
  const firingId = taken?.recentWorkflowIds[0] ?? "";
  const outcome = await until("the firing's answer", () => schedules.firing(firingId), (read) => read?.kind === "answered");
  if (outcome?.kind !== "answered") throw new Error("the firing did not answer");
  return outcome.answer;
}

test("schedule start: a one-shot Schedule fires the Timer start's occurrence through the population", async () => {
  const { name, config, deployments: [deployment], scenario } = await timerPopulation("v1");
  if (deployment === undefined) throw new Error("no deployment");
  const schedules = new ScheduleClient(environment.client, taskQueue);
  const scheduleId = workflowId("schedule");
  const firing = firstFiring(name, config, deployment);
  // The occurrence is due one second after the deploy; the action fires at the next whole second, after the create.
  assert.equal(await schedules.create({ scheduleId, firing, memo: { witness: scheduleId } }), ScheduleCreation.Created);
  try {
    const answer = await firedAnswer(schedules, scheduleId);
    const instanceId = timerInstanceId(firing.deploymentId, firing.startEvent, firing.dueMs);
    assert.deepEqual(answer.resolution, {
      kind: "fanOut",
      entries: [{ kind: "started", instanceId, deploymentId: firing.deploymentId, version: 1, startEvent: firing.startEvent }],
    });
    const id = processInstanceWorkflowId(name, instanceId);
    await until("the started instance", () => client.hostView(id), hasUserTask("UserTask_AfterTimer"));
    const complete = stimulus(scenario, 1) as Readonly<Record<string, JsonValue>>;
    const occurrence = complete["occurrence"] as Readonly<Record<string, JsonValue>>;
    assert.equal((await client.command(id, { ...complete, occurrence: { ...occurrence, processInstanceId: instanceId } })).outcome,
      "committed");
    assert.equal((await client.result(id)).kind, ResultKind.Ended);
    finished.push(id);
    const refired = await environment.client.workflow.execute(timerFiringWorkflowType, {
      workflowId: workflowId("refire"), taskQueue, args: [firing],
    }) as CommandAnswer;
    assert.deepEqual(refired.resolution, { kind: "rejected", code: "timer-start-occurrence-consumed" },
      "a second firing of a consumed occurrence starts nothing");
  } finally {
    await schedules.delete(scheduleId);
  }
});

test("schedule superseded: a Schedule of a deployment a redeploy superseded fires and starts nothing", async () => {
  const { name, config, population, deployments: [deployment], program } = await timerPopulation("v1");
  if (deployment === undefined) throw new Error("no deployment");
  const schedules = new ScheduleClient(environment.client, taskQueue);
  const scheduleId = workflowId("superseded");
  const firing = firstFiring(name, config, deployment);
  assert.equal(await schedules.create({ scheduleId, firing, memo: { witness: scheduleId } }), ScheduleCreation.Created);
  try {
    const redeployed = await population.registerDeployment({ deploymentRequestId: "v2", label: null, digest: "v2", program });
    assert.ok("deploymentId" in redeployed && redeployed.deploymentId > deployment.deploymentId);
    assert.deepEqual((await firedAnswer(schedules, scheduleId)).resolution, { kind: "rejected", code: "timer-start-superseded" });
    const instanceId = timerInstanceId(firing.deploymentId, firing.startEvent, firing.dueMs);
    assert.equal(await client.describe(processInstanceWorkflowId(name, instanceId)), null);
  } finally {
    await schedules.delete(scheduleId);
  }
});

test("schedule failed: a firing the population refuses before acceptance leaves its action taken and its Schedule paused", async () => {
  const { name, config, deployments: [deployment] } = await timerPopulation("v1");
  if (deployment === undefined) throw new Error("no deployment");
  const schedules = new ScheduleClient(environment.client, taskQueue);
  const scheduleId = workflowId("failed-firing");
  // A caller under another configuration than the population's own is refused for good, so the firing Workflow fails.
  const firing = firstFiring(name, { ...config, historyEventBudget: 5_000 }, deployment);
  const memo = { witness: scheduleId };
  assert.equal(await schedules.create({ scheduleId, firing, memo }), ScheduleCreation.Created);
  try {
    const stored = await until("the pause after the failure", () => schedules.describe(scheduleId), (read) => read?.paused === true);
    assert.ok(stored !== null);
    const assessment = assessSchedule(stored, {
      scheduleId, dueAtEpochMs: firing.dueMs, taskQueue, memo,
      workflowIdBase: timerFiringWorkflowId(name, firing.deploymentId, firing.startEvent, firing.dueMs),
    });
    assert.ok(assessment.phase === SchedulePhase.Started && assessment.paused, JSON.stringify(assessment));
    assert.equal((await schedules.firing(assessment.workflowId))?.kind, "failed");
    const instanceId = timerInstanceId(firing.deploymentId, firing.startEvent, firing.dueMs);
    assert.equal(await client.describe(processInstanceWorkflowId(name, instanceId)), null);
  } finally {
    await schedules.delete(scheduleId);
  }
});

test("two live Schedules of one date begin one instance; what the server keeps of each is read", async (t) => {
  const { name, config, deployments: [deployment] } = await timerPopulation("v1");
  if (deployment === undefined) throw new Error("no deployment");
  const schedules = new ScheduleClient(environment.client, taskQueue);
  const firing = firstFiring(name, config, deployment);
  const both = [workflowId("twin-one"), workflowId("twin-two")];
  const actionAtMs = Math.ceil(firing.dueMs / 1_000) * 1_000;
  const made = await Promise.all(both.map(async (scheduleId) => await schedules.create({ scheduleId, firing, memo: { witness: scheduleId } })));
  t.diagnostic(`READING created ${made.join(", ")} ${actionAtMs - Date.now()} ms before the action`);
  try {
    await until("a firing of one of them", async () => await Promise.all(both.map(async (scheduleId) => await schedules.describe(scheduleId))),
      (read) => read.some((stored) => (stored?.recentWorkflowIds.length ?? 0) > 0));
    await until("a time in which the other would fire", async () => Date.now(), (now) => now > actionAtMs + 10_000);
    for (const scheduleId of both) {
      const stored = await schedules.describe(scheduleId);
      assert.ok(stored !== null);
      const expected = { scheduleId, dueAtEpochMs: firing.dueMs, taskQueue, memo: { witness: scheduleId },
        workflowIdBase: timerFiringWorkflowId(name, firing.deploymentId, firing.startEvent, firing.dueMs) };
      const [now, later] = [assessSchedule(stored, expected), assessSchedule({ ...stored, observedAtEpochMs: actionAtMs + 600_000 }, expected)];
      t.diagnostic(`READING ${scheduleId}: ${JSON.stringify({ paused: stored.paused, ...counters(stored), now, tenMinutesLater: later })}`);
    }
    const instanceId = timerInstanceId(firing.deploymentId, firing.startEvent, firing.dueMs);
    assert.ok(await client.describe(processInstanceWorkflowId(name, instanceId)) !== null, "the date's one instance");
  } finally {
    for (const scheduleId of both) await schedules.delete(scheduleId);
  }
});

/** What the server keeps of the one action, as `assessSchedule` reads it. */
const unspent = { remainingActions: 1, actionsTaken: 0, actionsMissed: 0, actionsSkipped: 0, nextActionEpochMs: [], recentWorkflowIds: [], runningWorkflowIds: [] };

function counters(stored: StoredSchedule | null) {
  assert.ok(stored !== null);
  const { remainingActions, actionsTaken, actionsMissed, actionsSkipped, nextActionEpochMs, recentWorkflowIds, runningWorkflowIds } = stored;
  return { remainingActions, actionsTaken, actionsMissed, actionsSkipped, nextActionEpochMs, recentWorkflowIds, runningWorkflowIds };
}

test("schedule lapsed: a Schedule created after its instant, or paused across it, keeps its action unspent and never fires", async () => {
  const { name, config, deployments: [deployment] } = await timerPopulation("v1");
  if (deployment === undefined) throw new Error("no deployment");
  const schedules = new ScheduleClient(environment.client, taskQueue);
  const scheduleId = workflowId("lapsed");
  const dueMs = Math.ceil(Date.now() / 1_000) * 1_000 + 5_000;
  const request = { scheduleId, firing: { ...firstFiring(name, config, deployment), dueMs }, memo: { witness: scheduleId } };
  assert.equal(await schedules.create({ ...request, paused: true }), ScheduleCreation.Created);
  try {
    assert.equal(await schedules.create(request), ScheduleCreation.AlreadyExists, "the held identifier refuses a late create");
    const held = await schedules.describe(scheduleId);
    assert.deepEqual([held?.paused, held?.nextActionEpochMs], [true, [dueMs]]);
    await until("the instant", async () => Date.now(), (now) => now > dueMs + 2_000);
    // Nothing wakes a paused Schedule at its instant; another pause does, and it then skips the time that passed.
    await schedules.pause(scheduleId);
    const across = await until("the passed instant", () => schedules.describe(scheduleId), (stored) => stored?.nextActionEpochMs.length === 0);
    assert.deepEqual([across?.paused, counters(across)], [true, unspent]);

    await schedules.delete(scheduleId);
    assert.equal(await until("the freed identifier", () => schedules.create(request), (created) => created === ScheduleCreation.Created),
      ScheduleCreation.Created);
    const late = await schedules.describe(scheduleId);
    assert.deepEqual([late?.paused, counters(late)], [false, unspent]);
    await until("a time in which it could fire", async () => Date.now(), (now) => now > dueMs + 10_000);
    assert.deepEqual(counters(await schedules.describe(scheduleId)), unspent);
  } finally {
    await schedules.delete(scheduleId);
  }
});

/** A read program of one Definitions document in the `urn:calls` namespace, whose unprefixed Calls name its processes. */
async function callsProgram(body: string): Promise<JsonValue> {
  const read = await readKernelProgram({
    bytes: new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?><bpmn:definitions
      xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" id="Definitions" targetNamespace="urn:calls">${body}</bpmn:definitions>`),
    overlay: null, profile: "witness-profile", limits: { maxBytes: 1024 * 1024 },
  }, kernelProfileOptions([]));
  if (read.kind === "refused") throw new Error(`kernel reader refused ${read.code}`);
  return wire(read.program);
}

const caller = (calledElement: string): Promise<JsonValue> => callsProgram(`<bpmn:process id="Caller" isExecutable="true">
  <bpmn:startEvent id="Start"/><bpmn:callActivity id="Call" calledElement="${calledElement}"/><bpmn:endEvent id="End"/>
  <bpmn:sequenceFlow id="f1" sourceRef="Start" targetRef="Call"/><bpmn:sequenceFlow id="f2" sourceRef="Call" targetRef="End"/>
</bpmn:process>`);

/** Kernel admission of `program` assembled, as the next deployment, with `registered` (the engine API's classification). */
function assembledRefusal(registered: readonly Readonly<{ deploymentId: number; program: JsonValue }>[], program: JsonValue): string | null {
  const deploymentId = Math.max(...registered.map((deployment) => deployment.deploymentId)) + 1;
  const assembled = assembleProgram([...registered, { deploymentId, program }].map((deployment) =>
    ({ deploymentId: deployment.deploymentId, program: deployment.program as KernelJson })), deploymentId);
  const decoded = decodeProgram(wire(assembled));
  if (!decoded.ok) throw new Error(decoded.refusal);
  return admit(decoded.value);
}

test("deployments: the ingress lists its registered programs, so a Call only deployment 1 answers is found from deployment 2", async () => {
  const callee = await callsProgram(`<bpmn:process id="Callee" isExecutable="true">
    <bpmn:startEvent id="Start"/><bpmn:endEvent id="End"/><bpmn:sequenceFlow id="f" sourceRef="Start" targetRef="End"/>
  </bpmn:process>`);
  const population = await createdPopulation(environment.client, taskQueue, `witness-${randomUUID()}`, { scheduling: Scheduling.Durable, historyEventBudget: null });
  assert.deepEqual(await population.deployments(), []);
  assert.ok("deploymentId" in await population.registerDeployment({ deploymentRequestId: "callee", label: null, digest: "callee", program: callee }));
  const missing = await caller("Nowhere");
  assert.deepEqual(await population.registerDeployment({ deploymentRequestId: "missing", label: null, digest: "missing", program: missing }),
    { refused: "work.call.calledProcessMissing", earlier: { refused: "work.call.calledProcessMissing" } }, "its record holds the refusal");
  const registered = await population.deployments();
  assert.deepEqual(registered, [{ deploymentId: 1, program: callee }], "a refused request takes an ordinal but is no deployment");
  const crossing = await caller("Callee");
  const own = decodeProgram(crossing);
  assert.ok(own.ok);
  assert.equal(admit(own.value), "work.call.calledProcessMissing", "deployment 2's own document cannot bind the Call");
  assert.equal(assembledRefusal(registered, crossing), null, "deployment 1's Callee answers it once assembled");
  assert.equal(assembledRefusal(registered, missing), "work.call.calledProcessMissing", "a Call nothing answers stays missing");
});

/**
 * A Script Task whose result is a fresh random draw, shown as the next User Task's input, read under the
 * `cibseven-2.2.0` profile that admits JavaScript Scripts (CIB-EXT-0048). Evaluating the Script again would draw
 * another value with near certainty, so an equal value after recovery is the reuse of the committed one.
 */
const drawXml = `<?xml version="1.0" encoding="UTF-8"?><bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL"
  xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="Definitions" targetNamespace="urn:script-recovery">
  <bpmn:process id="Draw" isExecutable="true">
    <bpmn:startEvent id="Start"/>
    <bpmn:scriptTask id="Script_Draw" scriptFormat="javascript" camunda:resultVariable="draw">
      <bpmn:script>Math.floor(Math.random() * 2147483647)</bpmn:script>
    </bpmn:scriptTask>
    <bpmn:userTask id="UserTask_Inspect"><bpmn:extensionElements><camunda:inputOutput>
      <camunda:inputParameter name="shown">\${draw}</camunda:inputParameter>
    </camunda:inputOutput></bpmn:extensionElements></bpmn:userTask>
    <bpmn:endEvent id="End"/>
    <bpmn:sequenceFlow id="f1" sourceRef="Start" targetRef="Script_Draw"/>
    <bpmn:sequenceFlow id="f2" sourceRef="Script_Draw" targetRef="UserTask_Inspect"/>
    <bpmn:sequenceFlow id="f3" sourceRef="UserTask_Inspect" targetRef="End"/>
  </bpmn:process>
</bpmn:definitions>`;

function shownDraw(snapshot: HostSnapshot): JsonValue {
  const task = snapshot.view?.openWaits.find((wait) => wait.id.elementId === "UserTask_Inspect")?.userTask;
  const inputs = (task as Readonly<{ inputs?: ReadonlyArray<Readonly<{ name: string; value: JsonValue }>> }> | undefined)?.inputs;
  const shown = inputs?.find((input) => input.name === "shown");
  if (shown === undefined) throw new Error("the User Task shows no draw");
  return shown.value;
}

test("script recovery: a replacement Worker reuses the committed Script result instead of evaluating it again", async () => {
  const read = await readKernelProgram({
    bytes: new TextEncoder().encode(drawXml), overlay: null, profile: "cibseven-2.2.0",
    limits: { maxBytes: 1024 * 1024 },
  }, await profileOptions("cibseven-2.2.0"));
  if (read.kind === "refused") throw new Error(`kernel reader refused ${read.code}`);
  const id = workflowId("script");
  const start = { kind: "start", commandId: "start", instanceId: "Draw_1", variables: [] };
  const config: HostConfig = { scheduling: Scheduling.Durable, historyEventBudget: null };
  assert.equal((await client.start({ workflowId: id, program: wire(read.program), config, start })).outcome, "committed");
  const drawn = shownDraw(await until("the Script's result", () => client.hostView(id), hasUserTask("UserTask_Inspect")));

  // The replacement holds no cached Workflow state, so its first task rebuilds the instance from the history alone.
  worker.shutdown();
  await running;
  await startWorker();
  assert.deepEqual(shownDraw(await client.hostView(id)), drawn);
  const complete = { kind: "command", commandId: "complete-inspect",
    occurrence: { processInstanceId: "Draw_1", elementId: "UserTask_Inspect", activation: 1 },
    action: { kind: "completeUserTask", values: [] } };
  assert.equal((await client.command(id, complete)).outcome, "committed");
  assert.equal((await client.result(id)).kind, ResultKind.Ended);
  const history = await environment.client.workflow.getHandle(id).fetchHistory();
  const evaluations = history.events?.filter((event) =>
    event.activityTaskScheduledEventAttributes?.activityType?.name === "evaluateScript") ?? [];
  assert.equal(evaluations.length, 1, "the Script was evaluated once, by its recorded Activity, and never inside the Workflow");
  finished.push(id);
});

test("replay: every captured history replays deterministically on the same bundle", async () => {
  assert.ok(finished.length >= 4, "the witnesses above recorded their histories");
  for (const id of finished) await replayHistory(await environment.client.workflow.getHandle(id).fetchHistory(), id);
});

test("the scenario runner on external scheduling returns the kernel's canonical result", async () => {
  for (const path of [
    "scenarios/configured-task/scenario.json",
    "scenarios/activity-boundary-timer/deadline-wins.scenario.json",
    "scenarios/activity-boundary-timer/activity-wins.scenario.json",
    "scenarios/intermediate-catch-message/scenario.json",
  ]) {
    const { program, scenario } = await retainedCase(path);
    const hosted = await runScenario(program, wire(scenario), { client, workflowIdPrefix: workflowId("scenario") });
    assert.equal(firstDisagreement(wire(hosted), wire(runKernelScenario(program, scenario))), null, path);
  }
});
