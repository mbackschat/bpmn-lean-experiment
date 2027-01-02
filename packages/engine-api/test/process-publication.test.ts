/**
 * Committed publication through an opaque locator: execution and flow-node-occurrence batches from the host's
 * journal-derived pages, only for the definition and instance the caller expects.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  EngineDefinitionStartStatus,
  EnginePublicationStatus,
  EngineStop,
  EngineStopReason,
  engineProcessLocatorForCanonicalProcess,
  observeEngineProcessExecution,
  observeEngineProcessFlowNodeOccurrences,
  observeOpenWork,
  completeWork,
  startBpmnDefinitionVersion,
  type EngineDefinitionIdentity,
  type EngineHost,
} from "@bpmn-lean/engine-api";

import { ChainState, EndedUnreadableError } from "@bpmn-lean/temporal-host/host";

import { deployed, limits, scenarioBytes, sha256, standardProfile, testHost, testPopulation, type TestHost } from "./support.ts";

const locator = engineProcessLocatorForCanonicalProcess(testPopulation, "published");

async function started(): Promise<Readonly<{ host: TestHost; definition: EngineDefinitionIdentity }>> {
  const host = testHost();
  const bytes = await scenarioBytes("user-task-preserved-notation/process.bpmn");
  const start = await startBpmnDefinitionVersion(await deployed({
    host, bytes, sourceId: "approval", expectedSha256: await sha256(bytes), profile: standardProfile,
    expectedProcessId: "Process_SequentialUserTask", version: 4, processInstanceId: "published", initialVariables: [], limits,
  }));
  if (start.status !== EngineDefinitionStartStatus.Started) throw new Error("not started");
  assert.equal(start.definition.ref.version, 4);
  return { host, definition: start.definition };
}

test("the start's journal is one execution batch and one occurrence batch from revision 0", async () => {
  const { host, definition } = await started();
  const execution = await observeEngineProcessExecution({ host, locator, definition, processInstanceId: "published", afterRevision: 0 });
  assert.equal(execution.status, EnginePublicationStatus.Available);
  if (execution.status !== EnginePublicationStatus.Available) return;
  assert.equal(execution.batches.length, 1);
  assert.equal(execution.batches[0]?.commandId, "start:published");
  assert.equal(execution.batches[0]?.fromRevision, 0);
  assert.equal(execution.headRevision, execution.batches[0]?.throughRevision);
  const occurrences = await observeEngineProcessFlowNodeOccurrences({
    host, locator, definition, processInstanceId: "published", afterRevision: 0 });
  assert.equal(occurrences.status, EnginePublicationStatus.Available);
  if (occurrences.status !== EnginePublicationStatus.Available) return;
  assert.ok(occurrences.batches[0]?.transitions.some((transition) =>
    transition.started.some((fact) => fact.occurrence.elementId === "UserTask_Approve")));
  const after = await observeEngineProcessExecution({
    host, locator, definition, processInstanceId: "published", afterRevision: execution.headRevision });
  assert.equal(after.status, EnginePublicationStatus.Available);
  if (after.status !== EnginePublicationStatus.Available) return;
  assert.deepEqual([after.headRevision, after.batches], [execution.headRevision, []]);
});

test("a page that reaches the head carries the committed state at the head; an earlier page carries none", async () => {
  const { host, definition } = await started();
  const work = { host, locator, hostingProcessInstanceId: "published" };
  const [task] = (await observeOpenWork(work) as Extract<Awaited<ReturnType<typeof observeOpenWork>>, { openUserTasks: unknown }>)
    .openUserTasks;
  if (task === undefined) throw new Error("no open task");
  await completeWork({ ...work, completion: { commandId: "complete", taskId: task.id, values: [] } }, Infinity);
  const request = { host, locator, definition, processInstanceId: "published", afterRevision: 0 };
  const first = await observeEngineProcessExecution({ ...request, limit: 1 });
  assert.equal(first.status, EnginePublicationStatus.Available);
  if (first.status !== EnginePublicationStatus.Available) return;
  assert.equal(first.current, null);
  const rest = await observeEngineProcessExecution({ ...request, afterRevision: first.batches[0]!.throughRevision });
  assert.equal(rest.status, EnginePublicationStatus.Available);
  if (rest.status !== EnginePublicationStatus.Available) return;
  assert.equal(rest.current?.revision, rest.headRevision);
  assert.equal(rest.current?.state.status, "completed");
  assert.equal(rest.current?.state.instanceId, "published");
});

test("the state at the head tells why an instance stopped without an end, and nothing of one that goes on or ended", async () => {
  const { host, definition } = await started();
  const { processes } = host;
  const halt = { commandId: "host:population", outcome: "unsupported", code: "host.population.registrationCapacity" };
  const stopped = async (chain: ChainState, halted: typeof halt | null = null) => {
    const shown: EngineHost["processes"] = {
      start: (request) => processes.start(request), command: (...given) => processes.command(...given), deliver: (...given) => processes.deliver(...given),
      release: (...given) => processes.release(...given),
      observation: (id) => processes.observation(id), taskObservation: (...given) => processes.taskObservation(...given), publication: (...given) => processes.publication(...given), failing: (taskQueue) => processes.failing(taskQueue), instancesSince: (...given) => processes.instancesSince(...given), endedSince: (...given) => processes.endedSince(...given), startVerdict: (workflowId) => processes.startVerdict(workflowId), retentionMs: () => processes.retentionMs(),
      describe: async (id) => ({ ...(await processes.describe(id))!, chain }),
      hostView: async (id) => ({ ...await processes.hostView(id), halt: halted }),
    };
    const read = await observeEngineProcessExecution({
      host: { ...host, processes: shown }, locator, definition, processInstanceId: "published", afterRevision: 0 });
    if (read.status !== EnginePublicationStatus.Available || read.current === null) return assert.fail(read.status);
    return [read.current.state.status, read.current.stopped, ...(read.current.stopReason === undefined ? [] : [read.current.stopReason])];
  };
  assert.deepEqual(await stopped(ChainState.Running), ["running", undefined]);
  assert.deepEqual(await stopped(ChainState.Running, halt), ["running", EngineStop.StoppedByEngine, EngineStopReason.WaitingInstancesFull], "its chain runs on for the Signals it owes");
  assert.deepEqual(await stopped(ChainState.EndedOutside, halt), ["running", EngineStop.StoppedByEngine, EngineStopReason.WaitingInstancesFull]);
  for (const [code, reason] of [["host.population.addressKeyCapacity", EngineStopReason.WaitedAddressesFull], ["host.population.registryShardFull", EngineStopReason.RecordPartFull],
    ["host.capacity.continuation", EngineStopReason.RecordPartFull], ["host.population.registrationSuperseded", EngineStopReason.EarlierEntry],
    ["host.population.instanceIdentityBound", EngineStopReason.IdentityTooLong]] as const) {
    assert.deepEqual((await stopped(ChainState.Ended, { ...halt, code })).slice(1), [EngineStop.StoppedByEngine, reason], code);
  }
  for (const code of ["of a later release", "toString"]) assert.deepEqual(await stopped(ChainState.Ended, { ...halt, code }), ["running", EngineStop.StoppedByEngine]);
  assert.deepEqual(await stopped(ChainState.EndedOutside), ["running", EngineStop.EndedOutsideEngine]);
  assert.deepEqual(await stopped(ChainState.Ended), ["running", EngineStop.StoppedUnknown]);
  const work = { host, locator, hostingProcessInstanceId: "published" };
  const open = await observeOpenWork(work);
  if (!("openUserTasks" in open)) return assert.fail(open.status);
  await completeWork({ ...work, completion: { commandId: "complete", taskId: open.openUserTasks[0]!.id, values: [] } }, Infinity);
  assert.deepEqual(await stopped(ChainState.EndedOutside), ["completed", undefined]);
});

test("a publication tells a chain that was terminated and answers no more from one that only fails, and only of the instance it was asked for", async () => {
  const { host, definition } = await started();
  const { processes } = host;
  const failing = (error: Error): EngineHost => ({ ...host, processes: {
    start: (request) => processes.start(request), command: (...given) => processes.command(...given), deliver: (...given) => processes.deliver(...given),
    release: (...given) => processes.release(...given), failing: (taskQueue) => processes.failing(taskQueue), instancesSince: (...given) => processes.instancesSince(...given), endedSince: (...given) => processes.endedSince(...given), startVerdict: (workflowId) => processes.startVerdict(workflowId), retentionMs: () => processes.retentionMs(),
    observation: (id) => processes.observation(id), taskObservation: (...given) => processes.taskObservation(...given), hostView: (id) => processes.hostView(id), describe: (id) => processes.describe(id),
    publication: () => Promise.reject(error),
  } });
  const ended = failing(new EndedUnreadableError("chain", new Error("refused")));
  const request = { locator, definition, processInstanceId: "published", afterRevision: 0 };
  for (const observe of [observeEngineProcessExecution, observeEngineProcessFlowNodeOccurrences]) {
    assert.deepEqual(await observe({ ...request, host: ended }),
      { status: EnginePublicationStatus.Unavailable, stopped: EngineStop.EndedOutsideEngine });
    assert.deepEqual(await observe({ ...request, host: failing(new Error("connection refused")) }), { status: EnginePublicationStatus.Unavailable });
    assert.equal((await observe({ ...request, host: ended, processInstanceId: "other" })).status, EnginePublicationStatus.IntegrityFailure);
  }
});

test("a chain running another definition or instance is an integrity failure; an unknown one is unknown", async () => {
  const { host, definition } = await started();
  const otherProfile = await observeEngineProcessExecution({
    host, locator, definition: { ...definition, profile: "other" }, processInstanceId: "published", afterRevision: 0 });
  assert.equal(otherProfile.status, EnginePublicationStatus.IntegrityFailure);
  const otherInstance = await observeEngineProcessExecution({
    host, locator, definition, processInstanceId: "other", afterRevision: 0 });
  assert.equal(otherInstance.status, EnginePublicationStatus.IntegrityFailure);
  const unknown = await observeEngineProcessExecution({
    host, locator: engineProcessLocatorForCanonicalProcess(testPopulation, "nobody"), definition, processInstanceId: "nobody", afterRevision: 0 });
  assert.deepEqual(unknown, { status: EnginePublicationStatus.Unknown });
});

test("a request changed after the call reads the instance it named then, whole", async () => {
  const { host, definition } = await started();
  const bytes = await scenarioBytes("user-task-preserved-notation/process.bpmn");
  const second = await startBpmnDefinitionVersion({ host, bytes, sourceId: "approval", expectedSha256: await sha256(bytes), profile: standardProfile,
    expectedProcessId: "Process_SequentialUserTask", version: 4, processInstanceId: "second", initialVariables: [], limits });
  assert.equal(second.status, EngineDefinitionStartStatus.Started);
  const request = { host, locator, definition: structuredClone(definition) as { ref: { version: number } } & EngineDefinitionIdentity,
    processInstanceId: "published", afterRevision: 0, limit: 100 };
  const reading = observeEngineProcessExecution(request);
  request.locator = engineProcessLocatorForCanonicalProcess(testPopulation, "second");
  request.host = testHost();
  request.definition.ref.version = 5;
  request.afterRevision = 1_000;
  const read = await reading;
  if (read.status !== EnginePublicationStatus.Available) return assert.fail(read.status);
  assert.deepEqual([read.batches[0]?.commandId, read.current?.state.instanceId], ["start:published", "published"]);
});
