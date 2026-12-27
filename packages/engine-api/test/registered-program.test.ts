/**
 * A definition version runs one program: the one its registration holds. An engine that compiles the stored bytes to
 * another program refuses every fresh start of the version, naming the remedy, while the starts the population makes
 * run the registered program. The changed engine is the same profile identity over other relations, which stands for
 * an update of the compiler or of a profile.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  EngineDefinitionCompilationStatus,
  EngineDefinitionMessageStartStatus,
  EngineDefinitionScheduleIntegrityCode,
  EngineDefinitionScheduleStatus,
  EngineDefinitionStartIntegrityCode,
  EngineDefinitionStartStatus,
  EngineDeploymentStatus,
  EngineMessagePublicationMode,
  EngineMessagePublicationStatus,
  EnginePopulationResolutionKind,
  EngineTimerStartOccurrencesStatus,
  compileBpmnDefinition,
  createBpmnDefinitionSchedule,
  engineDefinitionMessageStartWorkflowId,
  engineDeploymentScope,
  inspectBpmnDefinitionSchedule,
  listEngineTimerStartOccurrences,
  pauseBpmnDefinitionSchedule,
  prepareBpmnDefinitionMessageStart,
  prepareBpmnDefinitionVersionStart,
  publishEngineMessage,
  registerEngineDeployment,
  startBpmnDefinitionMessageStart,
  startBpmnDefinitionVersion,
  startPreparedBpmnDefinitionVersion,
  type EngineHost,
  type EngineProfile,
} from "@bpmn-lean/engine-api";
import { deployed, limits, scenarioBytes, sha256, standardProfile, testHost, testPopulation } from "./support.ts";

const programChanged = "host.deployment.programChanged";
/** The same profile identity as `standardProfile`, compiling to another program. */
const changedProfile: EngineProfile = { ...standardProfile, relations: ["CIB-OP-0016"] };

const messageChannel = {
  kind: "operationMessage",
  interfaceId: "Interface_ProcessMessages",
  interfaceOperationId: "Operation_ReceiveApprovalRequest",
  messageId: "Message_ApprovalRequest",
} as const;

/** The stored `version` of the scenario model at `path`, as a request of any operation under the registering engine. */
async function stored(host: EngineHost, path: string, version = 1) {
  const bytes = await scenarioBytes(path);
  const compiled = await compileBpmnDefinition({ bytes, sourceId: "stored", profile: standardProfile, limits });
  if (compiled.status !== EngineDefinitionCompilationStatus.Accepted) throw new Error(`${path} is not admitted`);
  return {
    host, bytes, sourceId: "stored", expectedSha256: await sha256(bytes), expectedByteLength: bytes.byteLength,
    profile: standardProfile, expectedProcessId: compiled.definition.ref.definitionKey, version,
    expectedStarts: compiled.capabilities.starts, processInstanceId: "instance", initialVariables: [], limits,
  };
}

const started = (host: EngineHost) => host.processes.describe(engineDefinitionMessageStartWorkflowId(testPopulation, "instance"));

/** Models of one process, and of a process with the called process its document carries. */
for (const path of ["user-task-preserved-notation/process.bpmn", "called-process-call-activity/process.bpmn"]) {
  test(`a direct start whose program is not the registered one is refused before anything is stored: ${path}`, async () => {
    const host = testHost();
    const request = await deployed(await stored(host, path));
    assert.equal((await prepareBpmnDefinitionVersionStart(request)).status, EngineDefinitionStartStatus.Admitted);
    const changed = { ...request, profile: changedProfile };
    for (const answer of [await prepareBpmnDefinitionVersionStart(changed), await startBpmnDefinitionVersion(changed)]) {
      assert.equal(answer.status, EngineDefinitionStartStatus.Rejected);
      if (answer.status !== EngineDefinitionStartStatus.Rejected) continue;
      assert.equal(answer.failure.code, programChanged);
      assert.match(answer.failure.evidence, /Deploy the document again/u);
    }
    assert.equal(await started(host), null);
  });
}

test("an old version is judged by its own registration, and the version deployed by the changed engine starts", async () => {
  const host = testHost();
  const old = await deployed(await stored(host, "user-task-preserved-notation/process.bpmn"));
  const current = await deployed({ ...old, version: 2, profile: changedProfile });
  const refused = await startBpmnDefinitionVersion({ ...old, profile: changedProfile });
  assert.equal(refused.status === EngineDefinitionStartStatus.Rejected && refused.failure.code, programChanged);
  assert.equal(await started(host), null);
  assert.equal((await startBpmnDefinitionVersion(current)).status, EngineDefinitionStartStatus.Started);
});

test("a start stored before the change keeps its own refusal, and a registration is never replaced", async () => {
  const host = testHost();
  const request = await deployed(await stored(host, "user-task-preserved-notation/process.bpmn"));
  const prepared = await prepareBpmnDefinitionVersionStart(request);
  if (prepared.status !== EngineDefinitionStartStatus.Admitted) throw new Error("not admitted");
  const changed = { ...request, profile: changedProfile };
  const restarted = await startPreparedBpmnDefinitionVersion({
    ...changed, expectedIntent: prepared.intent, deployment: prepared.deployment });
  assert.equal(restarted.status === EngineDefinitionStartStatus.IntegrityFailure && restarted.failure.code,
    EngineDefinitionStartIntegrityCode.ConstructorDrift);
  const repeated = await registerEngineDeployment(changed);
  assert.equal(repeated.status === EngineDeploymentStatus.Refused && repeated.failure.code, "host.population.deploymentRequestConflict");
  assert.equal(await started(host), null);
});

test("a dispatch is bound to the program its deployment was verified for, and reads nothing to judge it", async () => {
  const host = testHost();
  const first = await deployed(await stored(host, "user-task-preserved-notation/process.bpmn"));
  const prepared = await prepareBpmnDefinitionVersionStart(first);
  const other = await prepareBpmnDefinitionVersionStart(await deployed({ ...first, version: 2, profile: changedProfile }));
  if (prepared.status !== EngineDefinitionStartStatus.Admitted || other.status !== EngineDefinitionStartStatus.Admitted) {
    throw new Error("not admitted");
  }
  const unreadable = { ...host.population, deployment: () => Promise.reject(new Error("the registry could not be read")) };
  const answer = await startPreparedBpmnDefinitionVersion({
    ...first, host: { ...host, population: unreadable }, expectedIntent: prepared.intent, deployment: other.deployment });
  assert.equal(answer.status === EngineDefinitionStartStatus.Rejected && answer.failure.code, programChanged);
  assert.equal(await started(host), null);
});

test("the registered digest judges a start in the engine and is not sent with it", async () => {
  const host = testHost();
  const request = await deployed(await stored(host, "user-task-preserved-notation/process.bpmn"));
  const sent: unknown[] = [];
  const processes: EngineHost["processes"] = Object.assign(Object.create(host.processes), {
    start: (start: Parameters<EngineHost["processes"]["start"]>[0]) => {
      sent.push(start.population);
      return host.processes.start(start);
    },
  });
  assert.equal((await startBpmnDefinitionVersion({ ...request, host: { ...host, processes } })).status, EngineDefinitionStartStatus.Started);
  assert.deepEqual(sent, [{ population: testPopulation, deploymentId: 1 }]);
});

test("a Message start whose program is not the registered one starts nothing", async () => {
  const host = testHost();
  const model = await deployed(await stored(host, "message-start-event/process.bpmn"));
  const changed = {
    ...model, profile: changedProfile, commandId: "publication",
    messageStart: { startEventId: "MessageStart_ApprovalRequest", channel: messageChannel },
    workflowId: engineDefinitionMessageStartWorkflowId(testPopulation, "instance"),
  };
  const prepared = await prepareBpmnDefinitionMessageStart(changed);
  if (prepared.status !== EngineDefinitionMessageStartStatus.Admitted) throw new Error("not admitted");
  const deployment = await engineDeploymentScope(host, {
    ref: { definitionKey: model.expectedProcessId, version: 1, sha256: model.expectedSha256 }, profile: standardProfile.id, sourceOverlay: null });
  if ("code" in deployment) throw new Error(deployment.code);
  const answer = await startBpmnDefinitionMessageStart({ ...changed, expectedIntent: prepared.intent, deployment });
  assert.equal(answer.status === EngineDefinitionMessageStartStatus.Rejected && answer.failure.code, programChanged);
  assert.equal(await started(host), null);
});

test("a Timer start computed from another program lists no occurrence and creates no Schedule", async () => {
  const host = testHost();
  const model = await deployed(await stored(host, "timer-start-event/process.bpmn"));
  const [start] = model.expectedStarts;
  if (start?.schedule == null) throw new Error("no Timer start");
  const timer = { ...model, timerStart: { startEventId: start.startEventId, schedule: start.schedule } };
  const changed = { ...timer, profile: changedProfile };
  const listed = await listEngineTimerStartOccurrences({ ...changed, fromEpochMs: 0, limit: 1 });
  assert.equal(listed.status === EngineTimerStartOccurrencesStatus.Rejected && listed.failure.code, programChanged);
  const created = await createBpmnDefinitionSchedule({ ...changed, scheduleId: "s", dueAtEpochMs: 2_000 });
  assert.equal(created.status === EngineDefinitionScheduleStatus.Rejected && created.failure.code, programChanged);
  assert.deepEqual(host.schedules.created, []);
});

test("a Schedule created before the change is still read and stopped", async () => {
  const host = testHost();
  const model = await deployed(await stored(host, "timer-start-event/process.bpmn"));
  const [start] = model.expectedStarts;
  if (start?.schedule == null) throw new Error("no Timer start");
  const schedule = {
    ...model, timerStart: { startEventId: start.startEventId, schedule: start.schedule }, scheduleId: "s", dueAtEpochMs: 2_000 };
  assert.equal((await createBpmnDefinitionSchedule(schedule)).status, EngineDefinitionScheduleStatus.Pending);
  const changed = { ...schedule, profile: changedProfile };
  for (const read of [await inspectBpmnDefinitionSchedule(changed), await pauseBpmnDefinitionSchedule(changed)]) {
    assert.equal(read.status === EngineDefinitionScheduleStatus.IntegrityFailure && read.failure.code,
      EngineDefinitionScheduleIntegrityCode.ScheduleDrift);
  }
  assert.equal((await host.schedules.describe("s"))?.paused, true);
});

test("a published Message starts the registered program, whatever the engine compiles now", async () => {
  const host = testHost();
  const model = await deployed(await stored(host, "message-start-event/process.bpmn"));
  const published = await publishEngineMessage({
    host, commandId: "publish", message: { kind: "channel", channel: messageChannel },
    definition: { kind: "version", definition: {
      ref: { definitionKey: model.expectedProcessId, version: 1, sha256: model.expectedSha256 }, profile: changedProfile.id, sourceOverlay: null } },
    criteria: [], payload: null, variables: [], businessKey: null, mode: EngineMessagePublicationMode.StartOnly,
  });
  assert.equal(published.status === EngineMessagePublicationStatus.Resolved && published.result.resolution.kind,
    EnginePopulationResolutionKind.FanOut);
});
