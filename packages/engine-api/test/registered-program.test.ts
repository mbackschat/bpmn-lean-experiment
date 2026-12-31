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
  EnginePopulationCommandStatus,
  EnginePopulationResolutionKind,
  EngineTimerStartOccurrencesStatus,
  compileBpmnDefinition,
  createBpmnDefinitionSchedule,
  engineDefinitionMessageStartWorkflowId,
  engineDeploymentRequestId,
  engineDeploymentScope,
  holdBpmnDefinitionSchedule,
  inspectBpmnDefinitionSchedule,
  listEngineTimerStartOccurrences,
  pauseBpmnDefinitionSchedule,
  prepareBpmnDefinitionMessageStart,
  prepareBpmnDefinitionVersionStart,
  publishEngineMessage,
  recoverBpmnDefinitionSchedule,
  registerEngineDeployment,
  startBpmnDefinitionMessageStart,
  startBpmnDefinitionVersion,
  startPreparedBpmnDefinitionVersion,
  type EngineHost,
  type EngineProfile,
} from "@bpmn-lean/engine-api";
import { createMemoryEngineHost } from "@bpmn-lean/engine-api/testing";
import { cibProfile, deployed, limits, scenarioBytes, sha256, standardProfile, testHost, testPopulation } from "./support.ts";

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
      assert.match(answer.failure.evidence, /^The engine now compiles the definition version to another program.*Deploy the document again/u);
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
  assert.equal(await started(host), null);
});

// The record's identifier is the version's whole identity, so what it holds is the version, under the program of an older engine.
test("a changed engine learns that the version is registered, by the record alone, and its starts say what changed", async () => {
  const host = testHost();
  const request = await stored(host, "user-task-preserved-notation/process.bpmn");
  const first = await registerEngineDeployment(request);
  assert.equal(first.status, EngineDeploymentStatus.Registered);
  const changed = { ...request, profile: changedProfile };
  assert.deepEqual(await registerEngineDeployment(changed), first);
  const start = await prepareBpmnDefinitionVersionStart(changed);
  assert.equal(start.status === EngineDefinitionStartStatus.Rejected && start.failure.code, programChanged);
  const reading = (deployment: EngineHost["population"]["deployment"]) =>
    registerEngineDeployment({ ...changed, host: { ...host, population: { ...host.population, deployment } } });
  const conflict = "host.population.deploymentRequestConflict";
  const refused = await reading(async (deploymentRequestId) =>
    ({ deploymentRequestId, digest: "older", answer: { refused: "deployment.messageStartName" } }));
  assert.equal(refused.status === EngineDeploymentStatus.Refused && refused.failure.code, "deployment.messageStartName");
  const unread = await reading(async () => null);
  assert.equal(unread.status === EngineDeploymentStatus.Undecided && unread.failure.code, conflict);
  await assert.rejects(reading(() => Promise.reject(new Error("the registry could not be read"))), /could not be read/u);
});

// The first answer may be lost and the engine changed before the registration is asked for again.
test("an engine that compiles a registered version no more learns its registration, and decides nothing about one it finds no record of", async () => {
  const host = testHost();
  const profile = await cibProfile();
  const bytes = await scenarioBytes("open-rows/conditional-start-compositions/large-order.bpmn");
  const compiled = await compileBpmnDefinition({ bytes, sourceId: "stored", profile, limits });
  if (compiled.status !== EngineDefinitionCompilationStatus.Accepted) throw new Error("not admitted");
  const request = { host, bytes, sourceId: "stored", expectedSha256: await sha256(bytes), profile,
    expectedProcessId: compiled.definition.ref.definitionKey, version: 1, limits };
  const newer = { ...request, profile: { ...profile, relations: profile.relations.filter((relation) => relation !== "CIB-EXT-0044") } };
  const told = async (sent: typeof request) => {
    const answer = await registerEngineDeployment(sent);
    return "failure" in answer ? [answer.status, answer.failure.code] : [answer.status];
  };
  assert.deepEqual(await told(newer), ["unproducible", "definitionCompilationRejected"]);
  assert.deepEqual(await host.population.deployments(), []);
  const first = await registerEngineDeployment(request);
  assert.equal(first.status, EngineDeploymentStatus.Registered);
  assert.deepEqual(await registerEngineDeployment(newer), first);
  assert.deepEqual(await registerEngineDeployment({ ...request, limits: { ...limits, maxBytes: 10 } }), first, "nor does a reading limit hide it");
  assert.deepEqual(await told({ ...newer, version: 2 }), ["unproducible", "definitionCompilationRejected"], "another version is another registration");
  const damaged = Uint8Array.from([...bytes, 32]);
  assert.deepEqual(await told({ ...request, bytes: damaged }), ["integrityFailure", "definitionCompilationRejected"], "damaged bytes stay a fault of their own");
  const reading = (deployment: EngineHost["population"]["deployment"]) => ({ ...newer, host: { ...host, population: { ...host.population, deployment } } as typeof host });
  assert.deepEqual(await told(reading(async (deploymentRequestId) =>
    ({ deploymentRequestId, digest: "older", answer: { refused: "deployment.messageStartName" } }))), ["refused", "deployment.messageStartName"]);
  await assert.rejects(told(reading(() => Promise.reject(new Error("the registry could not be read")))), /could not be read/u);
});

test("another version, source or overlay is another registration, so a conflict never answers for it", async () => {
  const request = await stored(testHost(), "user-task-preserved-notation/process.bpmn");
  const { definition } = await admitted(await deployed(request));
  const identifiers = [definition, { ...definition, profile: "other" }, { ...definition, sourceOverlay: { id: "overlay", sha256: "0" } },
    ...[{ definitionKey: "other" }, { version: 2 }, { sha256: "0" }].map((part) => ({ ...definition, ref: { ...definition.ref, ...part } }))]
    .map(engineDeploymentRequestId);
  assert.equal(new Set(identifiers).size, identifiers.length);
});

/** A prepared direct start of `request`, or the test ends. */
async function admitted(request: Parameters<typeof prepareBpmnDefinitionVersionStart>[0]) {
  const prepared = await prepareBpmnDefinitionVersionStart(request);
  return prepared.status === EngineDefinitionStartStatus.Admitted ? prepared : assert.fail("not admitted");
}

for (const profile of [standardProfile, changedProfile]) {
  test(`a dispatch takes only the deployment of its own version, of ${profile === standardProfile ? "the same" : "another"} program, and reads nothing to judge it`, async () => {
    const host = testHost();
    const first = await deployed(await stored(host, "user-task-preserved-notation/process.bpmn"));
    const prepared = await admitted(first);
    const other = await admitted(await deployed({ ...first, version: 2, profile }));
    const elsewhere = await admitted(await deployed({ ...first, host: createMemoryEngineHost({ taskQueue: "elsewhere", now: () => 1_000 }) }));
    const unreadable = { ...host.population, deployment: () => Promise.reject(new Error("the registry could not be read")) };
    for (const { deployment } of [other, elsewhere]) {
      const answer = await startPreparedBpmnDefinitionVersion({
        ...first, host: { ...host, population: unreadable }, expectedIntent: prepared.intent, deployment });
      assert.equal(answer.status === EngineDefinitionStartStatus.IntegrityFailure && answer.failure.code, "startDeploymentMismatch");
    }
    assert.equal(await started(host), null);
  });
}

test("a start runs the request it was called with, whatever becomes of the caller's object", async () => {
  const host = testHost();
  const first = await deployed(await stored(host, "user-task-preserved-notation/process.bpmn"));
  await deployed({ ...first, version: 2, profile: changedProfile });
  const other = testHost();
  /** Calls `operation` and then lets its request name the second version on a host that holds none. */
  const changing = async <Q extends object, A>(operation: (request: Q) => Promise<A>, request: Q): Promise<A> => {
    const input = { ...request };
    const answer = operation(input);
    Object.assign(input, { version: 2, host: other, deployment: null, expectedByteLength: 0, expectedStarts: [], fromEpochMs: -1, limit: 0 });
    return await answer;
  };
  assert.deepEqual(await changing(registerEngineDeployment, first), await registerEngineDeployment(first));
  const prepared = await changing(prepareBpmnDefinitionVersionStart, first);
  assert.deepEqual(prepared, await admitted(first));
  if (prepared.status !== EngineDefinitionStartStatus.Admitted) return;
  assert.equal((await changing(startPreparedBpmnDefinitionVersion,
    { ...first, expectedIntent: prepared.intent, deployment: prepared.deployment })).status, EngineDefinitionStartStatus.Started);
  assert.equal((await changing(startBpmnDefinitionVersion, { ...first, processInstanceId: "second" })).status, EngineDefinitionStartStatus.Started);

  const timer = await reserved(testHost());
  const listing = { ...timer, fromEpochMs: 0, limit: 1 };
  assert.deepEqual(await changing(listEngineTimerStartOccurrences, listing), await listEngineTimerStartOccurrences(listing));
  assert.deepEqual(await changing(createBpmnDefinitionSchedule, timer), pending(false));
  assert.deepEqual(await changing(pauseBpmnDefinitionSchedule, timer), pending(true));
  assert.deepEqual(await changing(holdBpmnDefinitionSchedule, timer), pending(true));
});

test("a caller cannot change what the in-process registry answers the next one", async () => {
  const host = testHost();
  const first = await deployed(await stored(host, "user-task-preserved-notation/process.bpmn"));
  const { definition } = await admitted(first);
  const requestId = engineDeploymentRequestId(definition);
  const record = await host.population.deployment(requestId);
  const kept = structuredClone(record);
  assert.ok(record !== null);
  Object.assign(record, { digest: "changed" });
  Object.assign(record.answer, { deploymentId: 9 });
  assert.deepEqual(await host.population.deployment(requestId), kept);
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

test("a Message start whose program is not the registered one starts nothing, under no version's deployment", async () => {
  const host = testHost();
  const model = await deployed(await stored(host, "message-start-event/process.bpmn"));
  await deployed({ ...model, version: 2, profile: changedProfile });
  const changed = {
    ...model, profile: changedProfile, commandId: "publication",
    messageStart: { startEventId: "MessageStart_ApprovalRequest", channel: messageChannel },
    workflowId: engineDefinitionMessageStartWorkflowId(testPopulation, "instance"),
  };
  const prepared = await prepareBpmnDefinitionMessageStart(changed);
  if (prepared.status !== EngineDefinitionMessageStartStatus.Admitted) throw new Error("not admitted");
  for (const [version, status, code] of [
    [1, EngineDefinitionMessageStartStatus.Rejected, programChanged],
    [2, EngineDefinitionMessageStartStatus.IntegrityFailure, "startDeploymentMismatch"],
  ] as const) {
    const deployment = await engineDeploymentScope(host, {
      ref: { definitionKey: model.expectedProcessId, version, sha256: model.expectedSha256 }, profile: standardProfile.id, sourceOverlay: null });
    if ("code" in deployment) throw new Error(deployment.code);
    const answer = await startBpmnDefinitionMessageStart({ ...changed, expectedIntent: prepared.intent, deployment });
    assert.deepEqual([answer.status, "failure" in answer && answer.failure.code], [status, code]);
  }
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

/** The one occurrence of the scenario's Timer start, reserved as Schedule `s` before the engine changes. */
async function reserved(host: EngineHost) {
  const model = await deployed(await stored(host, "timer-start-event/process.bpmn"));
  const [start] = model.expectedStarts;
  if (start?.schedule == null) throw new Error("no Timer start");
  return {
    ...model, timerStart: { startEventId: start.startEventId, schedule: start.schedule }, scheduleId: "s", dueAtEpochMs: 2_000,
    processInstanceId: "timer:1:1:15:TimerStart_PT1S:2000",
  };
}

const pending = (paused: boolean) => ({ status: EngineDefinitionScheduleStatus.Pending, paused });
/** What an engine that no longer reads the document, or reads no Timer start in it, has to go on. */
const withoutTimer = { expectedStarts: [], bytes: new Uint8Array() };

test("a Schedule created before the change is still read, recovered and paused", async () => {
  const host = testHost();
  const schedule = await reserved(host);
  assert.deepEqual(await createBpmnDefinitionSchedule(schedule), pending(false));
  const changed = { ...schedule, ...withoutTimer, profile: changedProfile };
  assert.deepEqual(await inspectBpmnDefinitionSchedule(changed), pending(false));
  assert.deepEqual(await recoverBpmnDefinitionSchedule(changed), pending(false));
  assert.equal(host.schedules.created.length, 1);
  assert.deepEqual(await pauseBpmnDefinitionSchedule(changed), pending(true));
});

test("a reserved Schedule the host never got is created as it would have been before the change", async () => {
  const [before, after] = [testHost(), testHost()];
  await createBpmnDefinitionSchedule(await reserved(before));
  assert.deepEqual(await recoverBpmnDefinitionSchedule({ ...await reserved(after), ...withoutTimer, profile: changedProfile }), pending(false));
  assert.deepEqual(after.schedules.created, before.schedules.created);
});

test("a reservation its registration does not explain creates nothing and says so", async () => {
  const host = testHost();
  const schedule = await reserved(host);
  for (const [other, code] of [
    [{ dueAtEpochMs: 3_000 }, EngineDefinitionScheduleIntegrityCode.OccurrenceDrift],
    [{ timerStart: { startEventId: "Other" } }, EngineDefinitionScheduleIntegrityCode.OccurrenceDrift],
    [{ version: 2 }, "definition-not-deployed"],
  ] as const) {
    const answer = await recoverBpmnDefinitionSchedule({ ...schedule, ...other });
    assert.equal("failure" in answer && answer.failure.code, code);
  }
  assert.deepEqual(host.schedules.created, []);
});

test("a stored Schedule that is not the reserved one is drift, and stopping it leaves it running", async () => {
  const host = testHost();
  const schedule = await reserved(host);
  await createBpmnDefinitionSchedule(schedule);
  const asCreated = host.schedules.stored;
  for (const [drift, code] of [
    [{ memo: { intent: "other" } }, EngineDefinitionScheduleIntegrityCode.ScheduleDrift], [{ startAtEpochMs: 9_000 }, EngineDefinitionScheduleIntegrityCode.ScheduleDrift],
    [{ workflowId: "other" }, EngineDefinitionScheduleIntegrityCode.ScheduleDrift], [{ taskQueue: "other" }, EngineDefinitionScheduleIntegrityCode.ScheduleIdTaken],
  ] as const) {
    host.schedules.stored = (created) => ({ ...asCreated(created) ?? assert.fail("no Schedule"), ...drift });
    for (const operation of [inspectBpmnDefinitionSchedule, recoverBpmnDefinitionSchedule, pauseBpmnDefinitionSchedule]) {
      const answer = await operation({ ...schedule, profile: changedProfile });
      assert.equal("failure" in answer && answer.failure.code, code);
      if (operation === pauseBpmnDefinitionSchedule && code === EngineDefinitionScheduleIntegrityCode.ScheduleDrift) assert.match("failure" in answer ? answer.failure.evidence : "", /can still fire/u);
    }
  }
  assert.equal((await host.schedules.describe("s"))?.paused, false);
});

test("the refusal of a changed program claims nothing about what the version started or scheduled before", async () => {
  const host = testHost();
  const schedule = await reserved(host);
  await createBpmnDefinitionSchedule(schedule);
  const refused = await createBpmnDefinitionSchedule({ ...schedule, profile: changedProfile });
  assert.equal(refused.status === EngineDefinitionScheduleStatus.Rejected && refused.failure.code, programChanged);
  assert.doesNotMatch("failure" in refused ? refused.failure.evidence : "", /nothing started/u);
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
  assert.equal(published.status === EnginePopulationCommandStatus.Resolved && published.result.resolution.kind,
    EnginePopulationResolutionKind.FanOut);
});
