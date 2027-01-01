/**
 * Hosted witness that a start description reads the retained start's own verdict over a Temporal server: a committed
 * start is `matching`, while a start the kernel refuses leaves a chain that retains the intent, ends `NotStarted` and is
 * described `notCommitted`, and a retried dispatch of it answers that refusal (#141). And that two Schedules of one date, of which
 * Temporal lets one begin the date's firing Workflow, are both told by that Workflow.
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { fileURLToPath } from "node:url";
import { after, before, test } from "node:test";
import { setTimeout as delay } from "node:timers/promises";

import {
  EngineDefinitionCompilationStatus,
  EngineDefinitionMessageStartStatus,
  EngineDefinitionScheduleStatus,
  EngineDefinitionStartStatus,
  EngineStartDescriptionStatus,
  EngineStartReadinessStatus,
  EngineTimerStartOccurrencesStatus,
  compileBpmnDefinition,
  createBpmnDefinitionSchedule,
  createEngineHostRuntime,
  deleteBpmnDefinitionSchedule,
  describeBpmnDefinitionVersionStart,
  engineDefinitionMessageStartWorkflowId,
  engineDefinitionScheduleId,
  engineProcessWorkflowId,
  inspectBpmnDefinitionSchedule,
  listEngineTimerStartOccurrences,
  prepareBpmnDefinitionMessageStart,
  prepareBpmnDefinitionVersionStart,
  readyBpmnDefinitionMessageStart,
  startPreparedBpmnDefinitionVersion,
  type EngineDefinitionStartRequest,
  type EngineHostRuntime,
} from "@bpmn-lean/engine-api";
import { servesEverything } from "@bpmn-lean/engine-api/testing";
import { setUpEnginePopulation } from "@bpmn-lean/temporal-host/client";
import { createCachedLocalEnvironment } from "@bpmn-lean/temporal-host/testing";
import { createHostWorker } from "@bpmn-lean/temporal-host/worker";

import { cibProfile, deployed, limits, scenarioBytes, sha256, standardProfile } from "./support.ts";

const taskQueue = `bpmn-lean-engine-api-start-${randomUUID()}`;

let environment: Awaited<ReturnType<typeof createCachedLocalEnvironment>>;
let worker: Awaited<ReturnType<typeof createHostWorker>>;
let running: Promise<void>;
let runtime: EngineHostRuntime;

async function startWorker(): Promise<void> {
  worker = await createHostWorker({
    connection: environment.nativeConnection,
    taskQueue,
    scriptTimeoutMs: 1_000,
    effects: [],
  });
  running = worker.run();
}

before(async () => {
  environment = await createCachedLocalEnvironment({
    identity: "bpmn-lean-engine-api-start",
    downloadDirectory: fileURLToPath(new URL("../../../.cache/temporal-cli/", import.meta.url)),
  });
  await startWorker();
  await setUpEnginePopulation(environment.client, taskQueue);
  runtime = createEngineHostRuntime({
    address: environment.address, tls: null, namespace: environment.namespace ?? "default", connectTimeoutMs: 10_000,
    served: servesEverything, taskQueue, reportFailure: () => undefined,
  });
});

after(async () => {
  await runtime.close();
  worker.shutdown();
  await running;
  await environment.teardown();
});

async function request(path: string, processId: string, processInstanceId: string, profile = standardProfile): Promise<EngineDefinitionStartRequest> {
  const bytes = await scenarioBytes(path);
  return deployed({
    host: runtime.host, bytes, sourceId: processId, expectedSha256: await sha256(bytes), profile,
    expectedProcessId: processId, version: 1, processInstanceId, initialVariables: [], limits,
  });
}

async function startAndDescribe(start: EngineDefinitionStartRequest) {
  const prepared = await prepareBpmnDefinitionVersionStart(start);
  if (prepared.status !== EngineDefinitionStartStatus.Admitted) throw new Error("not admitted");
  const started = await startPreparedBpmnDefinitionVersion({ ...start, expectedIntent: prepared.intent, deployment: prepared.deployment });
  const description = await describeBpmnDefinitionVersionStart({
    host: runtime.host, processInstanceId: start.processInstanceId, expectedIntent: prepared.intent });
  const retried = await startPreparedBpmnDefinitionVersion({ ...start, expectedIntent: prepared.intent, deployment: prepared.deployment });
  return { started, description, retried };
}

test("a committed start is described matching", async () => {
  const { started, description, retried } = await startAndDescribe(
    await request("user-task-preserved-notation/process.bpmn", "Process_SequentialUserTask", `committed-${randomUUID()}`));
  assert.equal(description, EngineStartDescriptionStatus.Matching);
  assert.ok(started.status === EngineDefinitionStartStatus.Started && retried.status === EngineDefinitionStartStatus.Started);
  assert.deepEqual([started.found, retried.found], [undefined, true], "only the repeat is told that the engine held the start already");
});

test("the instance holds who started it, and a start under another name, under none or with the name as its own value is not the one that the server holds", async () => {
  const start = await request("open-rows/initiator/process.bpmn", "Process_Initiator", `asked-${randomUUID()}`, await cibProfile());
  const { started, description, retried } = await startAndDescribe({ ...start, starter: "anna" });
  assert.equal(description, EngineStartDescriptionStatus.Matching);
  assert.ok(started.status === EngineDefinitionStartStatus.Started && retried.status === EngineDefinitionStartStatus.Started);
  assert.deepEqual([started.provesStarter, retried.found, retried.provesStarter], [undefined, true, true], "the start that is there already was this person's");
  const { variables } = await runtime.host.processes.observation(engineProcessWorkflowId(runtime.host.population.population, start.processInstanceId)) as unknown as Readonly<{ variables: unknown }>;
  assert.deepEqual(variables, [{ name: "starter", value: { kind: "string", value: "anna" } }]);
  const given = [{ name: "starter", value: { kind: "string" as const, value: "anna" } }];
  for (const asked of [{ starter: "ben" }, { starter: null }, { starter: null, initialVariables: given }]) {
    const other = await prepareBpmnDefinitionVersionStart({ ...start, ...asked });
    assert.ok(other.status === EngineDefinitionStartStatus.Admitted);
    const held = await describeBpmnDefinitionVersionStart({ host: runtime.host, processInstanceId: start.processInstanceId, expectedIntent: other.intent });
    assert.equal(held, EngineStartDescriptionStatus.Divergent);
  }
});

test("an instance that a Message starts holds who sent it, and its repeat is told that it was this person's", async () => {
  const bytes = new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?>
<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="D" targetNamespace="urn:starter"><message id="Order" name="Order"/>
<process id="Ordered" isExecutable="true"><startEvent id="Start" camunda:initiator="starter"><messageEventDefinition id="By" messageRef="Order"/></startEvent><sequenceFlow id="F1" sourceRef="Start" targetRef="Check"/>
<userTask id="Check"/><sequenceFlow id="F2" sourceRef="Check" targetRef="End"/><endEvent id="End"/></process></definitions>`);
  const { host } = runtime;
  const processInstanceId = `ordered-${randomUUID()}`, workflowId = engineDefinitionMessageStartWorkflowId(host.population.population, processInstanceId);
  const start = {
    ...await deployed({ host, bytes, sourceId: "ordered", expectedSha256: await sha256(bytes), profile: await cibProfile(), expectedProcessId: "Ordered", version: 1, processInstanceId, initialVariables: [], limits }),
    expectedByteLength: bytes.byteLength, messageStart: { startEventId: "Start", channel: { kind: "directMessage" as const, messageId: "Order" } }, commandId: "send", workflowId, starter: "anna",
  };
  const prepared = await prepareBpmnDefinitionMessageStart({
    ...start, expectedStarts: [{ startEventId: "Start", trigger: { kind: "message", channel: start.messageStart.channel, messageName: "Order" }, schedule: null }],
  });
  assert.ok(prepared.status === EngineDefinitionMessageStartStatus.Admitted, JSON.stringify(prepared));
  const answers = [];
  for (const _ of ["first", "repeat"]) {
    const ready = await readyBpmnDefinitionMessageStart({ ...start, expectedIntent: prepared.intent });
    assert.ok(ready.status === EngineStartReadinessStatus.Ready, JSON.stringify(ready));
    answers.push(await ready.send());
  }
  const { Started: status } = EngineDefinitionMessageStartStatus;
  assert.deepEqual(answers, [{ status }, { status, found: true, provesStarter: true }]);
  const { variables } = await host.processes.observation(workflowId) as unknown as Readonly<{ variables: unknown }>;
  assert.deepEqual(variables, [{ name: "starter", value: { kind: "string", value: "anna" } }]);
});

test("a start the kernel refuses is described notCommitted and its retry answers that refusal", async () => {
  // A text over 8,192 bytes is outside the value domain, which the kernel judges at the start and the preparation does not.
  const { started, description, retried } = await startAndDescribe({
    ...await request("user-task-preserved-notation/process.bpmn", "Process_SequentialUserTask", `refused-${randomUUID()}`),
    initialVariables: [{ name: "requester", value: { kind: "string", value: "x".repeat(8_193) } }] });
  assert.equal(started.status, EngineDefinitionStartStatus.Rejected);
  if (started.status === EngineDefinitionStartStatus.Rejected) {
    assert.equal(started.failure.code, "value-outside-domain");
    assert.equal(started.verdict?.code, "value-outside-domain");
  }
  assert.equal(description, EngineStartDescriptionStatus.NotCommitted);
  assert.equal(retried.status, EngineDefinitionStartStatus.Rejected);
  if (retried.status === EngineDefinitionStartStatus.Rejected && started.status === EngineDefinitionStartStatus.Rejected) {
    assert.equal(retried.failure.code, "startNotCommitted");
    assert.deepEqual(retried.verdict, started.verdict, "the chain keeps the verdict");
  }
});

/** A process that starts by itself this long after its deployment: time enough to plan the date twice and to stop the Worker. */
async function planned(afterSeconds: number) {
  const text = new TextDecoder().decode(await scenarioBytes("timer-start-event/process.bpmn"));
  const bytes = new TextEncoder().encode(text.replace(">PT1S<", `>PT${String(afterSeconds)}S<`));
  const compiled = await compileBpmnDefinition({ bytes, sourceId: "planned", profile: standardProfile, limits });
  if (compiled.status !== EngineDefinitionCompilationStatus.Accepted) throw new Error("not admitted");
  const { definition: { ref: { definitionKey } }, capabilities: { starts } } = compiled;
  const [start] = starts;
  if (start?.schedule == null) throw new Error("no Timer start");
  const definition = await deployed({
    host: runtime.host, bytes, sourceId: "planned", expectedSha256: await sha256(bytes), expectedByteLength: bytes.byteLength, profile: standardProfile,
    expectedProcessId: definitionKey, version: 1, expectedStarts: starts, limits,
    timerStart: { startEventId: start.startEventId, schedule: start.schedule },
  });
  const listed = await listEngineTimerStartOccurrences({ ...definition, fromEpochMs: 0, limit: 1 });
  const [date] = listed.status === EngineTimerStartOccurrencesStatus.Listed ? listed.occurrences : [];
  assert.ok(date !== undefined, JSON.stringify(listed));
  const scheduleId = (name: string) => engineDefinitionScheduleId({ processId: definitionKey, version: 1, scheduleId: `${name}-${randomUUID()}` });
  return { ...date, both: ["one", "two"].map((name) => ({ ...definition, ...date, scheduleId: scheduleId(name) })) };
}

test("two live Schedules of one date, whose firing had to wait for a Worker, both end as started with its one instance", async (t) => {
  const { dueAtEpochMs, processInstanceId, both } = await planned(20);
  const { host } = runtime;
  // Read as ten minutes later, when a Schedule that recorded no Workflow never will.
  const schedules = Object.assign(Object.create(host.schedules), {
    describe: async (id: string) => {
      const stored = await host.schedules.describe(id);
      return stored === null ? null : { ...stored, observedAtEpochMs: stored.observedAtEpochMs + 600_000 };
    },
  }) as typeof host.schedules;
  // And without the instance, so that the date's firing alone can tell.
  const processes = Object.assign(Object.create(host.processes), { describe: async () => null }) as typeof host.processes;
  const until = async <T>(what: string, read: (schedule: typeof both[number]) => Promise<T>, done: (answers: readonly T[]) => boolean) => {
    for (const endsAt = Date.now() + 60_000;; await delay(250)) {
      const answers = await Promise.all(both.map(read));
      if (done(answers)) return answers;
      assert.ok(Date.now() < endsAt, `not ${what}: ${JSON.stringify(answers)}`);
    }
  };
  try {
    for (const schedule of both) assert.equal((await createBpmnDefinitionSchedule(schedule)).status, EngineDefinitionScheduleStatus.Pending);
    // The firing Workflow then still runs when the second action comes, and nobody but Temporal answers meanwhile.
    worker.shutdown();
    await running;
    assert.ok(Date.now() < dueAtEpochMs, "the Worker ended before the date");
    const taken = await until("taken up", ({ scheduleId }) => host.schedules.describe(scheduleId),
      (read) => read.every((stored) => stored?.remainingActions === 0) && read.some((stored) => stored?.actionsTaken === 1));
    t.diagnostic(`READING actions counted by the two Schedules: ${taken.map((stored) => stored?.actionsTaken).join(", ")}`);
    assert.deepEqual(taken.map((stored) => stored?.actionsTaken).sort(), [0, 1], "one began the firing Workflow, and the other never counts its action");
    const [firing] = taken.flatMap((stored) => stored === null ? [] : [...stored.runningWorkflowIds, ...stored.recentWorkflowIds]);
    assert.ok(firing !== undefined);
    assert.deepEqual(await host.schedules.firing(firing), { kind: "running" });

    await startWorker();
    const started = await until("started", (schedule) => inspectBpmnDefinitionSchedule({ ...schedule, host: { ...host, schedules, processes } }),
      (answers) => answers.every((answer) => answer.status === EngineDefinitionScheduleStatus.Started));
    assert.deepEqual(started.map((answer) => "processInstanceId" in answer && answer.processInstanceId), [processInstanceId, processInstanceId]);
  } finally {
    for (const { scheduleId } of both) await deleteBpmnDefinitionSchedule({ host, scheduleId });
  }
});
