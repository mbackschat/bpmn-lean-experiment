/**
 * Human work through an opaque locator: the open User Task waits of a running process, one task's detail with the
 * requested instance variables, completion as the kernel's command, and the closed and unknown cases.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  EngineDefinitionStartStatus,
  EngineOpenWorkStatus,
  EngineWorkDetailStatus,
  completeWork,
  engineProcessLocatorForCanonicalProcess,
  observeOpenWork,
  readWorkDetail,
  startBpmnDefinitionVersion,
} from "@bpmn-lean/engine-api";

import type { EngineProfile } from "@bpmn-lean/engine-api";
import { NotTakenError } from "@bpmn-lean/temporal-host/host";

import { cibProfile, deployed, limits, scenarioBytes, sha256, standardProfile, testHost, testPopulation, type TestHost } from "./support.ts";

const taskId = { processInstanceId: "work-instance", elementId: "UserTask_Approve", activation: 1 };
const locator = engineProcessLocatorForCanonicalProcess(testPopulation, "work-instance");

async function started(): Promise<TestHost> {
  const host = testHost();
  const bytes = await scenarioBytes("user-task-preserved-notation/process.bpmn");
  const start = await startBpmnDefinitionVersion(await deployed({
    host,
    bytes,
    sourceId: "approval",
    expectedSha256: await sha256(bytes),
    profile: standardProfile,
    expectedProcessId: "Process_SequentialUserTask",
    version: 1,
    processInstanceId: "work-instance",
    initialVariables: [{ name: "requester", value: { kind: "string", value: "ada" } }],
    limits,
  }));
  assert.equal(start.status, EngineDefinitionStartStatus.Started);
  return host;
}

test("a running process shows its open User Task with the kernel's task detail", async () => {
  const host = await started();
  const work = await observeOpenWork({ host, locator, hostingProcessInstanceId: "work-instance" });
  assert.equal(work.status, EngineOpenWorkStatus.Open);
  if (work.status !== EngineOpenWorkStatus.Open) return;
  assert.equal(work.openUserTasks.length, 1);
  assert.deepEqual(work.openUserTasks[0]?.id, taskId);
  assert.equal(work.openUserTasks[0]?.detail.kind, "userTask");
});

test("task detail carries the requested instance variables that exist, in the requested order", async () => {
  const host = await started();
  const detail = await readWorkDetail({
    host, locator, hostingProcessInstanceId: "work-instance", taskId, inputVariableNames: ["absent", "requester"] });
  assert.equal(detail.status, EngineWorkDetailStatus.Found);
  if (detail.status === EngineWorkDetailStatus.Found) {
    assert.deepEqual(detail.detail.inputVariables, [{ name: "requester", value: { kind: "string", value: "ada" } }]);
  }
  const other = await readWorkDetail({
    host, locator, hostingProcessInstanceId: "work-instance", taskId: { ...taskId, activation: 2 }, inputVariableNames: [] });
  assert.equal(other.status, EngineWorkDetailStatus.NotFound);
});

test("a completion sent again is told the one commit, though it ended the process; another finds it closed", async () => {
  const host = await started();
  const completion = { commandId: "complete-1", taskId, values: [] };
  const committed = { kind: "semantic", commandId: "complete-1", outcome: "committed", code: null };
  assert.deepEqual(await completeWork({ host, locator, hostingProcessInstanceId: "work-instance", completion }, Infinity), committed);
  assert.deepEqual(await observeOpenWork({ host, locator, hostingProcessInstanceId: "work-instance" }),
    { status: EngineOpenWorkStatus.Closed });
  assert.deepEqual(await completeWork({ host, locator, hostingProcessInstanceId: "work-instance", completion }, Infinity), committed);
  assert.deepEqual(await completeWork({ host, locator, hostingProcessInstanceId: "work-instance", completion: { ...completion, commandId: "complete-2" } }, Infinity),
    { kind: "processClosed", commandId: "complete-2", receipt: { processInstanceId: "work-instance", status: "completed" } });
});

test("a stale completion is the kernel's rejection with its code", async () => {
  const host = await started();
  const result = await completeWork({
    host, locator, hostingProcessInstanceId: "work-instance",
    completion: { commandId: "stale", taskId: { ...taskId, activation: 7 }, values: [] },
  }, Infinity);
  assert.equal(result.kind, "semantic");
  if (result.kind === "semantic") {
    assert.equal(result.outcome, "rejected");
    assert.notEqual(result.code, null);
  }
});

test("a locator the host does not know, or one minted for another instance, is unknown", async () => {
  const host = await started();
  assert.deepEqual(await observeOpenWork({
    host, locator: engineProcessLocatorForCanonicalProcess(testPopulation, "nobody"), hostingProcessInstanceId: "nobody" }),
    { status: EngineOpenWorkStatus.Unknown });
  assert.deepEqual(await observeOpenWork({ host, locator, hostingProcessInstanceId: "someone-else" }),
    { status: EngineOpenWorkStatus.Unknown });
});

test("completion through a locator the host holds no chain for is processUnknown, never processClosed", async () => {
  const host = await started();
  const completion = { commandId: "complete-1", taskId: { ...taskId, processInstanceId: "nobody" }, values: [] };
  assert.deepEqual(await completeWork({
    host, locator: engineProcessLocatorForCanonicalProcess(testPopulation, "nobody"), hostingProcessInstanceId: "nobody", completion }, Infinity),
    { kind: "processUnknown", commandId: "complete-1", processInstanceId: "nobody" });
  assert.deepEqual(await completeWork({ host, locator, hostingProcessInstanceId: "nobody", completion: { ...completion, taskId } }, Infinity),
    { kind: "processUnknown", commandId: "complete-1", processInstanceId: "nobody" }, "a locator minted for another instance");
});

test("a completion the chain has no room for at that moment is not taken, and a lost answer is thrown", async () => {
  const host = await started();
  const refusing = (error: Error) => ({ ...host, processes: { ...host.processes, command: () => Promise.reject(error) } });
  const completion = { commandId: "complete-1", taskId, values: [] };
  assert.deepEqual(await completeWork({
    host: refusing(new NotTakenError("host.capacity.updatesInFlight")), locator, hostingProcessInstanceId: "work-instance", completion }, Infinity),
    { kind: "notTaken", commandId: "complete-1", code: "host.capacity.updatesInFlight" });
  await assert.rejects(completeWork({
    host: refusing(new Error("connection lost")), locator, hostingProcessInstanceId: "work-instance", completion }, Infinity), /connection lost/u);
});

const documented = new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" id="Definitions" targetNamespace="urn:documented">
<bpmn:process id="Documented" isExecutable="true">
  <bpmn:startEvent id="Start"/>
  <bpmn:userTask id="Review"><bpmn:documentation>Review the claim.</bpmn:documentation></bpmn:userTask>
  <bpmn:endEvent id="End"/>
  <bpmn:sequenceFlow id="f1" sourceRef="Start" targetRef="Review"/><bpmn:sequenceFlow id="f2" sourceRef="Review" targetRef="End"/>
</bpmn:process></bpmn:definitions>`);

/** The documented task's open-work detail when its model runs under `profile`. */
async function reviewDetail(profile: EngineProfile): Promise<Readonly<Record<string, unknown>>> {
  const host = testHost();
  const start = await startBpmnDefinitionVersion(await deployed({
    host, bytes: documented, sourceId: "documented", expectedSha256: await sha256(documented), profile,
    expectedProcessId: "Documented", version: 1, processInstanceId: "work-instance", initialVariables: [], limits,
  }));
  assert.equal(start.status, EngineDefinitionStartStatus.Started);
  const work = await observeOpenWork({ host, locator, hostingProcessInstanceId: "work-instance" });
  assert.equal(work.status, EngineOpenWorkStatus.Open);
  return work.status === EngineOpenWorkStatus.Open ? work.openUserTasks[0]!.detail : {};
}

test("an open task carries its documentation as its description only under a profile that publishes it (CIB-EXT-0050)", async () => {
  assert.equal((await reviewDetail(await cibProfile()))["description"], "Review the claim.");
  assert.equal("description" in await reviewDetail(standardProfile), false);
});

/** `Order` calls `Check` of its own file and gives it `limit` as `amount`; both processes have a variable `amount`. */
const calling = new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="Definitions" targetNamespace="urn:calling">
<bpmn:process id="Order" isExecutable="true" camunda:historyTimeToLive="P1D">
  <bpmn:startEvent id="Start"/>
  <bpmn:callActivity id="Call" calledElement="Check"><bpmn:extensionElements><camunda:in source="limit" target="amount"/></bpmn:extensionElements></bpmn:callActivity>
  <bpmn:userTask id="Review" camunda:candidateGroups="reviewers"/>
  <bpmn:endEvent id="End"/>
  <bpmn:sequenceFlow id="f1" sourceRef="Start" targetRef="Call"/><bpmn:sequenceFlow id="f2" sourceRef="Call" targetRef="Review"/>
  <bpmn:sequenceFlow id="f3" sourceRef="Review" targetRef="End"/>
</bpmn:process>
<bpmn:process id="Check" isExecutable="true" camunda:historyTimeToLive="P1D">
  <bpmn:startEvent id="CheckStart"/>
  <bpmn:userTask id="Confirm" camunda:candidateGroups="clerks"><bpmn:extensionElements><camunda:formData>
    <camunda:formField id="amount" type="string"/></camunda:formData></bpmn:extensionElements></bpmn:userTask>
  <bpmn:endEvent id="CheckEnd"/>
  <bpmn:sequenceFlow id="g1" sourceRef="CheckStart" targetRef="Confirm"/><bpmn:sequenceFlow id="g2" sourceRef="Confirm" targetRef="CheckEnd"/>
</bpmn:process></bpmn:definitions>`);

test("a called process's task shows the variables of its own instance, never the caller's of the same name", async () => {
  const host = testHost();
  const text = (value: string) => ({ kind: "string", value }) as const;
  const start = await startBpmnDefinitionVersion(await deployed({
    host, bytes: calling, sourceId: "calling", expectedSha256: await sha256(calling), profile: await cibProfile(),
    expectedProcessId: "Order", version: 1, processInstanceId: "work-instance", limits,
    initialVariables: [{ name: "amount", value: text("the caller's") }, { name: "limit", value: text("the called process's") }],
  }));
  assert.equal(start.status, EngineDefinitionStartStatus.Started);
  const at = { host, locator, hostingProcessInstanceId: "work-instance" };
  const openTask = async () => {
    const work = await observeOpenWork(at);
    assert.ok(work.status === EngineOpenWorkStatus.Open);
    const [task, ...others] = work.openUserTasks;
    assert.ok(task !== undefined && others.length === 0);
    return task;
  };
  const shown = async (task: Awaited<ReturnType<typeof openTask>>) => {
    const detail = await readWorkDetail({ ...at, taskId: task.id, inputVariableNames: ["amount", "limit"] });
    assert.ok(detail.status === EngineWorkDetailStatus.Found);
    return detail.detail.inputVariables;
  };

  const confirm = await openTask();
  assert.deepEqual([confirm.id.elementId, confirm.definition?.key], ["Confirm", "Check"]);
  assert.notEqual(confirm.id.processInstanceId, "work-instance");
  assert.deepEqual(await shown(confirm), [{ name: "amount", value: text("the called process's") }]);

  const completed = await completeWork({ ...at, completion: {
    commandId: "confirm", taskId: confirm.id, values: [{ name: "amount", value: text("confirmed") }] } }, Infinity);
  assert.ok(completed.kind === "semantic" && completed.outcome === "committed");
  const review = await openTask();
  assert.deepEqual([review.id.elementId, review.definition], ["Review", null]);
  assert.deepEqual(await shown(review),
    [{ name: "amount", value: text("the caller's") }, { name: "limit", value: text("the called process's") }]);
});
