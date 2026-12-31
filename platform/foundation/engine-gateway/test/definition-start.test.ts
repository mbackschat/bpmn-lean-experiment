/** Direct start through the gateway, then the started process's Work: open tasks, detail and completion. */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  BpmnEngineGateway,
  BpmnProcessWorkGateway,
  DefinitionStartDescriptionStatus,
  DefinitionStartReadinessStatus,
  definitionUnregisteredCode,
  DefinitionStartStatus,
  ProcessWorkDetailStatus,
  ProcessWorkObservationStatus,
  type DefinitionVersionStartRequest,
  type ProcessWorkCompletionRequest,
} from "@bpmn-lean/platform-engine-gateway";
import { CompletionRefusalReason } from "@bpmn-lean/platform-contracts";

import { engineProcessWorkflowId } from "@bpmn-lean/engine-api";

import { changedRelations, limits, profileRelations, register, scenarioBytes, sha256, standardProfile, testHost } from "./support.ts";

const processInstanceId = "work-instance";
const taskId = { processInstanceId, elementId: "UserTask_Approve", activation: 1 };

async function request(): Promise<DefinitionVersionStartRequest> {
  const bytes = await scenarioBytes("user-task-preserved-notation/process.bpmn");
  return {
    bytes,
    resources: [],
    sourceId: "approval",
    expectedSha256: await sha256(bytes),
    semanticProfile: standardProfile,
    expectedProcessId: "Process_SequentialUserTask",
    version: 1,
    processInstanceId,
    initialVariables: [{ name: "requester", value: { kind: "string", value: "ada" } }],
  };
}

test("a prepared start yields a serialized locator, starts once, and recovery finds it matching", async () => {
  const host = testHost();
  const gateway = new BpmnEngineGateway({ ...limits, host, profileRelations });
  await register(gateway, await request());
  const prepared = await gateway.prepareDefinitionVersion(await request());
  assert.equal(prepared.status, DefinitionStartStatus.Admitted);
  if (prepared.status !== DefinitionStartStatus.Admitted) return;
  assert.equal(typeof prepared.locator, "string");
  assert.equal(prepared.definition.processId, "Process_SequentialUserTask");
  const ready = await gateway.readyDefinitionVersionStart({ ...await request(), expectedIntent: prepared.intent, deployment: null });
  assert.equal(ready.status, DefinitionStartReadinessStatus.Ready);
  if (ready.status !== DefinitionStartReadinessStatus.Ready) return;
  assert.deepEqual(await gateway.describeDefinitionVersionStart({ processInstanceId, expectedIntent: prepared.intent }),
    { status: DefinitionStartDescriptionStatus.Missing }, "a start that is ready is not sent");
  const address = async () => (await gateway.describeDefinitionVersionStart({ processInstanceId, expectedIntent: null })).status;
  assert.equal(await address(), DefinitionStartDescriptionStatus.Missing, "a caller without an intent learns that the address is free");
  const started = await ready.send();
  assert.equal(started.status, DefinitionStartStatus.Started);
  const retried = await gateway.startDefinitionVersion(await request());
  assert.equal(retried.status, DefinitionStartStatus.Started);
  assert.equal(await address(), DefinitionStartDescriptionStatus.Divergent, "and that some start holds it");
  assert.deepEqual(await gateway.describeDefinitionVersionStart({ processInstanceId, expectedIntent: prepared.intent }),
    { status: DefinitionStartDescriptionStatus.Matching });
  const { sourceId, expectedSha256 } = await request();
  assert.deepEqual(await gateway.describeDefinitionVersionStart({ processInstanceId, expectedIntent: { ...prepared.intent, intentSha256: "0".repeat(64) } }), {
    status: DefinitionStartDescriptionStatus.Divergent,
    held: { processId: "Process_SequentialUserTask", semanticProfile: standardProfile, sourceOverlay: null, version: 1, sourceSha256: expectedSha256 },
  }, `the start that holds the address runs ${sourceId}`);
});

test("a stored start is undecided at an engine that does not hold its version", async () => {
  const host = testHost();
  await register(new BpmnEngineGateway({ ...limits, host, profileRelations }), await request());
  const prepared = await new BpmnEngineGateway({ ...limits, host, profileRelations }).prepareDefinitionVersion(await request());
  if (prepared.status !== DefinitionStartStatus.Admitted) throw new Error(prepared.failure.evidence);
  const unready = await new BpmnEngineGateway({ ...limits, host: testHost(), profileRelations })
    .readyDefinitionVersionStart({ ...await request(), expectedIntent: prepared.intent, deployment: null });
  assert.equal(unready.status, DefinitionStartReadinessStatus.Undecided);
  if (unready.status === DefinitionStartReadinessStatus.Undecided) assert.equal(unready.failure.code, definitionUnregisteredCode);
});

test("a version the engine now compiles to another program is refused with its code before a start is stored", async () => {
  const host = testHost();
  await register(new BpmnEngineGateway({ ...limits, host, profileRelations }), await request());
  const gateway = new BpmnEngineGateway({ ...limits, host, profileRelations: changedRelations });
  const refused = await gateway.prepareDefinitionVersion(await request());
  assert.equal(refused.status, DefinitionStartStatus.Rejected);
  if (refused.status === DefinitionStartStatus.Rejected) assert.equal(refused.failure.code, "host.deployment.programChanged");
});

test("the notices of a version say that the engine holds it with another program, unless it does not or is not heard in time", async () => {
  const host = testHost();
  const { bytes, sourceId } = await request();
  await register(new BpmnEngineGateway({ ...limits, host, profileRelations }), await request());
  const source = { bytes, resources: [], sourceId, semanticProfile: standardProfile, expectedSha256: undefined };
  const told = async (relations: typeof profileRelations, version?: number, on = host) =>
    (await new BpmnEngineGateway({ ...limits, host: on, profileRelations: relations }).readDefinitionNotices(source, version))?.isRegisteredOtherwise;
  assert.deepEqual([await told(changedRelations, 1), await told(profileRelations, 1), await told(changedRelations, 2), await told(changedRelations)], [true, undefined, undefined, undefined]);
  const population = (deployment: typeof host.population.deployment) => ({ ...host, population: new Proxy(host.population, { get: (target, name) => name === "deployment" ? deployment : Reflect.get(target, name) as unknown }) });
  assert.equal(await told(changedRelations, 1, population(async () => { throw new Error("away"); })), undefined);
  assert.equal(await told(changedRelations, 1, population(() => new Promise(() => undefined))), undefined);
});

test("the started process's Work shows its task, reads its detail and completes it", async () => {
  const host = testHost();
  const gateway = new BpmnEngineGateway({ ...limits, host, profileRelations });
  await register(gateway, await request());
  assert.equal((await gateway.startDefinitionVersion(await request())).status, DefinitionStartStatus.Started);
  const work = new BpmnProcessWorkGateway(host);
  const locator = work.canonicalLocator(processInstanceId);
  const open = await work.observeOpenWork({ locator, hostingProcessInstanceId: processInstanceId });
  assert.deepEqual(open, {
    status: ProcessWorkObservationStatus.Open,
    openUserTasks: [{ id: taskId, name: "Approve", state: "active" }],
    unsupportedTasks: [],
  });
  const detail = await work.readWorkDetail({
    locator, hostingProcessInstanceId: processInstanceId, taskId, inputVariableNames: ["requester"] });
  assert.equal(detail.status, ProcessWorkDetailStatus.Found);
  if (detail.status === ProcessWorkDetailStatus.Found) {
    assert.deepEqual(detail.detail.inputVariables, [], "the task has no Data Output of that name, so a form of it writes no such value");
  }
  const stimulus = { kind: "completeUserTaskInstance", commandId: "complete-1", taskId, submittedValues: [] } as const;
  const complete = (commandId: string, changed: Partial<ProcessWorkCompletionRequest["stimulus"]> = {}) =>
    work.completeWork({ locator, hostingProcessInstanceId: processInstanceId, stimulus: { ...stimulus, commandId, ...changed } }, Infinity);
  const reason = { value: { kind: "string", value: "a".repeat(8_193) }, name: "reason" } as const;
  assert.deepEqual(await complete("too-long", { submittedValues: [reason] }),
    { kind: "semantic", commandId: "too-long", outcome: "rejected", reason: CompletionRefusalReason.ValueTooLarge });
  assert.deepEqual(await complete("gone", { taskId: { ...taskId, activation: taskId.activation + 1 } }),
    { kind: "semantic", commandId: "gone", outcome: "rejected", reason: CompletionRefusalReason.TaskNotOpen });
  assert.deepEqual(await complete("complete-1"), { kind: "semantic", commandId: "complete-1", outcome: "committed", reason: null });
  assert.deepEqual(await work.observeOpenWork({ locator, hostingProcessInstanceId: processInstanceId }),
    { status: ProcessWorkObservationStatus.Closed });
});

test("a task's detail shows the value of the item its Data Output is copied to, and a completion can keep it", async () => {
  const host = testHost();
  const gateway = new BpmnEngineGateway({ ...limits, host, profileRelations });
  const shipped = new TextDecoder().decode(await scenarioBytes("activity-data-output-user-task/process.bpmn"));
  const bytes = new TextEncoder().encode(shipped.replace('targetRef="EndEvent_Recorded" />', 'targetRef="UserTask_After" />\n    <bpmn:userTask id="UserTask_After" />\n' +
    '    <bpmn:sequenceFlow id="Flow_After_Recorded" sourceRef="UserTask_After" targetRef="EndEvent_Recorded" />').replace("<bpmn:incoming>Flow_Decide_Recorded</bpmn:incoming>", ""));
  const outcome = { name: "Property_UnderwritingOutcome", value: { kind: "string", value: "approved" } } as const;
  const underwriting = { ...await request(), bytes, sourceId: "underwriting", expectedSha256: await sha256(bytes),
    expectedProcessId: "Process_ActivityDataOutputUnderwriting", initialVariables: [outcome] };
  await register(gateway, underwriting);
  assert.equal((await gateway.startDefinitionVersion(underwriting)).status, DefinitionStartStatus.Started);
  const work = new BpmnProcessWorkGateway(host);
  const at = { locator: work.canonicalLocator(processInstanceId), hostingProcessInstanceId: processInstanceId };
  const decide = { processInstanceId, elementId: "UserTask_Decide", activation: 1 };
  const detail = await work.readWorkDetail({ ...at, taskId: decide, inputVariableNames: ["DataOutput_Decision"] });
  assert.ok(detail.status === ProcessWorkDetailStatus.Found, detail.status);
  assert.deepEqual(detail.detail.inputVariables, [{ name: "DataOutput_Decision", value: outcome.value }]);
  const stimulus = { kind: "completeUserTaskInstance", commandId: "decide", taskId: decide, submittedValues: [{ name: "DataOutput_Decision", value: { kind: "kept" } }] } as const;
  assert.deepEqual(await work.completeWork({ ...at, stimulus }, Infinity), { kind: "semantic", commandId: "decide", outcome: "committed", reason: null });
  const { variables } = await host.processes.observation(engineProcessWorkflowId(host.population.population, processInstanceId)) as unknown as Readonly<{ variables: readonly unknown[] }>;
  assert.deepEqual(variables, [outcome]);
});

test("completing Work through a locator the host holds no instance for is processUnknown, not processClosed", async () => {
  const work = new BpmnProcessWorkGateway(testHost());
  const stimulus = { kind: "completeUserTaskInstance", commandId: "complete-1", taskId, submittedValues: [] } as const;
  assert.deepEqual(await work.completeWork({ locator: work.canonicalLocator(processInstanceId), hostingProcessInstanceId: processInstanceId, stimulus }, Infinity),
    { kind: "processUnknown", commandId: "complete-1", processInstanceId });
});
