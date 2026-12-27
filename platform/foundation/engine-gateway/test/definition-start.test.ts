/** Direct start through the gateway, then the started process's Work: open tasks, detail and completion. */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  BpmnEngineGateway,
  BpmnProcessWorkGateway,
  DefinitionStartDescriptionStatus,
  DefinitionStartReadinessStatus,
  definitionUnregisteredCode,
  processWorkTask,
  DefinitionStartStatus,
  ProcessWorkDetailStatus,
  ProcessWorkObservationStatus,
  type DefinitionVersionStartRequest,
} from "@bpmn-lean/platform-engine-gateway";
import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";

import { changedRelations, limits, profileRelations, register, scenarioBytes, sha256, standardProfile, testHost } from "./support.ts";

const processInstanceId = "work-instance";
const taskId = { processInstanceId, elementId: "UserTask_Approve", activation: 1 };

async function request(): Promise<DefinitionVersionStartRequest> {
  const bytes = await scenarioBytes("user-task-preserved-notation/process.bpmn");
  return {
    bytes,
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
  const started = await ready.send();
  assert.equal(started.status, DefinitionStartStatus.Started);
  const retried = await gateway.startDefinitionVersion(await request());
  assert.equal(retried.status, DefinitionStartStatus.Started);
  assert.deepEqual(await gateway.describeDefinitionVersionStart({ processInstanceId, expectedIntent: prepared.intent }),
    { status: DefinitionStartDescriptionStatus.Matching });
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
  });
  const detail = await work.readWorkDetail({
    locator, hostingProcessInstanceId: processInstanceId, taskId, inputVariableNames: ["requester"] });
  assert.equal(detail.status, ProcessWorkDetailStatus.Found);
  if (detail.status === ProcessWorkDetailStatus.Found) {
    assert.deepEqual(detail.detail.inputVariables, [{ name: "requester", value: { kind: "string", value: "ada" } }]);
  }
  const stimulus = { kind: "completeUserTaskInstance", commandId: "complete-1", taskId, submittedValues: [] } as const;
  assert.deepEqual(await work.completeWork({ locator, hostingProcessInstanceId: processInstanceId, stimulus }),
    { kind: "semantic", commandId: "complete-1", outcome: "committed", code: null });
  assert.deepEqual(await work.observeOpenWork({ locator, hostingProcessInstanceId: processInstanceId }),
    { status: ProcessWorkObservationStatus.Closed });
});

test("completing Work through a locator the host holds no instance for is processUnknown, not processClosed", async () => {
  const work = new BpmnProcessWorkGateway(testHost());
  const stimulus = { kind: "completeUserTaskInstance", commandId: "complete-1", taskId, submittedValues: [] } as const;
  assert.deepEqual(await work.completeWork({ locator: work.canonicalLocator(processInstanceId), hostingProcessInstanceId: processInstanceId, stimulus }),
    { kind: "processUnknown", commandId: "complete-1", processInstanceId });
});

const userTask = {
  name: "Review",
  assignee: null,
  candidateUsers: [],
  candidateGroups: ["reviewers"],
  formKey: null,
  formFields: [{ key: "approved", type: "boolean" }],
};

function wait(detail: object) {
  return { id: taskId, definition: null, input: "completeUserTask", detail: { kind: "userTask", ...detail } } as const;
}

test("a User Task's one candidate group and one boolean form field become the Work task's assignment and form", () => {
  assert.deepEqual(processWorkTask(wait(userTask)), {
    id: taskId,
    name: "Review",
    state: "active",
    metadata: {
      assignment: { candidates: [{ kind: "group", id: "reviewers" }] },
      form: { fields: [{ key: "approved", type: "boolean" }] },
    },
  });
});

test("a User Task whose assignment or form Work cannot present is refused, not narrowed", () => {
  const field = { key: "approved", type: "boolean" };
  for (const [detail, diagnosis] of [
    [{ ...userTask, assignee: "ada" }, FailureDiagnosis.TaskAssignee],
    [{ ...userTask, candidateUsers: ["ada"] }, FailureDiagnosis.TaskCandidateUsers],
    [{ ...userTask, candidateGroups: ["a", "b"] }, FailureDiagnosis.TaskSeveralGroups],
    [{ ...userTask, formKey: "embedded:app:forms/review.html" }, FailureDiagnosis.TaskFormKey],
    [{ ...userTask, formFields: [field, field] }, FailureDiagnosis.TaskSeveralFormFields],
    [{ ...userTask, formFields: [{ key: "amount", type: "long" }] }, FailureDiagnosis.TaskFormFieldType],
    [{ ...userTask, candidateGroups: [] }, FailureDiagnosis.TaskFormWithoutGroup],
  ] as const) {
    assert.throws(() => processWorkTask(wait(detail)), (error: unknown) => {
      assert.ok(error instanceof DiagnosedFailure);
      assert.deepEqual([error.diagnosis, error.processInstanceId], [diagnosis, taskId.processInstanceId]);
      return true;
    });
  }
});
