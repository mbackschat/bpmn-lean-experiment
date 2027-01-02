/** What an action on a task and a question about one are answered once the data of its instance was deleted. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { InstanceDeletedError, workTaskClaimPath, workTaskCompletionPath, workTaskPath, withoutPerson } from "@bpmn-lean/platform-contracts";
import { recordingInternalFailures } from "@bpmn-lean/platform-contracts/testing";
import { OperationsAuthorizationDecision } from "@bpmn-lean/platform-identity-policy";
import { WorkHttpRoutes, WorkMutationService } from "@bpmn-lean/platform-work";

import { completionBinding, task } from "./support/work-repository-contract.ts";

const { hostingProcessInstanceId, taskId } = task;
const error = new InstanceDeletedError(hostingProcessInstanceId, { deletedAtEpochMs: Date.UTC(2027, 4, 3), days: 1 });
const fails = (what: string) => async () => assert.fail(what);
const completion = { taskId, expectedClaimGeneration: 1, submittedValues: [{ key: "approved", value: { kind: "boolean", value: true } }] } as const;

/** What `actorId` is answered by a store that holds an action of each kind of actor a, under the identity of its kind. */
function serviceFor(actorId: string) {
  const retained = (actionId: string) => ({ binding: { actionId, actorId: "actor\u0000a", task, kind: actionId, expectedGeneration: 0, generation: 1 }, result: {} });
  return new WorkMutationService({
    inPersonsTime: withoutPerson,
    work: { findVisibleTask: fails("a stored action is not looked for"), findTask: fails("a stored action is not looked for") } as never, details: {} as never,
    actors: { resolveActor: () => ({ id: actorId, groups: [] }) }, operationsAuthorization: { decide: () => OperationsAuthorizationDecision.Permitted },
    repository: {
      getClaimReleaseAction: async (actionId: string) => retained(actionId), getCompletionAction: async (actionId: string) => ({ binding: completionBinding(actionId), state: "reserved", result: null }),
      claimTask: fails("nothing is stored"), releaseTask: fails("nothing is stored"), beginCompletionSubmission: fails("nothing is sent"), getProcessRegistration: fails("nothing is sent"),
    } as never,
    gateway: {} as never, outbox: { reconcileAll: async () => undefined }, auditEvents: { create: () => assert.fail("nobody notes it") }, reportFailure: (failure) => { throw failure; },
    refuseDeleted: async (processInstanceId) => { if (processInstanceId === hostingProcessInstanceId) throw error; },
  });
}

test("a repeated action on a task of a deleted instance is told so, and only to whoever sent it", async () => {
  const ways = (service: WorkMutationService) => [
    () => service.claimTask(taskId, { actionId: "claim", expectedGeneration: 0 }), () => service.releaseTask(taskId, { actionId: "release", generation: 1 }),
    () => service.freeTask("release", { taskId, heldBy: "anna", generation: 1 }), () => service.completeTask("completion", completion),
  ];
  for (const ask of ways(serviceFor("actor\u0000a"))) await assert.rejects(ask, error);
  for (const ask of ways(serviceFor("somebody else"))) assert.deepEqual(await ask(), { kind: "notFound" });
});

test("a person whose instance was deleted while the engine was still asked is told so", async () => {
  let asked = 0;
  const binding = completionBinding("completion");
  const service = new WorkMutationService({
    work: {} as never, details: {} as never, actors: { resolveActor: () => ({ id: binding.actorId, groups: [] }) }, operationsAuthorization: { decide: () => OperationsAuthorizationDecision.Permitted },
    repository: {
      getCompletionAction: async () => ({ binding, state: "indeterminate", result: null }), getProcessRegistration: async () => ({ locator: "locator" }),
      beginCompletionSubmission: async () => ({ kind: "acquired", action: { binding, state: "submitting", result: null } }), recordCompletionOutcome: async () => ({ kind: "notFound" }),
    } as never,
    gateway: { completeWork: async () => { throw new Error("no answer"); } } as never, outbox: { reconcileAll: async () => undefined }, auditEvents: { create: (event: object) => event } as never, reportFailure: () => undefined,
    refuseDeleted: async () => { asked += 1; if (asked === 2) throw error; },
    inPersonsTime: withoutPerson,
  });
  await assert.rejects(service.completeTask("completion", completion), error);
  assert.equal(await service.recoverCompletion("completion"), null, "nothing is left to do for the recovery");
});

test("every question about a task of a deleted instance is answered with when that was deleted and after how many days", async () => {
  const { reporter: reportInternalFailure, reports } = recordingInternalFailures();
  const refuse = async () => { throw error; };
  const routes = new WorkHttpRoutes({
    tasks: { listTasks: refuse, listClaimedTasks: refuse, getTaskDetail: refuse, claimTask: refuse, releaseTask: refuse, freeTask: refuse, completeTask: refuse },
    audit: { search: refuse }, hasUnrecordedInstances: async () => false, reportInternalFailure,
  });
  const put = (body: object) => ({ method: "PUT", headers: { "content-type": "application/json" }, body: JSON.stringify(body) });
  for (const [path, init] of [
    [workTaskPath(taskId), {}], [workTaskClaimPath(taskId), put({ actionId: "claim", expectedGeneration: 0 })], [workTaskCompletionPath("completion"), put(completion)],
  ] as const) {
    const response = await routes.handle(new Request(`http://platform.example${path}`, init));
    assert.deepEqual([response?.status, await response?.json()], [410, { error: {
      code: "instanceDeleted", message: "The Process instance of this task had ended, and its data was deleted on 2027-05-03 (UTC). Ended instances of its version are kept for 1 day.",
    } }], path);
  }
  assert.deepEqual(reports, []);
});
