/** A task of a process that another file has takes its form from the version that the engine names with it, and never from the caller's file. */
import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import type { TestContext } from "node:test";

import { decodeHumanTaskCatalogV1, withoutPerson } from "@bpmn-lean/platform-contracts";
import type {
  HumanTaskCatalogBindingIdentityV1, HumanTaskCatalogV1, PublicWorkTask, StructuredWorkCompletionRequestV1, WorkAuditEvent,
} from "@bpmn-lean/platform-contracts";
import { FakeActorResolver, OperationsAuthorizationPolicy, TaskAuthorizationPolicy } from "@bpmn-lean/platform-identity-policy";
import {
  emptyCompletion, ExactCurrentWorkTaskReader, PostgresqlWorkTaskLookup, SqliteWorkRepository, WorkAuditOutboxService, WorkMutationService,
  WorkService, WorkTaskDetailService, WorkTaskNeedsNotKnownError,
} from "@bpmn-lean/platform-work";

const definition = {
  processId: "Order", version: 4,
  source: { kind: "bpmnSource" as const, id: "order.bpmn", sha256: "a".repeat(64), byteLength: 1, declaredEncoding: null, decodedAs: "UTF-8" as const },
  semanticProfile: "p", startCapabilities: { messageStarts: [], timerStarts: [] }, sourceOverlay: null,
};
const calledProcess = { processId: "Check", version: 3, sourceSha256: "c".repeat(64) };
/** The engine's version 3 of `Check` came with the second file that was sent to the platform for it. */
const uploaded: HumanTaskCatalogBindingIdentityV1 = { processId: "Check", version: 2, sourceSha256: calledProcess.sourceSha256, semanticProfile: "q" };
const task = (over: Partial<PublicWorkTask["task"]> = { calledProcess }): PublicWorkTask["task"] => ({
  id: { processInstanceId: "called-1", elementId: "Review", activation: 1 }, name: "Check the credit", state: "active",
  metadata: { assignment: { candidates: [{ kind: "group", id: "reviewers" }] } }, ...over,
});

function catalogOf(identity: HumanTaskCatalogBindingIdentityV1, worklistPriority: number, key: string): HumanTaskCatalogV1 {
  return decodeHumanTaskCatalogV1({
    schemaVersion: "bpmn-lean-human-task-catalog/v1", processId: identity.processId, semanticProfile: identity.semanticProfile, sourceSha256: identity.sourceSha256,
    tasks: [{
      elementId: "Review", description: `The form of ${identity.processId}`, worklistPriority,
      form: {
        schemaVersion: "bpmn-lean-structured-form/v1",
        fields: [{
          key, label: key, helpText: null, defaultValue: null, visibleForActions: "all", requiredForActions: [], kind: "text", multiline: false, minLength: 1, maxLength: 100,
        }],
        actions: [
          { id: "approve", label: "Approve", intent: "primary", resolutionValue: "yes" }, { id: "refuse", label: "Refuse", intent: "neutral", resolutionValue: "no" },
        ],
        resolutionVariable: "resolution",
      },
    }],
  });
}

type Setup = Readonly<{ open?: PublicWorkTask["task"]; known?: "known" | "unknown" | "unreadable" }>;

/** Both ways to a task: the look at the engine of local mode, and the reading of one stored task in shared mode, which stored no form. */
async function platform(t: TestContext, { open = task(), known = "known" }: Setup) {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-called-task-"));
  const repository = new SqliteWorkRepository(join(root, "work.sqlite"));
  t.after(async () => { await repository.close(); await rm(root, { recursive: true, force: true }); });
  const instance = { processInstanceId: "host-1", definition };
  await repository.recordConfirmedProcessInstance({ instance, locator: "private:host-1" });
  const state: { known: NonNullable<Setup["known"]>; note: string; asked?: unknown } = { known, note: "first" };
  const sent: unknown[] = [];
  const catalogs = {
    readHumanTaskCatalog: async ({ processId, version }: HumanTaskCatalogBindingIdentityV1) =>
      processId === "Order" ? catalogOf({ processId, version, sourceSha256: definition.source.sha256, semanticProfile: "p" }, 90, "ofTheCaller")
        : version === uploaded.version ? catalogOf(uploaded, 30, "note") : null,
    readCalledDefinition: async (hosting: unknown, called: unknown) => {
      assert.deepEqual([hosting, called], [{ processId: "Order", version: 4 }, calledProcess]);
      if (state.known === "unreadable") throw new Error("the store does not answer");
      return state.known === "known" ? uploaded : null;
    },
  };
  const actors = new FakeActorResolver({ id: "demo-user", groups: ["reviewers"] });
  const authorization = new TaskAuthorizationPolicy("operators");
  const gateway = {
    observeOpenWork: async () => ({ status: "open" as const, openUserTasks: [structuredClone(open)], unsupportedTasks: [] }),
    readWorkDetail: async ({ inputVariableNames }: Readonly<{ inputVariableNames: readonly string[] }>) => ({
      status: "found" as const,
      detail: { task: structuredClone(open), inputVariables: inputVariableNames.includes("note") ? [{ name: "note", value: { kind: "string" as const, value: state.note } }] : [] },
    }),
    completeWork: async ({ stimulus }: Readonly<{ stimulus: Readonly<{ commandId: string; submittedValues: readonly unknown[] }> }>) => {
      sent.push(structuredClone(stimulus.submittedValues));
      return { kind: "semantic" as const, commandId: stimulus.commandId, outcome: "committed" as const };
    },
  };
  const local = new WorkService({
    repository, gateway, actors, authorization, catalogs, ends: { hasKnownEnd: async () => false }, hasUnrecordedInstances: async () => false,
    operationsAuthorization: new OperationsAuthorizationPolicy("operators"), limits: { maxProcesses: 10, maxTasks: 10 }, reportUnread: (failure) => assert.fail(failure),
  });
  const shared = new ExactCurrentWorkTaskReader({
    gateway, actors, authorization, catalogs,
    candidates: { findTaskCandidate: async () => ({
      registration: { instance, locator: "private:host-1", observation: "active" }, task: open, structuredTask: null,
      storedClaim: await repository.getClaim({ hostingProcessInstanceId: "host-1", taskId: open.id }),
    }) },
  });
  const outbox = new WorkAuditOutboxService(repository, { record: async () => 1 });
  let events = 0;
  const served = (work: WorkService | ExactCurrentWorkTaskReader) => {
    const details = new WorkTaskDetailService({
      work, gateway, emptyCompletion: emptyCompletion({ gateway, catalogs, userTask: async (of) => { state.asked = of; return { expectedEntries: null }; } }),
    });
    return { details, service: new WorkMutationService({
      inPersonsTime: withoutPerson,
      work, details, actors, operationsAuthorization: new OperationsAuthorizationPolicy("operators"), repository, gateway, outbox, reportFailure: () => undefined,
      auditEvents: { create: (input: Omit<WorkAuditEvent, "eventId" | "recordedAt">): WorkAuditEvent => ({ eventId: `event-${++events}`, recordedAt: "2026-08-16T10:00:00.000Z", ...structuredClone(input) }) },
    }) };
  };
  return { local, state, sent, repository, ways: { local: served(local), shared: served(shared) } };
}

const request = (note: string, over: Partial<StructuredWorkCompletionRequestV1> = {}): StructuredWorkCompletionRequestV1 => ({
  schemaVersion: "bpmn-lean-structured-work-completion/v1", taskId: task().id, expectedClaimGeneration: 1, resolutionActionId: "approve", fields: { note }, ...over,
});

for (const way of ["local", "shared"] as const) {
  test(`${way}: form, priority and version are those of the called file, also where the caller has a task of the same id`, async (t) => {
    const { ways, local } = await platform(t, {});
    const detail = await ways[way].details.getTaskDetail(task().id);
    assert.ok(detail?.form !== null && detail !== null && "schemaVersion" in detail.form);
    assert.deepEqual([detail.form.catalogIdentity, detail.form.taskDefinition.description, detail.form.fields[0]?.currentValue],
      [uploaded, "The form of Check", { kind: "string", value: "first" }]);
    assert.deepEqual([detail.workTask.catalogPresentation, detail.workTask.task.calledProcess, detail.workTask.task.name], [{ worklistPriority: 30 }, calledProcess, "Check the credit"]);
    if (way === "local") assert.equal((await local.listTasks()).tasks[0]?.catalogPresentation?.worklistPriority, 30);
  });

  test(`${way}: the field that the called model itself declares is shown, in whichever order the engine names the parts of a task`, async (t) => {
    const { id, name, state: open, metadata } = task();
    const withField = { id: { ...id, elementId: "Plain" }, name, state: open, calledProcess, metadata: { ...metadata!, form: { fields: [{ key: "note", type: "string" }] } } } as const;
    const { ways: { [way]: { details } } } = await platform(t, { open: withField });
    assert.deepEqual((await details.getTaskDetail(withField.id))?.form?.fields, [{ key: "note", type: "string", currentValue: { kind: "string", value: "first" }, compatibility: "compatible" }]);
  });

  test(`${way}: a completion keeps the called version, so that a repeat finds it again and a changed value stops it`, async (t) => {
    const { ways: { [way]: { details, service } }, state, sent, repository } = await platform(t, {});
    assert.equal((await service.claimTask(task().id, { actionId: "claim-1", expectedGeneration: 0 })).kind, "claimed");
    const shown = (await details.getTaskDetail(task().id))?.form?.valueVersions ?? assert.fail("the task has a form");
    state.note = "second";
    assert.deepEqual(await service.completeTask("complete-1", request("mine", { shownVersions: shown })),
      { kind: "formValidationFailed", issues: [{ code: "currentValueChanged", target: { kind: "field", key: "note" } }] });
    const first = await service.completeTask("complete-1", request("mine"));
    assert.ok(first.kind === "result" && first.result.state === "committed", JSON.stringify(first));
    assert.deepEqual(sent, [[{ name: "note", value: { kind: "string", value: "mine" } }, { name: "resolution", value: { kind: "string", value: "yes" } }]]);
    const binding = (await repository.getCompletionAction("complete-1"))?.binding ?? assert.fail("the action is stored");
    assert.deepEqual("structuredCompletion" in binding && binding.structuredCompletion.catalogIdentity, uploaded);
    state.known = "unreadable";
    assert.deepEqual(await service.completeTask("complete-1", request("mine")), first, "the action itself names the version");
    assert.deepEqual(await service.completeTask("complete-1", request("other")), { kind: "conflict" });
    assert.equal(sent.length, 1);
  });

  test(`${way}: a called version that the platform does not have is named, and no other form stands in for it`, async (t) => {
    const { ways: { [way]: { details } }, state } = await platform(t, { known: "unknown" });
    const detail = await details.getTaskDetail(task().id);
    assert.deepEqual([detail?.form, detail?.emptyCompletion, detail?.workTask.catalogPresentation, detail?.workTask.task.calledProcess],
      [null, { kind: "calledVersionUnknown" }, undefined, calledProcess]);
    state.known = "unreadable";
    await assert.rejects(details.getTaskDetail(task().id), WorkTaskNeedsNotKnownError, "a store that does not answer says neither");
  });

  test(`${way}: a called task without a form is judged by the called file, and one of the caller's own file as before by nobody`, async (t) => {
    const plain = task({ calledProcess, id: { ...task().id, elementId: "Plain" } });
    const { ways: { [way]: { details } }, state } = await platform(t, { open: plain });
    const detail = await details.getTaskDetail(plain.id);
    assert.deepEqual([detail?.form, detail?.emptyCompletion, state.asked], [null, undefined, { processId: "Check", version: 2 }]);
    const own = await platform(t, { open: task({}) });
    assert.deepEqual((await own.ways[way].details.getTaskDetail(task().id))?.emptyCompletion, { kind: "notKnown" });
  });
}

test("the list goes on without the form of a version that cannot be looked up", async (t) => {
  for (const known of ["unknown", "unreadable"] as const) {
    const { local } = await platform(t, { known });
    assert.deepEqual((await local.listTasks()).tasks.map((entry) => [entry.task.name, entry.catalogPresentation]), [["Check the credit", undefined]]);
  }
});

test("a stored form of a called task comes back with the called version, and one of another file is damage", async () => {
  const bytes = (text: string) => Buffer.from(text, "utf8");
  const [taskDefinition] = catalogOf(uploaded, 30, "note").tasks;
  const row = (stored: object, open = task()) => ({
    process_instance_id: bytes("host-1"), public_instance_json: JSON.stringify({ processInstanceId: "host-1", definition }), work_locator: bytes("private:host-1"), observation: "active",
    task_process_instance_id: bytes("called-1"), element_id: bytes("Review"), activation: "1", task_json: JSON.stringify(open),
    structured_task_json: JSON.stringify(stored), worklist_priority: 30, claim_generation: null, actor_id: null,
  });
  const find = async (one: object) => await new PostgresqlWorkTaskLookup({ query: async () => ({ rows: [one] }) } as never).find(task().id);
  assert.deepEqual((await find(row({ catalogIdentity: uploaded, taskDefinition })))?.structuredTask, { catalogIdentity: uploaded, taskDefinition });
  await assert.rejects(find(row({ catalogIdentity: { ...uploaded, sourceSha256: "d".repeat(64) }, taskDefinition })));
  await assert.rejects(find(row(taskDefinition!)), "without its version nobody knows whose form it is");
});
