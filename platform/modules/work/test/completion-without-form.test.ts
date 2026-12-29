/** Who may complete a task that asks for no entries, and what is sent for it. */
import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";

import type { PublicWorkTask, WorkAuditEvent, WorkCompletionRequest } from "@bpmn-lean/platform-contracts";
import { FakeActorResolver, OperationsAuthorizationPolicy, TaskAuthorizationPolicy } from "@bpmn-lean/platform-identity-policy";
import {
  expectedEntries, SqliteWorkRepository, WorkAuditOutboxService, WorkMutationService, WorkService, WorkTaskDetailService,
} from "@bpmn-lean/platform-work";

const assignment = { candidates: [{ kind: "group" as const, id: "reviewers" }] as const };
const plain = {
  id: { processInstanceId: "host-1", elementId: "Review", activation: 1 },
  name: "Review",
  state: "active" as const,
  metadata: { assignment },
};
const withForm: PublicWorkTask["task"] = {
  ...plain, metadata: { assignment, form: { fields: [{ key: "approved", type: "boolean" }] } },
};
const definition = {
  processId: "P", version: 1, semanticProfile: "cibseven-2.2.0", startCapabilities: { messageStarts: [], timerStarts: [] }, sourceOverlay: null,
  source: { kind: "bpmnSource" as const, id: "p.bpmn", sha256: "a".repeat(64), byteLength: 1, declaredEncoding: null, decodedAs: "UTF-8" as const },
};
const empty: WorkCompletionRequest = { taskId: plain.id, expectedClaimGeneration: 1, submittedValues: [] };
const oneValue: WorkCompletionRequest = { ...empty, submittedValues: [{ key: "approved", value: { kind: "boolean", value: true } }] };

test("a task without a form is completed once with an empty list, also when the same request comes again", async (t) => {
  const { service, sent, detail } = await claimed(t, {});
  assert.deepEqual(await detail(), { form: null });
  const first = await service.completeTask("complete-1", empty);
  assert.deepEqual(first, { kind: "result", result: { state: "committed", actionId: "complete-1", taskId: plain.id } });
  assert.deepEqual(await service.completeTask("complete-1", empty), first);
  assert.deepEqual(await service.completeTask("complete-1", oneValue), { kind: "conflict" });
  assert.deepEqual(sent, [[]]);
});

test("a completion without entries whose answer was lost is sent again without entries", async (t) => {
  const { service, sent, answers } = await claimed(t, {});
  answers.push(new Error("the answer was lost"));
  const lost = await service.completeTask("complete-1", empty);
  assert.ok(lost.kind === "result" && lost.result.state === "indeterminate");
  assert.equal((await service.recoverCompletion("complete-1"))?.state, "committed");
  assert.deepEqual(sent, [[], []]);
});

test("the empty list completes no task with a form, and one value none without", async (t) => {
  const form = await claimed(t, { task: withForm });
  assert.deepEqual(await form.service.completeTask("complete-1", empty), { kind: "formValueIncompatible" });
  const none = await claimed(t, {});
  assert.deepEqual(await none.service.completeTask("complete-1", oneValue), { kind: "notFound" });
  assert.deepEqual([...form.sent, ...none.sent], []);
});

test("a task whose model expects entries says so and is not completed without them", async (t) => {
  const { service, sent, detail } = await claimed(t, { expectsEntries: async () => true });
  assert.deepEqual(await detail(), { form: null, expectsEntries: true });
  assert.deepEqual(await service.completeTask("complete-1", empty), { kind: "formValueIncompatible" });
  assert.deepEqual(sent, []);
});

test("nobody is asked whether a task with a form expects entries", async (t) => {
  const { detail } = await claimed(t, { task: withForm, expectsEntries: () => assert.fail("asked") });
  assert.notEqual((await detail()).form, null);
});

test("only the person who holds the claim completes it", async (t) => {
  const { serviceFor, sent } = await claimed(t, {});
  assert.deepEqual(await serviceFor("other").completeTask("complete-1", empty), { kind: "notFound" });
  assert.deepEqual(await serviceFor("stranger", []).completeTask("complete-2", empty), { kind: "notFound" });
  assert.deepEqual(sent, []);
});

test("whether a model expects entries is asked for the instance's own tasks, and a question without an answer holds up nobody", async () => {
  const told: unknown[] = [];
  const instance = { processInstanceId: "host-1", definition };
  const visible = (processInstanceId: string) =>
    ({ registration: { instance, locator: "private:host-1" }, task: { ...plain, id: { ...plain.id, processInstanceId } } }) as unknown as Parameters<ReturnType<typeof expectedEntries>>[0];
  const asking = (names: readonly string[] | null, known: number, fromInstance = true) => expectedEntries({
    userTask: async (_definition, elementId) => {
      assert.equal(elementId, "Review");
      return names === null ? null : { expectedEntries: { names, fromInstance } };
    },
    gateway: { readWorkDetail: async ({ inputVariableNames }) => {
      assert.deepEqual(inputVariableNames, names);
      return { status: "found", detail: { inputVariables: Array.from({ length: known }) } };
    } },
    reportFailure: (error) => { told.push(error); },
  });
  assert.equal(await asking(null, 0)(visible("host-1")), false);
  assert.equal(await asking(["a", "b"], 1)(visible("host-1")), true);
  assert.equal(await asking(["a", "b"], 2)(visible("host-1")), false);
  assert.equal(await asking(["a", "b"], 2, false)(visible("host-1")), true);
  assert.equal(await asking(["a"], 0)(visible("called-1")), false);
  assert.equal(told.length, 0);
  const failure = new Error("compiles no longer");
  const silent = expectedEntries({ userTask: async () => { throw failure; }, gateway: { readWorkDetail: () => assert.fail("asked") }, reportFailure: (error) => { told.push(error); } });
  assert.equal(await silent(visible("host-1")), false);
  assert.deepEqual(told, [failure]);
});

type Options = Readonly<{ task?: PublicWorkTask["task"]; expectsEntries?: () => Promise<boolean> }>;

/** The services over one open task that `demo-user` has claimed. */
async function claimed(t: Readonly<{ after(done: () => Promise<void>): void }>, { task = plain, expectsEntries }: Options) {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-without-form-"));
  const repository = new SqliteWorkRepository(join(root, "work.sqlite"));
  t.after(async () => {
    await repository.close();
    await rm(root, { recursive: true, force: true });
  });
  await repository.recordConfirmedProcessInstance({ instance: { processInstanceId: "host-1", definition }, locator: "private:host-1" });
  const sent: unknown[] = [];
  const answers: Error[] = [];
  let events = 0;
  const outbox = new WorkAuditOutboxService(repository, { record: async () => 1 });
  const gateway = {
    observeOpenWork: async () => ({ status: "open" as const, openUserTasks: [structuredClone(task)], unsupportedTasks: [] }),
    readWorkDetail: async () => ({ status: "found" as const, detail: { task: structuredClone(task), inputVariables: [] } }),
    completeWork: async ({ stimulus }: { stimulus: { commandId: string; submittedValues: readonly unknown[] } }) => {
      sent.push(structuredClone(stimulus.submittedValues));
      const failure = answers.shift();
      if (failure !== undefined) throw failure;
      return { kind: "semantic" as const, commandId: stimulus.commandId, outcome: "committed" as const };
    },
  };
  const serviceFor = (id: string, groups = ["reviewers"]) => {
    const actors = new FakeActorResolver({ id, groups });
    const work = new WorkService({
      ends: { hasKnownEnd: async () => false }, hasUnrecordedInstances: async () => false, repository, gateway, actors,
      authorization: new TaskAuthorizationPolicy(), operationsAuthorization: new OperationsAuthorizationPolicy("operators"),
      catalogs: { readHumanTaskCatalog: async () => null }, limits: { maxProcesses: 10, maxTasks: 10 },
      reportUnread: (failure) => assert.fail(failure),
    });
    const details = new WorkTaskDetailService({ work, gateway, ...(expectsEntries === undefined ? {} : { expectsEntries }) });
    return { details, service: new WorkMutationService({
      work, details, actors, repository, gateway, outbox, reportFailure: () => undefined,
      auditEvents: { create: (input: Omit<WorkAuditEvent, "eventId" | "recordedAt">): WorkAuditEvent =>
        ({ eventId: `event-${String(events += 1)}`, recordedAt: "2026-12-29T10:00:00.000Z", ...structuredClone(input) }) },
    }) };
  };
  const { service, details } = serviceFor("demo-user");
  assert.equal((await service.claimTask(task.id, { actionId: "claim-1", expectedGeneration: 0 })).kind, "claimed");
  const detail = async () => {
    const read = await details.getTaskDetail(task.id);
    assert.ok(read !== null);
    const { workTask: _workTask, ...rest } = read;
    return rest;
  };
  return { service, detail, sent, answers, serviceFor: (id: string, groups?: string[]) => serviceFor(id, groups).service };
}
