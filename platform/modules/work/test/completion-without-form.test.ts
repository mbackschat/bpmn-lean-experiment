/** Who may complete a task that asks for no entries, and what is sent for it. */
import { withoutPerson } from "@bpmn-lean/platform-contracts";
import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";

import type { PublicEmptyCompletion, PublicWorkTask, WorkAuditEvent, WorkCompletionRequest } from "@bpmn-lean/platform-contracts";
import { FakeActorResolver, OperationsAuthorizationPolicy, TaskAuthorizationPolicy } from "@bpmn-lean/platform-identity-policy";
import {
  emptyCompletion, SqliteWorkRepository, WorkAuditOutboxService, WorkMutationService, WorkService, WorkTaskDetailService, WorkTaskNeedsNotKnownError,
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
  const { service, sent, detail } = await claimed(t, { emptyCompletion: async () => ({ kind: "refused" }) });
  assert.deepEqual(await detail(), { form: null, emptyCompletion: { kind: "refused" } });
  assert.deepEqual(await service.completeTask("complete-1", empty), { kind: "formValueIncompatible" });
  assert.deepEqual(sent, []);
});

test("a task that waits for a value of another step is not completed before the value is there and shown", async (t) => {
  let meaning: PublicEmptyCompletion = { kind: "missing", names: ["Out"] };
  const { service, sent, detail } = await claimed(t, { emptyCompletion: async () => meaning });
  assert.deepEqual(await detail(), { form: null, emptyCompletion: meaning });
  assert.deepEqual(await service.completeTask("complete-1", empty), { kind: "formValueIncompatible" });
  assert.deepEqual(sent, []);
  meaning = { kind: "takesOver", values: [{ from: "Out", value: { kind: "string", value: "a" }, to: "Result", replaced: { kind: "absent" } }], computed: [], copiedNowhere: [], version: "there" };
  assert.equal((await service.completeTask("complete-2", { ...empty, shownVersion: "there" })).kind, "result");
});

test("a completion ends nothing where the values it takes over are others than the person was shown", async (t) => {
  let version = "read";
  const taken = { from: "Out", value: { kind: "string", value: "a" }, to: "Result", replaced: { kind: "absent" } } as const;
  const { service, sent } = await claimed(t, { emptyCompletion: async () => ({ kind: "takesOver", values: [taken], computed: [], copiedNowhere: [], version }) });
  version = "changed";
  const shown = { ...empty, shownVersion: "read" };
  assert.deepEqual(await service.completeTask("complete-1", shown), { kind: "formValueIncompatible" });
  assert.deepEqual(sent, []);
  version = "read";
  const answer = await service.completeTask("complete-2", shown);
  assert.ok(answer.kind === "result" && answer.result.state === "committed");
  version = "changed";
  assert.deepEqual(await service.completeTask("complete-2", shown), answer, "a repeated request is answered as before");
});

test("a value the person was shown and that is no longer taken over stops the completion too, and a caller that was shown none is not stopped", async (t) => {
  const free = await claimed(t, {});
  assert.deepEqual(await free.service.completeTask("complete-1", { ...empty, shownVersion: "read" }), { kind: "formValueIncompatible" });
  const unknown = await claimed(t, { emptyCompletion: async () => ({ kind: "notKnown" }) });
  assert.equal((await unknown.service.completeTask("complete-1", empty)).kind, "result");
});

test("a form catalog that cannot be read leaves the task in the list and is no reason to say that it has no form", async (t) => {
  let failure: Error | null = null;
  const { service, detail, list, sent } = await claimed(t, { catalog: () => {
    if (failure !== null) throw failure;
    return null;
  } });
  assert.deepEqual(await detail(), { form: null });
  failure = new Error("no database now");
  assert.equal((await list()).tasks.length, 1);
  const needsNotKnown = (error: unknown) => error instanceof WorkTaskNeedsNotKnownError && error.cause === failure;
  await assert.rejects(detail(), needsNotKnown);
  await assert.rejects(service.completeTask("complete-1", empty), needsNotKnown);
  assert.deepEqual(sent, []);
  assert.equal((await service.releaseTask(plain.id, { actionId: "release-1", generation: 1 })).kind, "released", "it can still be given back");
});

test("nobody is asked what completing a task with a form means", async (t) => {
  const { detail } = await claimed(t, { task: withForm, emptyCompletion: () => assert.fail("asked") });
  assert.notEqual((await detail()).form, null);
});

test("only the person who holds the claim completes it", async (t) => {
  const { serviceFor, sent } = await claimed(t, {});
  assert.deepEqual(await serviceFor("other").completeTask("complete-1", empty), { kind: "notFound" });
  assert.deepEqual(await serviceFor("stranger", []).completeTask("complete-2", empty), { kind: "notFound" });
  assert.deepEqual(sent, []);
});

test("an operator claims and completes a task for which the model names no group, with its form or without, and nobody else does", async (t) => {
  const { metadata: _, ...bare } = plain;
  const form = { fields: [{ key: "approved", type: "boolean" }] as const } as const;
  for (const [task, entries] of [[bare, empty], [{ ...bare, metadata: { form } }, oneValue]] as const) {
    const { service, serviceFor, sent } = await claimed(t, { task, groups: ["operators"] });
    for (const groups of [["reviewers"], []]) {
      assert.deepEqual(await serviceFor("demo-user", groups).completeTask("complete-1", entries), { kind: "notFound" });
      assert.deepEqual(await serviceFor("other", groups).claimTask(task.id, { actionId: "claim-2", expectedGeneration: 1 }), { kind: "notFound" });
    }
    assert.deepEqual(sent, []);
    const answer = await service.completeTask("complete-2", entries);
    assert.ok(answer.kind === "result" && answer.result.state === "committed", JSON.stringify(answer));
    assert.deepEqual(sent, [entries.submittedValues.map(({ key, value }) => ({ name: key, value }))]);
  }
});

type Port = Parameters<typeof emptyCompletion>[0];
type Expected = NonNullable<Awaited<ReturnType<Port["userTask"]>>>["expectedEntries"];
const text = (value: string) => ({ kind: "string", value }) as const;

/** What is said of a task of `processInstanceId`, hosted by `host-1`, whose model `expected`s that and whose instance holds `variables`. */
async function meaningOf(expected: Expected | "unreadable", variables: Readonly<Record<string, ReturnType<typeof text>>> | "unavailable" | (() => Promise<never>) = {}, processInstanceId = "host-1") {
  const visible = {
    registration: { instance: { processInstanceId: "host-1", definition }, locator: "private:host-1" }, task: { ...plain, id: { ...plain.id, processInstanceId } },
  } as unknown as Parameters<ReturnType<typeof emptyCompletion>>[0];
  return await emptyCompletion({
    userTask: async ({ processId, version }, elementId) => {
      assert.deepEqual([processId, version, elementId], ["P", 1, "Review"]);
      return expected === "unreadable" ? null : { expectedEntries: expected };
    },
    catalogs: { readCalledDefinition: async () => assert.fail("no other file has the task") },
    gateway: { readWorkDetail: async ({ inputVariableNames }) => {
      if (variables === "unavailable") return { status: "unavailable" };
      if (typeof variables === "function") return await variables();
      const names = [...new Set(inputVariableNames)];
      assert.equal(names.length, inputVariableNames.length);
      return { status: "found", detail: { task: visible.task, inputVariables: names.flatMap((name) => name in variables ? [{ name, value: variables[name]! }] : []) } };
    } },
  })(visible);
}

const copy = (from: string, to: string, isCovered = false) => ({ from, to, isCovered });

test("what completing a task means: nothing, a refusal, values taken over, or what nobody can tell", async () => {
  assert.equal(await meaningOf(null), undefined);
  assert.deepEqual(await meaningOf({ names: ["Out"], standIns: null, computed: [] }, { Out: text("a") }), { kind: "refused" });
  const two = { names: ["Out", "Note"], standIns: [copy("Out", "Result"), copy("Note", "Memo", true)], computed: [] };
  assert.deepEqual(await meaningOf(two, { Out: text("a"), Result: text("b") }), { kind: "missing", names: ["Note"] });
  assert.deepEqual(await meaningOf(two), { kind: "missing", names: ["Out", "Note"] });
  const said = await meaningOf(two, { Out: text("a"), Note: text("n"), Result: text("b"), Memo: text("its own") });
  assert.ok(said?.kind === "takesOver");
  assert.deepEqual(said.values, [
    { from: "Out", value: text("a"), to: "Result", replaced: text("b") }, { from: "Note", value: text("n"), to: "Memo", replaced: { kind: "unsupported" } },
  ]);
  const one = { names: ["Out"], standIns: [copy("Out", "Result")], computed: [] };
  const versionOf = async (variables: Record<string, ReturnType<typeof text>>) => {
    const meaning = await meaningOf(one, variables);
    return meaning?.kind === "takesOver" ? [meaning.version, meaning.values[0]?.replaced.kind] : meaning;
  };
  const versions = [await versionOf({ Out: text("a") }), await versionOf({ Out: text("a"), Result: text("b") }), await versionOf({ Out: text("b"), Result: text("b") })];
  assert.deepEqual(versions.map((version) => (version as string[])[1]), ["absent", "string", "string"]);
  assert.equal(new Set(versions.map((version) => (version as string[])[0])).size, 3);
  assert.deepEqual(await versionOf({ Out: text("a") }), versions[0]);
  const second = { names: ["Out", "Note"], standIns: [copy("Note", "Result")], computed: [] };
  assert.deepEqual(await meaningOf(second, { Note: text("n") }), { kind: "missing", names: ["Out"] });
  const versionOfSecond = async (out: string, note: string) => {
    const meaning = await meaningOf(second, { Out: text(out), Note: text(note) });
    assert.ok(meaning?.kind === "takesOver");
    assert.deepEqual([meaning.values.map(({ from }) => from), meaning.copiedNowhere], [["Note"], ["Out"]]);
    return meaning.version;
  };
  assert.equal(await versionOfSecond("a", "n"), await versionOfSecond("b", "n"), "the person was told nothing of what Out holds");
  assert.notEqual(await versionOfSecond("a", "n"), await versionOfSecond("a", "m"));
  const none = await meaningOf({ names: ["Out"], standIns: [], computed: [] }, { Out: text("a") });
  assert.ok(none?.kind === "takesOver");
  assert.deepEqual([none.values, none.copiedNowhere], [[], ["Out"]]);
  assert.deepEqual(await meaningOf("unreadable"), { kind: "notKnown" });
  assert.deepEqual(await meaningOf(null, {}, "called-1"), { kind: "notKnown" });
});

test("while the engine fails or stays silent, nothing is said of what the task asks for", async (t) => {
  const expected = { names: ["Out"], standIns: [copy("Out", "Result")], computed: [] };
  await assert.rejects(meaningOf(expected, "unavailable"), WorkTaskNeedsNotKnownError);
  const failure = new Error("connection lost");
  await assert.rejects(meaningOf(expected, async () => { throw failure; }), (error) => error instanceof WorkTaskNeedsNotKnownError && error.cause === failure);
  t.mock.timers.enable({ apis: ["setTimeout"] });
  const asked = Promise.withResolvers<void>();
  const silent = assert.rejects(meaningOf(expected, () => { asked.resolve(); return new Promise(() => undefined); }), WorkTaskNeedsNotKnownError);
  await asked.promise;
  t.mock.timers.tick(5_000);
  await silent;
});

type Options = Readonly<{
  task?: PublicWorkTask["task"];
  emptyCompletion?: () => Promise<PublicEmptyCompletion | undefined>;
  catalog?: () => null;
  groups?: string[];
}>;

/** The services over one open task that `demo-user`, a member of `groups`, has claimed. */
async function claimed(t: Readonly<{ after(done: () => Promise<void>): void }>, { task = plain, emptyCompletion = async () => undefined, catalog = () => null, groups = ["reviewers"] }: Options) {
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
  const serviceFor = (id: string, ofGroups = groups) => {
    const actors = new FakeActorResolver({ id, groups: ofGroups });
    const work = new WorkService({
      ends: { hasKnownEnd: async () => false }, hasUnrecordedInstances: async () => false, repository, gateway, actors,
      authorization: new TaskAuthorizationPolicy("operators"), operationsAuthorization: new OperationsAuthorizationPolicy("operators"),
      catalogs: { readHumanTaskCatalog: async () => catalog(), readCalledDefinition: async () => null }, limits: { maxProcesses: 10, maxTasks: 10 },
      reportUnread: (failure) => assert.fail(failure),
    });
    const details = new WorkTaskDetailService({ work, gateway, emptyCompletion });
    return { details, work, service: new WorkMutationService({
      inPersonsTime: withoutPerson,
      work, details, actors, operationsAuthorization: new OperationsAuthorizationPolicy("operators"), repository, gateway, outbox, reportFailure: () => undefined,
      auditEvents: { create: (input: Omit<WorkAuditEvent, "eventId" | "recordedAt">): WorkAuditEvent =>
        ({ eventId: `event-${String(events += 1)}`, recordedAt: "2026-12-29T10:00:00.000Z", ...structuredClone(input) }) },
    }) };
  };
  const { service, details, work } = serviceFor("demo-user");
  assert.equal((await service.claimTask(task.id, { actionId: "claim-1", expectedGeneration: 0 })).kind, "claimed");
  const detail = async () => {
    const read = await details.getTaskDetail(task.id);
    assert.ok(read !== null);
    const { workTask: _workTask, ...rest } = read;
    return rest;
  };
  return { service, detail, list: async () => await work.listTasks(), sent, answers, serviceFor: (id: string, ofGroups?: string[]) => serviceFor(id, ofGroups).service };
}

test("a value that a parameter computes from is not said to go nowhere, and what is computed is named", async () => {
  const said = await meaningOf({ names: ["Out", "Note"], standIns: [], computed: [{ to: "Far", from: ["Out"] }] }, { Out: text("a"), Note: text("n") });
  assert.ok(said?.kind === "takesOver");
  assert.deepEqual([said.values, said.computed, said.copiedNowhere], [[], ["Far"], ["Note"]]);
});
