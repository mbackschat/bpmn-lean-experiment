/** The search in the list of tasks: by what a task is found, who finds it, and what an answer that may lack matches says of itself. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeWorkTaskSnapshot } from "@bpmn-lean/platform-contracts";
import { FakeActorResolver, OperationsAuthorizationPolicy, TaskAuthorizationPolicy } from "@bpmn-lean/platform-identity-policy";
import { ClaimsForbiddenError, PostgresqlWorkSnapshotService, TaskBusinessKeys, WorkTaskList } from "@bpmn-lean/platform-work";
import type { PostgresqlWorkSnapshotReader, SystemWorkTask } from "@bpmn-lean/platform-work";

type SystemWorkSnapshot = Awaited<ReturnType<PostgresqlWorkSnapshotReader["read"]>>["value"];

const instance = (processInstanceId: string, processId = "Order") => ({
  processInstanceId,
  definition: {
    processId, version: 1, source: { kind: "bpmnSource", id: "order.bpmn", sha256: "a".repeat(64), byteLength: 1, declaredEncoding: null, decodedAs: "UTF-8" },
    semanticProfile: "profile", startCapabilities: { messageStarts: [], timerStarts: [] }, sourceOverlay: null,
  },
} as SystemWorkTask["registration"]["instance"]);

type Made = Readonly<{ host?: string; own?: string; name?: string | null; elementId?: string; group?: string; claimedBy?: string; namedPerson?: string; generation?: number; processId?: string; calledProcessId?: string }>;
const task = ({ host = "host", own = host, name = null, elementId = "Step", group = "reviewers", claimedBy, namedPerson, generation = claimedBy === undefined ? 0 : 1, processId, calledProcessId }: Made): SystemWorkTask => ({
  registration: { instance: instance(host, processId), locator: "private", observation: "active" },
  task: { id: { processInstanceId: own, elementId, activation: 1 }, name, state: "active", metadata: { assignment: { candidates: [{ kind: "group", id: group }] } },
    ...(calledProcessId === undefined ? {} : { calledProcess: { processId: calledProcessId, version: 1, sourceSha256: "b".repeat(64) } }), ...(namedPerson === undefined ? {} : { namedPerson }) },
  storedClaim: { claimGeneration: generation, claim: claimedBy === undefined ? null : { actorId: claimedBy, generation } },
  structuredTask: null,
} as SystemWorkTask);

/** `keys` has the business key of an instance by `host/own`, and `callers` the instances that a called one was reached through. */
function listOf(tasks: readonly SystemWorkTask[], { keys = {}, callers = {}, damaged = 0, groups = ["reviewers"], shownTasks = 100, ...more }: Partial<SystemWorkSnapshot> & Readonly<{
  keys?: Readonly<Record<string, string>>; callers?: Readonly<Record<string, readonly string[]>>; damaged?: number; groups?: readonly string[]; shownTasks?: number;
}> = {}) {
  const state = { damaged, isAway: false, asked: [] as string[], reported: 0, read: 0 };
  const taskKeys = new TaskBusinessKeys({
    reader: { readBusinessKeys: async (instances) => {
      const ids = instances.map(({ hostingProcessInstanceId, processInstanceId }) => `${hostingProcessInstanceId}/${processInstanceId}`);
      state.asked.push(...ids);
      if (state.isAway) throw new Error("the store is away");
      return { damaged: state.damaged, keys: ids.flatMap((id, index) => keys[id] === undefined ? [] : [{ ...instances[index]!, processId: "Credit", businessKey: keys[id] }]) };
    } },
    callersWithin: (_, own) => callers[own] ?? [],
    reportFailure: () => { state.reported += 1; },
  });
  const refuse = async () => assert.fail("a list asks for no single task");
  // An instance is as old as its first task here.
  const hosts = [...new Set(tasks.map(({ registration }) => registration.instance.processInstanceId))];
  const listed = tasks.map((item) => ({ ...item, place: hosts.indexOf(item.registration.instance.processInstanceId) + 1 }));
  const service = new PostgresqlWorkSnapshotService({
    shownTasks, countedTasks: 1_000, reader: { read: async () => (state.read += 1, { value: { tasks: listed, unsupportedTasks: [], unread: [], ...more }, freshness: null }) },
    lookup: { find: refuse }, registrations: { getProcessRegistration: refuse, getClaim: refuse },
    callersOf: () => [],
    withoutRecord: async () => assert.fail("every instance here has a record"),
    actors: new FakeActorResolver({ id: "ada", groups: [...groups] }),
    authorization: new TaskAuthorizationPolicy("operators"), operationsAuthorization: new OperationsAuthorizationPolicy("operators"),
  });
  const answer = async (find: string) => {
    const value = await taskKeys.addTo((await service.listTasks(taskKeys.questionOf({ find }, WorkTaskList.Inbox))).value, find);
    return decodeWorkTaskSnapshot(JSON.parse(JSON.stringify(value)));
  };
  const claimed = async (find?: string) => decodeWorkTaskSnapshot(JSON.parse(JSON.stringify(
    await taskKeys.addTo((await service.listTasks(taskKeys.questionOf(find === undefined ? {} : { find }, WorkTaskList.Claimed))).value, find, true))));
  return { state, answer, claimed, found: async (find: string) => (await answer(find)).tasks.map(({ task: { id } }) => id.elementId) };
}

test("a task is found by what its row shows, each word in any of it", async () => {
  const { found } = listOf([
    task({ elementId: "Review_1", name: "Review the order", host: "order-0815", group: "clerks" }),
    task({ elementId: "Check_1", name: null, host: "order-0815", own: "credit-0816", processId: "Purchase" }),
  ], { groups: ["reviewers", "clerks"] });
  for (const find of ["the REVIEW", "review_1", "0815 clerks", "order review clerks"]) assert.deepEqual(await found(find), ["Review_1"], find);
  for (const find of ["check", "purch 0815", "0816", "reviewers"]) assert.deepEqual(await found(find), ["Check_1"], find);
  assert.deepEqual((await found("0815")).toSorted(), ["Check_1", "Review_1"]);
  assert.deepEqual(await found("0815 absent"), []);
});

test("a task of a called process is found by that process's ID, also where no instance has a business key", async () => {
  const { found } = listOf([task({ elementId: "Check", host: "order", own: "called", calledProcessId: "Credit" }), task({ elementId: "Pack", host: "order" })]);
  assert.deepEqual([await found("credit"), await found("credit order"), await found("order")], [["Check"], ["Check"], ["Check", "Pack"]]);
});

test("a task that the list cannot show is found by the ID of the called process that its notice names", async () => {
  const calledProcess = { processId: "Credit", version: 1, sourceSha256: "b".repeat(64) };
  const { answer } = listOf([], { groups: ["operators"], unsupportedTasks: [{ hostingInstance: instance("order"), entry: { processInstanceId: "called", elementId: "Assigned", reason: "assignee", calledProcess } }] });
  assert.deepEqual((await answer("credit order")).unsupportedTasks?.map(({ entry }) => entry.elementId), ["Assigned"]);
});

test("a task is found by its own process's business key and the original one's, also in the part that its row cuts away", async () => {
  const long = `${"x".repeat(300)}-END`;
  const { found, answer } = listOf([
    task({ elementId: "Pack", host: "order" }), task({ elementId: "Check", host: "order", own: "credit" }), task({ elementId: "Other", host: "other" }),
  ], { keys: { "order/order": "Order 4711", "order/credit": long } });
  assert.deepEqual([await found("471"), await found("pack 4711"), await found("x-end check")], [["Check", "Pack"], ["Pack"], ["Check"]]);
  assert.equal("unsearchedBusinessKeys" in await answer("other"), false);
});

test("a task is found by the key of every process that it was reached through, and of no other one", async () => {
  const { state, found } = listOf([
    task({ elementId: "Check", host: "order", own: "credit" }), task({ elementId: "Book", host: "order", own: "payment" }), task({ elementId: "Ship", host: "order", own: "delivery" }),
  ], {
    keys: { "order/order": "ORDER-1", "order/payment": "PAY-22", "order/credit": "CREDIT-333", "order/delivery": "SHIP-4" },
    callers: { credit: ["payment", "order"], payment: ["order"], delivery: ["order"] },
  });
  assert.deepEqual(await found("pay-22"), ["Check", "Book"]);
  assert.equal(new Set(state.asked).size, 4, "no other instance");
  assert.deepEqual([await found("order-1 pay-22 credit-333"), await found("ship-4"), await found("ship-4 pay-22")], [["Check"], ["Ship"], []]);
});

test("a match by the key of a process in between is explained in its row, and any other match shows no such key", async () => {
  const { answer } = listOf([task({ elementId: "Check", host: "order", own: "credit" })], {
    keys: { "order/order": "ORDER-1", "order/payment": "PAY-22", "order/batch": "BATCH-22", "order/credit": "CREDIT-333" }, callers: { credit: ["payment", "batch", "order"] },
  });
  const key = (businessKey: string) => ({ processId: "Credit", businessKey });
  const shown = { thisProcess: key("CREDIT-333"), originalProcess: key("ORDER-1") };
  const keysFor = async (find: string) => (await answer(find)).tasks[0]?.businessKeys;
  assert.deepEqual(await keysFor("check"), shown);
  assert.deepEqual(await keysFor("order-1"), shown);
  assert.deepEqual(await keysFor("pay-22 check"), { ...shown, between: [key("PAY-22")] });
  assert.deepEqual(await keysFor("batch-22 pay"), { ...shown, between: [key("PAY-22"), key("BATCH-22")] });
  assert.deepEqual(await keysFor("-22"), { ...shown, between: [key("PAY-22")] }, "one reason is enough");
});

test("keys that cannot be read are said to be unsearched, and keep nobody from the matches by anything else", async () => {
  const { state, answer } = listOf([task({ elementId: "Pack" }), task({ elementId: "Check" })], { keys: { "host/host": "4711" } });
  state.isAway = true;
  const { tasks, unsearchedBusinessKeys } = await answer("pack");
  assert.deepEqual([tasks.length, tasks[0]?.businessKeys, unsearchedBusinessKeys, state.reported], [1, undefined, true, 1]);
  await answer("4711");
  assert.equal(state.reported, 1, "one outage is told once");
  Object.assign(state, { isAway: false, damaged: 1 });
  assert.equal((await answer("4711")).unsearchedBusinessKeys, true);
});

test("what the reader may not see is neither found nor counted nor asked for", async () => {
  const { state, answer } = listOf([
    task({ elementId: "Mine", host: "a" }), task({ elementId: "Theirs", host: "b", group: "accountants" }), task({ elementId: "Taken", host: "c", claimedBy: "bob" }),
  ], {
    keys: { "a/a": "4711", "b/b": "4711", "c/c": "4711" },
    unsupportedTasks: [{ hostingInstance: instance("d"), entry: { processInstanceId: "d", elementId: "Assigned", reason: "assignee" } }],
  });
  assert.deepEqual(await answer("4711"), { ...await answer("mine") });
  for (const find of ["theirs", "accountants", "taken", "bob", "assigned"]) assert.deepEqual(await answer(find), { tasks: [] }, find);
  assert.deepEqual([...new Set(state.asked)], ["a/a"]);
});

test("an operator also finds the tasks that the list cannot show, and a hint that matches nothing is left out", async () => {
  const { answer } = listOf([], {
    groups: ["operators"], keys: { "d/d": "4711" },
    unsupportedTasks: [{ hostingInstance: instance("d"), entry: { processInstanceId: "d", elementId: "Assigned", reason: "assignee" } }],
  });
  for (const find of ["assigned", "4711"]) assert.equal((await answer(find)).unsupportedTasks?.length, 1, find);
  assert.deepEqual(await answer("review"), { tasks: [] });
});

const held = [
  task({ elementId: "Free", host: "a" }), task({ elementId: "Of_Bob", host: "b", claimedBy: "bob", group: "accountants" }),
  task({ elementId: "Mine", host: "c", claimedBy: "ada", group: "accountants" }), task({ elementId: "Of_Anna", host: "d", claimedBy: "anna" }),
];

test("an operator sees every claimed task of every group with its holder, in the order of the holders' names", async () => {
  const { claimed } = listOf(held, { groups: ["operators"], unsupportedTasks: [{ hostingInstance: instance("e"), entry: { processInstanceId: "e", elementId: "Assigned", reason: "assignee" } }] });
  const { tasks, ...rest } = await claimed();
  assert.deepEqual(tasks.map(({ task: { id }, claim }) => [id.elementId, claim?.actorId]), [["Mine", "ada"], ["Of_Anna", "anna"], ["Of_Bob", "bob"]]);
  assert.deepEqual(rest, {});
});

test("the holder is told that a release loses them the task for good exactly where they could not claim it again", async () => {
  const held = [
    task({ elementId: "Outside", host: "a", group: "accountants", namedPerson: "ada" }), task({ elementId: "Inside", host: "b", namedPerson: "ada" }),
    task({ elementId: "Claimed", host: "c", claimedBy: "ada" }), task({ elementId: "Free", host: "d" }),
    task({ elementId: "Stored", host: "e", group: "accountants", namedPerson: "ada", claimedBy: "ada", generation: 1 }), task({ elementId: "For_Anna", host: "f", group: "accountants", namedPerson: "anna" }),
  ];
  const lost = (snapshot: Awaited<ReturnType<ReturnType<typeof listOf>["answer"]>>) => snapshot.tasks.flatMap(({ task: { id }, lostByRelease }) => lostByRelease === true ? [id.elementId] : []);
  assert.deepEqual(lost(await listOf(held).answer("")), ["Outside", "Stored"]);
  assert.deepEqual(lost(await listOf(held, { groups: ["reviewers", "accountants"] }).answer("")), []);
  assert.deepEqual(lost(await listOf(held, { groups: ["operators"] }).claimed()), ["Outside", "Inside", "Claimed", "Stored"]);
});

test("a task that names a person is theirs at once, also outside its group, is nobody else's, and tells an operator whose it is", async () => {
  const named = [
    task({ elementId: "For_Ada", host: "a", group: "accountants", namedPerson: "ada" }), task({ elementId: "For_Anna", host: "b", namedPerson: "anna" }),
    task({ elementId: "Freed", host: "c", namedPerson: "anna", generation: 2 }), task({ elementId: "Freed_elsewhere", host: "d", group: "accountants", namedPerson: "ada", generation: 2 }),
    task({ elementId: "Taken_on", host: "e", namedPerson: "anna", claimedBy: "ada", generation: 3 }),
  ];
  const { answer, claimed } = listOf(named, { groups: ["reviewers"] });
  const { tasks } = await answer("");
  assert.deepEqual(tasks.map(({ task: { id }, claim, claimGeneration, claimableByCurrentActor }) => [id.elementId, claim?.actorId, claimGeneration, claimableByCurrentActor]),
    [["For_Ada", "ada", 1, false], ["Taken_on", "ada", 3, false], ["Freed", undefined, 2, true]]);
  assert.equal(JSON.stringify(tasks).includes("anna"), false, "the name of whom the model names is told to nobody who may not see it");
  for (const find of ["anna", "for_anna", "elsewhere"]) assert.deepEqual(await answer(find), { tasks: [] }, find);
  await assert.rejects(claimed(), ClaimsForbiddenError);
  const overseen = await listOf(named, { groups: ["operators"] }).claimed();
  assert.deepEqual(overseen.tasks.map(({ task: { id }, claim }) => [id.elementId, claim]), [
    ["For_Ada", { actorId: "ada", generation: 1 }], ["Taken_on", { actorId: "ada", generation: 3 }], ["For_Anna", { actorId: "anna", generation: 1 }],
  ]);
  assert.deepEqual((await listOf(named, { groups: ["operators"] }).claimed("anna")).tasks.map(({ task: { id } }) => id.elementId), ["For_Anna"]);
});

test("one person's tasks stand by their priority and age, and names beyond the first plane come last", async () => {
  const names = ["\u{1f600}", "\uffee", "anna", "ann", "Anna"];
  const { claimed } = listOf(names.flatMap((claimedBy, index) => [1, 2].map((part) => task({ elementId: `Of_${String(index)}`, host: `host-${String(part)}-${String(index)}`, claimedBy }))), { groups: ["operators"] });
  assert.deepEqual((await claimed()).tasks.map(({ claim, hostingInstance }) => `${claim!.actorId} ${hostingInstance.processInstanceId}`),
    ["Anna host-1-4", "Anna host-2-4", "ann host-1-3", "ann host-2-3", "anna host-1-2", "anna host-2-2", "\uffee host-1-1", "\uffee host-2-1", "\u{1f600} host-1-0", "\u{1f600} host-2-0"]);
});

test("the list of claimed tasks is cut like the other one, and looks at each holder's name only a few times", async () => {
  const names = { read: 0 };
  const count = 4_000;
  const { claimed } = listOf(Array.from({ length: count }, (_, index) => {
    const made = task({ elementId: "Check", host: `host-${String(index)}` });
    const actorId = `person-${String((index * 7) % 40).padStart(2, "0")}`;
    return { ...made, storedClaim: { claimGeneration: 1, claim: { get actorId() { names.read += 1; return actorId; }, generation: 1 } } };
  }), { groups: ["operators"], shownTasks: 500 });
  const { tasks, allTasks } = await claimed();
  assert.deepEqual([tasks.length, allTasks], [500, { counted: 1_000, isMore: true }]);
  assert.deepEqual([...new Set(tasks.map(({ claim }) => claim!.actorId))], ["person-00", "person-01", "person-02", "person-03", "person-04"]);
  assert.ok(names.read < 3 * count, `${String(names.read)} looks for ${String(count)} tasks`);
});

test("an operator sees the tasks for which the model names no group beside those of their own groups, and nobody else learns of one", async () => {
  const withoutGroup = (elementId: string, more: Made = {}) => {
    const { task: made, ...item } = task({ elementId, ...more });
    const { metadata: _, ...bare } = made;
    return { ...item, task: bare };
  };
  const tasks = [task({ elementId: "Of_reviewers", host: "a" }), withoutGroup("Open", { host: "b" }), withoutGroup("Of_Otto", { host: "c", claimedBy: "otto" }), withoutGroup("Mine", { host: "d", claimedBy: "ada" })];
  const keys = { "b/b": "4711" };
  const operators = listOf(tasks, { groups: ["operators"], keys });
  assert.deepEqual([await operators.found("host-nobody"), await operators.found("4711"), await operators.found("otto")], [[], ["Open"], []]);
  assert.deepEqual((await operators.answer("e")).tasks.map(({ task: { id }, claimableByCurrentActor }) => [id.elementId, claimableByCurrentActor]), [["Mine", false], ["Open", true]]);
  assert.deepEqual((await operators.claimed()).tasks.map(({ task: { id } }) => id.elementId), ["Mine", "Of_Otto"]);
  for (const groups of [["reviewers"], []]) {
    const others = listOf(tasks, { groups, keys });
    for (const find of ["open", "4711", "mine", "otto"]) assert.deepEqual(await others.answer(find), { tasks: [] }, find);
    assert.equal(others.state.asked.includes("b/b"), false);
  }
});

test("the list of claimed tasks is searched by the holder too, and no other list is", async () => {
  const { claimed, answer } = listOf(held, { groups: ["operators", "accountants"], keys: { "b/b": "4711" } });
  const names = async (find: string) => (await claimed(find)).tasks.map(({ task: { id } }) => id.elementId);
  assert.deepEqual([await names("bob 4711"), await names("ann accountants"), await names("free")], [["Of_Bob"], [], []]);
  assert.deepEqual(await answer("ada"), { tasks: [] });
});

test("nobody else gets the list of claimed tasks, nor learns from a search whether it has a match", async () => {
  const { state, claimed } = listOf(held, { groups: ["accountants", "reviewers"] });
  for (const find of [undefined, "bob", "nobody"]) await assert.rejects(claimed(find), ClaimsForbiddenError);
  assert.deepEqual([state.asked, state.read], [[], 0], "nothing is read for them");
});

test("a task behind the page is found, and matches that the page has no room for are counted", async () => {
  const tasks = Array.from({ length: 102 }, (_, index) => task({ elementId: `Step_${String(index + 1)}`, host: `host-${String(index + 1)}`, name: index < 101 ? "Approve" : "Pay" }));
  const { found, answer } = listOf(tasks);
  assert.deepEqual(await found("pay"), ["Step_102"]);
  const { tasks: shown, allTasks } = await answer("approve");
  assert.deepEqual([shown.length, allTasks], [100, { counted: 101 }]);
});

test("a search says of the list what the list says of itself", async () => {
  const { answer } = listOf([], { unread: [{ hostingInstance: instance("silent"), cause: "unanswered", sinceEpochMs: 1 }], lostRecords: 2 });
  assert.deepEqual(await answer("review"), { tasks: [], lostRecords: 2, unread: { causes: [{ cause: "unanswered", processInstances: 1, sinceEpochMs: 1 }] } });
});
