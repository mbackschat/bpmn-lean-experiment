/** The search in the pages of the open tasks beside the one in the whole list, over SQLite and over the real database. */
import assert from "node:assert/strict";

import type { PostgresqlQuery, PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { WorkTaskList } from "@bpmn-lean/platform-work";
import type { WorkTaskPage } from "@bpmn-lean/platform-work";

import { claimInput, releaseInput } from "../../../../modules/work/test/support/work-repository-contract.ts";
import { maxAgeMs, openLists, reviewOf } from "./open-lists.ts";
import type { OpenLists } from "./open-lists.ts";
import { allPages, comparePagesWithWholeList, tasksFor } from "./pages-beside-whole-list.ts";

const ada = { id: "ada", groups: ["reviewers"] };
const otto = { id: "otto", groups: ["operators"] };

const named = ({ value }: WorkTaskPage): readonly string[] => value.tasks.map(({ hostingInstance, task }) => `${hostingInstance.processInstanceId}/${String(task.id.activation)}`);
const calledFrom = (caller: string, call: string) => `call:${String(Buffer.byteLength(caller))}:${caller}:${String(Buffer.byteLength(call))}:${call}:1`;

const ofTask = <Input extends Readonly<{ audit: object }>>(input: Input, id: string, activation: number): Input => {
  const task = reviewOf(id, activation);
  return { ...input, task, audit: Object.fromEntries(Object.entries(input.audit).map(([name, event]) => [name, { ...event as object, ...task }])) };
};
async function claim(p: OpenLists, actorId: string, id: string, activation = 1, generation = 0): Promise<void> {
  const action = `claim-${id}-${String(activation)}-${String(generation)}`;
  assert.equal((await p.work.claimTask(ofTask(claimInput(action, actorId, generation, action), id, activation))).kind, "claimed");
}
async function release(p: OpenLists, actorId: string, id: string, generation: number): Promise<void> {
  const action = `release-${id}-${String(generation)}`;
  assert.equal((await p.work.releaseTask(ofTask(releaseInput(action, actorId, generation, action), id, 1))).kind, "released");
}

/** The business keys of instances that were started and not read yet, by the started instance and the one that has the key. */
async function giveKeys(runtime: PostgresqlRuntime, keys: readonly (readonly [host: string, own: string, processId: string, key: string])[]): Promise<void> {
  for (const key of keys) {
    await runtime.query({
      text: "INSERT INTO bpmn_platform.operate_business_keys (hosting_process_instance_id, process_instance_id, process_id, business_key) VALUES ($1, $2, $3, $4)", values: key.map((part) => Buffer.from(part)),
    });
  }
}

function listened(runtime: PostgresqlRuntime): Readonly<{ over: PostgresqlRuntime; sent: PostgresqlQuery[] }> {
  const sent: PostgresqlQuery[] = [];
  return { sent, over: { query: async <Row extends PostgresqlRow>(query: PostgresqlQuery) => { sent.push(query); return await runtime.query<Row>(query); } } as unknown as PostgresqlRuntime };
}
const searchesIn = (sent: readonly PostgresqlQuery[]): number => sent.filter(({ text }) => text.includes("strpos(")).length;

export const searchedTasksContract: Readonly<Record<string, (runtime: PostgresqlRuntime) => Promise<void>>> = {
  "a search finds the same tasks as one in the whole list, page by page, by whatever a task, its instance and those that called it are known": async (runtime) => {
    const p = openLists(runtime);
    const [middle, inner] = [calledFrom("called", "Pay"), calledFrom(calledFrom("called", "Pay"), "Check")];
    p.engine.groups.set("a", ["reviewers", "clerks", null, "reviewers"]);
    p.engine.groups.set("b", ["clerks", "clerks"]);
    p.engine.groups.set("c", ["reviewers", "Ünïts", "reviewers"]);
    p.engine.steps.set("called", { elementId: "Review", processInstanceId: inner });
    // Too long for an entry of the index.
    p.engine.steps.set("long", { elementId: `Step_${"x1".repeat(700)}_End` });
    const more = Array.from({ length: 5 }, (_, index) => `m-${String(index)}`);
    await p.start("a", "b", "c", "called", "long", "100%_sure", ...more);
    await giveKeys(runtime, [
      ["a", "a", "Order", "ORD-2027-17"], ["b", "b", "Order", "ord-2027-18"], ["called", "called", "Shop", "Cart 4711"], ["called", middle, "Payment", "PAY-99"], ["called", inner, "Credit", "K-3"],
    ]);
    await p.turn();
    assert.deepEqual(p.reported, []);
    await claim(p, "ada", "c", 1);
    await claim(p, "ben", "a", 4);
    await claim(p, "Zoë Reviewer", "m-1");
    await claim(p, "ada", "m-2");
    for (const find of [
      "review", "REVIEW order", "ord-2027", "17", "ord-2027 clerks", "4711", "pay-99", "k-3 cart", "payment review", "clerks", "reviewers", "ÜNÏTS", "u", "zoë", "reviewer zoë", "ada", "ben clerks", "_end", "x1x1 long",
      "100%_", "%", "_", "\\", "'", "nobody has this", "m- review", "m-4", "a", "  m-3   Review ", "\0",
    ]) await comparePagesWithWholeList(runtime, maxAgeMs, find);
    for (const shownTasks of [1, 2, 3, 100]) {
      const pages = await allPages(tasksFor(runtime, maxAgeMs, ada, { shownTasks }).list, WorkTaskList.Inbox, "m-");
      assert.deepEqual([pages.flatMap(named), pages.length, pages.map(({ tasksOfList }) => tasksOfList)], [["m-2/1", "m-0/1", "m-3/1", "m-4/1"], Math.ceil(4 / shownTasks), pages.map(() => 4)]);
    }
    const byKeyBetween = await tasksFor(runtime, maxAgeMs, ada).list.read(WorkTaskList.Inbox, null, { find: "pay-99" });
    assert.deepEqual(byKeyBetween.value.tasks.map(({ businessKeys }) => businessKeys), [{
      thisProcess: { processId: "Credit", businessKey: "K-3" }, between: [{ processId: "Payment", businessKey: "PAY-99" }], originalProcess: { processId: "Shop", businessKey: "Cart 4711" },
    }]);
  },

  "every page of a search goes on where the one before it ended, also of a group and of a person with more matches than are counted": async (runtime) => {
    const p = openLists(runtime);
    const ids = Array.from({ length: 12 }, (_, index) => `i-${String(index).padStart(2, "0")}`);
    for (const id of ids.slice(8)) p.engine.groups.set(id, ["clerks"]);
    await p.start(...ids);
    await p.turn();
    for (const id of ids.slice(0, 4)) await claim(p, "ada", id);
    const person = { id: "ada", groups: ["reviewers", "clerks", "operators"] };
    for (const countedTasks of [1, 2, 3, 100]) {
      for (const shownTasks of [1, 2, 3, 5]) {
        const { list } = tasksFor(runtime, maxAgeMs, person, { countedTasks, shownTasks });
        const pages = await allPages(list, WorkTaskList.Inbox, "i- review");
        assert.deepEqual(pages.flatMap(named), ids.map((id) => `${id}/1`), `${String(countedTasks)} counted, ${String(shownTasks)} shown`);
        if (pages.length > 1) assert.equal(pages[0].tasksOfList, Math.max(Math.min(12, countedTasks + 1), pages[0].value.tasks.length));
        assert.deepEqual((await allPages(list, WorkTaskList.Claimed, "ada")).flatMap(named), ids.slice(0, 4).map((id) => `${id}/1`));
      }
    }
  },

  "nobody finds or is told of a task that they may not see, and who has claimed one is found by operators alone": async (runtime) => {
    const p = openLists(runtime);
    p.engine.groups.set("a", ["clerks"]);
    await p.start("a", "b");
    await giveKeys(runtime, [["a", "a", "Order", "SECRET-1"]]);
    await p.turn();
    await claim(p, "carol", "b");
    const answer = async (person: typeof ada, which: WorkTaskList, find: string) => {
      const page = await tasksFor(runtime, maxAgeMs, person).list.read(which, null, { find });
      return [named(page), page.tasksOfList, page.value.unsearchedBusinessKeys];
    };
    assert.deepEqual(await answer(ada, WorkTaskList.Inbox, "secret-1"), [[], 0, undefined]);
    assert.deepEqual(await answer({ id: "cleo", groups: ["clerks"] }, WorkTaskList.Inbox, "secret-1"), [["a/1"], 1, undefined]);
    assert.deepEqual(await answer({ id: "carol", groups: ["reviewers"] }, WorkTaskList.Inbox, "carol"), [[], 0, undefined], "the inbox does not say who holds a task");
    assert.deepEqual(await answer(otto, WorkTaskList.Claimed, "carol"), [["b/1"], 1, undefined]);
    // Of a task that lacks a key whoever may see it is told, unless it was found without that key.
    await runtime.query({ text: "UPDATE bpmn_platform.work_open_tasks SET lacks_keys = true WHERE process_instance_id = $1", values: [Buffer.from("a")] });
    assert.deepEqual(await answer(ada, WorkTaskList.Inbox, "other"), [[], 0, undefined]);
    assert.deepEqual(await answer({ id: "cleo", groups: ["clerks"] }, WorkTaskList.Inbox, "other"), [[], 0, true]);
    assert.deepEqual(await answer({ id: "cleo", groups: ["clerks"] }, WorkTaskList.Inbox, "review"), [["a/1"], 1, undefined]);
  },

  "an open page that asks for itself gets the tasks that it shows as they are, and a new match only with the next search": async (runtime) => {
    const p = openLists(runtime);
    await p.start("a", "b", "c", "d");
    await p.turn();
    const { over, sent } = listened(runtime);
    let person: Readonly<{ id: string; groups: readonly string[] }> = ada;
    const more = { shownTasks: 10, sharedForMs: 600_000, actors: { resolveActor: () => person } };
    const { list, reported } = tasksFor(over, maxAgeMs, ada, more);
    const ask = async (isRepeated: boolean, find = "review", which: WorkTaskList = WorkTaskList.Inbox) => {
      sent.length = 0;
      const page = await list.read(which, null, { find, isRepeated });
      assert.deepEqual([page.tasksOfList, page.value.unread, reported], [page.value.tasks.length, undefined, []], "the page is the whole list, and what has left it is no failure");
      return [named(page), searchesIn(sent)];
    };
    assert.deepEqual(await ask(true), [["a/1", "b/1", "c/1", "d/1"], 1], "nothing is remembered yet");
    await p.start("e");
    await p.turn();
    await claim(p, "ben", "a");
    await claim(p, "ada", "c");
    await p.work.recordObservation("d", "closed");
    assert.deepEqual(await ask(true), [["b/1", "c/1"], 0], "what somebody else has claimed or what is over is gone at once");
    assert.deepEqual(await ask(true, "review e"), [["c/1", "b/1", "e/1"], 1], "another search is one of its own");
    await release(p, "ben", "a", 1);
    assert.deepEqual(await ask(true), [["a/1", "b/1", "c/1"], 0]);
    assert.deepEqual(await ask(false), [["c/1", "a/1", "b/1", "e/1"], 1], "whoever types, turns the page or loads it anew gets all");
    assert.deepEqual(await ask(true), [["c/1", "a/1", "b/1", "e/1"], 0]);
    person = { ...ada, groups: [] };
    assert.deepEqual(await ask(true), [[], 1], "nothing that was found in a group is shown to somebody who has left it");
    person = { ...ada, id: "anna" };
    assert.deepEqual(await ask(true), [["a/1", "b/1", "e/1"], 1], "nobody gets what somebody else has found");
    person = otto;
    assert.deepEqual(await ask(true, "ada", WorkTaskList.Claimed), [["c/1"], 1]);
    await release(p, "ada", "c", 1);
    assert.deepEqual(await ask(true, "ada", WorkTaskList.Claimed), [[], 0]);
    person = ada;
    const { list: impatient } = tasksFor(over, maxAgeMs, ada, { ...more, searchedForMs: 0 });
    await impatient.read(WorkTaskList.Inbox, null, { find: "review", isRepeated: true });
    sent.length = 0;
    await impatient.read(WorkTaskList.Inbox, null, { find: "review", isRepeated: true });
    assert.equal(searchesIn(sent), 1, "after its time the search goes through the list again");
    const { list: short } = tasksFor(over, maxAgeMs, ada, { ...more, shownTasks: 2 });
    const first = await short.read(WorkTaskList.Inbox, null, { find: "review" });
    await claim(p, "ben", "b");
    const again = await short.read(WorkTaskList.Inbox, null, { find: "review", isRepeated: true });
    assert.deepEqual([named(first), first.tasksOfList, named(again), again.tasksOfList, again.next], [["a/1", "b/1"], 5, ["a/1"], 5, first.next], "a part of the list goes on telling how many there were, also with the one of the instance that is over");
  },

  "notices of tasks that cannot be shown are searched with the tasks, for operators": async (runtime) => {
    const p = openLists(runtime);
    await p.start("a", "b");
    await p.turn();
    await runtime.query({
      text: "UPDATE bpmn_platform.work_instance_readings SET unsupported_tasks_json = $1 WHERE process_instance_id = $2",
      values: [JSON.stringify([{ processInstanceId: "b", elementId: "Sign", reason: "formKey" }]), Buffer.from("b")],
    });
    for (const find of ["sign", "review", "b", "a sign"]) await comparePagesWithWholeList(runtime, maxAgeMs, find);
    const { list } = tasksFor(runtime, maxAgeMs, otto);
    assert.equal((await list.read(WorkTaskList.Inbox, null, { find: "review" })).value.unsupportedTasks, undefined);
    assert.equal((await list.read(WorkTaskList.Inbox, null, { find: "sign" })).value.unsupportedTasks !== undefined, true);
  },
};
