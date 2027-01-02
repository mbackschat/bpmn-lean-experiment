/** What the pages of the open tasks keep of what the whole list protected, over SQLite and over the real database. */
import assert from "node:assert/strict";
import { setTimeout as pause } from "node:timers/promises";

import { FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import type { DiagnosedFailure } from "@bpmn-lean/platform-contracts";
import type { PostgresqlQuery, PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { takingUp } from "@bpmn-lean/platform-operate";
import { PostgresqlInstanceLookRepository } from "@bpmn-lean/platform-recovery-runtime";
import { ClaimsForbiddenError, WorkSnapshotUnavailableError, WorkTaskList } from "@bpmn-lean/platform-work";
import type { PostgresqlWorkTaskListOptions, WorkTaskPage } from "@bpmn-lean/platform-work";

import { processPublication } from "../../../../modules/operate/test/support/process-instance-repository-contract.ts";
import { claimInput, completionBinding, releaseInput } from "../../../../modules/work/test/support/work-repository-contract.ts";
import { completeAs, maxAgeMs, openLists, operateOn, retryOf, reviewOf } from "./open-lists.ts";
import type { OpenLists } from "./open-lists.ts";
import { allPages, comparePagesWithWholeList, tasksFor } from "./pages-beside-whole-list.ts";

const ada = { id: "ada", groups: ["reviewers"] };
const anna = { id: "anna", groups: [] };
const otto = { id: "otto", groups: ["operators"] };

const named = ({ value }: WorkTaskPage): readonly string[] => value.tasks.map(({ hostingInstance, task }) => `${hostingInstance.processInstanceId}/${String(task.id.activation)}`);
const causes = ({ value }: WorkTaskPage) => Object.fromEntries((value.unread?.causes ?? []).map(({ cause, processInstances }) => [cause, processInstances]));

/** Each look by a server of its own, as if nobody had looked before. */
const look = async (runtime: PostgresqlRuntime, person: Parameters<typeof tasksFor>[2], which: WorkTaskList = WorkTaskList.Inbox, more: Partial<PostgresqlWorkTaskListOptions> = {}) =>
  await allPages(tasksFor(runtime, maxAgeMs, person, more).list, which);
const shownTo = async (...asked: Parameters<typeof look>) => (await look(...asked)).flatMap(named);

const ofTask = <Input extends Readonly<{ audit: object }>>(input: Input, id: string, activation: number): Input => {
  const task = reviewOf(id, activation);
  return { ...input, task, audit: Object.fromEntries(Object.entries(input.audit).map(([name, event]) => [name, { ...event as object, ...task }])) };
};
const namedIn = (id: string) => id.startsWith("named") ? { namedPerson: "anna" } : {};

async function claim(p: OpenLists, actorId: string, id: string, activation = 1, generation = 0): Promise<void> {
  const action = `claim-${id}-${String(activation)}-${String(generation)}`;
  assert.equal((await p.work.claimTask({ ...ofTask(claimInput(action, actorId, generation, action), id, activation), ...namedIn(id) })).kind, "claimed");
}
async function release(p: OpenLists, actorId: string, id: string, activation: number, generation: number): Promise<void> {
  const action = `release-${id}-${String(activation)}-${String(generation)}`;
  assert.equal((await p.work.releaseTask({ ...ofTask(releaseInput(action, actorId, generation, action), id, activation), ...namedIn(id) })).kind, "released");
}
async function cancel(runtime: PostgresqlRuntime, id: string): Promise<void> {
  const { incident: _incident, interaction: _retry, ...common } = retryOf(id);
  await operateOn(runtime, { ...common, interaction: { kind: "cancelInstance", processInstanceId: id } }, "committed");
}

/** `runtime` with the statements that were sent through it. */
function listened(runtime: PostgresqlRuntime): Readonly<{ over: PostgresqlRuntime; sent: PostgresqlQuery[] }> {
  const sent: PostgresqlQuery[] = [];
  return { sent, over: { query: async <Row extends PostgresqlRow>(query: PostgresqlQuery) => { sent.push(query); return await runtime.query<Row>(query); } } as unknown as PostgresqlRuntime };
}

/** The statement that asks for everything done with instances since they were read, and not only for what was done after a number. */
const goesThroughAllOwed = (text: string): boolean => text.includes("reading_owed") && text.includes("later_actions") && !text.includes("$1");

export const pagesOfTasksContract: Readonly<Record<string, (runtime: PostgresqlRuntime) => Promise<void>>> = {
  "the pages together have every task once in the order of the list, however many a page has: first what the person holds, then what is free": async (runtime) => {
    const p = openLists(runtime);
    const ids = ["a", "b", "c", "d", "e", "named-1", "named-2"];
    p.engine.groups.set("a", ["reviewers", "clerks", null, "reviewers"]);
    p.engine.groups.set("b", ["clerks", "clerks"]);
    p.engine.groups.set("c", [null, "reviewers", "reviewers"]);
    await p.start(...ids);
    await p.turn();
    await claim(p, "ada", "e");
    await claim(p, "ada", "c", 2);
    await claim(p, "ada", "a", 2);
    await claim(p, "ben", "a", 4);
    await release(p, "anna", "named-2", 1, 1);
    await comparePagesWithWholeList(runtime, maxAgeMs);
    // Ada no longer finds what she holds of the clerks, as she is none of them.
    assert.deepEqual(await shownTo(runtime, ada), ["c/2", "e/1", "a/1", "c/3", "d/1", "named-2/1"]);
    // Whom the model names finds the task without a group, until it is freed.
    assert.deepEqual(await shownTo(runtime, anna), ["named-1/1"]);
    assert.deepEqual(await shownTo(runtime, otto), ["a/3", "c/1"]);
    assert.deepEqual(await shownTo(runtime, { id: "ada", groups: ["clerks", "reviewers", "none-has-this"] }), ["a/2", "c/2", "e/1", "a/1", "b/1", "b/2", "c/3", "d/1", "named-2/1"]);
    for (const shownTasks of [1, 3, 5, 6, 7, 100]) {
      const pages = await look(runtime, ada, WorkTaskList.Inbox, { shownTasks });
      assert.deepEqual(pages.flatMap(named), ["c/2", "e/1", "a/1", "c/3", "d/1", "named-2/1"], String(shownTasks));
      assert.equal(pages.length, Math.ceil(6 / shownTasks));
      assert.deepEqual(new Set(pages.map(({ tasksOfList }) => tasksOfList)), new Set([6]));
    }
    // More than are counted are told as one more.
    const [counted] = await look(runtime, ada, WorkTaskList.Inbox, { countedTasks: 3 });
    assert.deepEqual([counted.tasksOfList, counted.value.allTasks], [4, { counted: 3, isMore: true }]);
  },

  "a higher priority comes first, and within one the twenty-first of an instance and its group comes after all others": async (runtime) => {
    const p = openLists(runtime);
    await p.start("a", "b", "parallel");
    await p.turn();
    // The columns are what the writer stores; `stored-open-task.test.ts` holds them against the tasks.
    const mark = async (id: string, activation: number, set: string) => {
      await runtime.query({ text: `UPDATE bpmn_platform.work_open_tasks SET ${set} WHERE process_instance_id = $1 AND activation = $2`, values: [Buffer.from(id), activation] });
    };
    await mark("b", 1, "rank = 10");
    await mark("a", 1, "stands_back = true");
    await mark("parallel", 2, "rank = 90");
    for (const shownTasks of [1, 2, 3, 4, 5]) {
      assert.deepEqual(await shownTo(runtime, ada, WorkTaskList.Inbox, { shownTasks }), ["b/1", "parallel/1", "parallel/3", "a/1", "parallel/2"], String(shownTasks));
    }
  },

  "claimed tasks are shown to operators alone, whoever holds them, in the order of the holders and page by page": async (runtime) => {
    const p = openLists(runtime);
    await p.start("a", "named-1", "parallel");
    await p.turn();
    for (const [holder, activation] of [["zoe", 1], ["ben", 2], ["Zora", 3]] as const) await claim(p, holder, "parallel", activation);
    await comparePagesWithWholeList(runtime, maxAgeMs);
    for (const shownTasks of [1, 2, 4]) {
      const pages = await look(runtime, otto, WorkTaskList.Claimed, { shownTasks });
      assert.deepEqual(pages.flatMap(({ value }) => value.tasks.map(({ claim: held, task }) => [held?.actorId, task.id.activation])), [["Zora", 3], ["anna", 1], ["ben", 2], ["zoe", 1]]);
      assert.equal(pages[0].tasksOfList, 4);
    }
    const { over, sent } = listened(runtime);
    await assert.rejects(tasksFor(over, maxAgeMs, ada).list.read(WorkTaskList.Claimed), ClaimsForbiddenError);
    assert.deepEqual(sent, [], "nothing is read for somebody who may not have it");
    const { list } = tasksFor(runtime, maxAgeMs, otto);
    const { next } = await list.read(WorkTaskList.Claimed);
    await assert.rejects(list.read(WorkTaskList.Inbox, next), TypeError, "a place of one list is none of the other");
  },

  "what somebody claims, frees or completes is right at the next look at every server, also while they share what holds for the whole list": async (runtime) => {
    const p = openLists(runtime);
    await p.start("a", "b", "c");
    await p.turn();
    const { over, sent } = listened(runtime);
    const servers = [1, 2].map(() => tasksFor(over, maxAgeMs, ada, { sharedForMs: 600_000, doneSharedForMs: 600_000, shownTasks: 10 }).list);
    const all = async () => await Promise.all(servers.map(async (list) => await list.read(WorkTaskList.Inbox)));
    await all();
    sent.length = 0;
    for (const page of await all()) assert.deepEqual([named(page), causes(page)], [["a/1", "b/1", "c/1"], {}]);
    assert.equal(sent.length, 4, "the page and what was done since the readings, for each of them");
    await claim(p, "ada", "c");
    for (const page of await all()) assert.deepEqual(named(page), ["c/1", "a/1", "b/1"]);
    await claim(p, "ben", "a");
    for (const page of await all()) assert.deepEqual(named(page), ["c/1", "b/1"]);
    await release(p, "ben", "a", 1, 1);
    await completeAs(p.work, { ...completionBinding("complete-c"), actorId: "ada", task: reviewOf("c") }, "committed");
    // The next tasks of that instance are not known before its next reading, which the list says.
    for (const page of await all()) assert.deepEqual([named(page), causes(page)], [["a/1", "b/1"], { taskCompleted: 1 }]);
    await cancel(runtime, "a");
    await p.work.recordObservation("b", "closed");
    for (const page of await all()) assert.deepEqual([named(page), causes(page), page.next], [[], { notReadYet: 1, taskCompleted: 1 }, null]);
    // The next reading of an instance knows what was done with it, also where that is newer than what the servers share.
    await p.store(await p.prepare(Buffer.from("c")));
    for (const page of await all()) assert.deepEqual([named(page), causes(page)], [["c/1"], { notReadYet: 1 }]);
    assert.deepEqual(sent.filter(({ text }) => goesThroughAllOwed(text)), [], "nobody went through all that is owed a reading for these looks");
  },

  "what was done since the readings is read for everybody at once, and a look adds what came after it: it neither misses an action nor waits while that reading fails or hangs": async (runtime) => {
    const p = openLists(runtime);
    await p.start("a", "b", "c", "d");
    await p.turn();
    const complete = async (id: string) => {
      await claim(p, "ada", id);
      await completeAs(p.work, { ...completionBinding(`complete-${id}`), actorId: "ada", task: reviewOf(id) }, "committed");
    };
    await complete("a");
    let meanwhile: (() => Promise<void>) | null = null;
    let times = 0;
    const over = {
      query: async <Row extends PostgresqlRow>(query: PostgresqlQuery) => {
        if (goesThroughAllOwed(query.text)) {
          times += 1;
          await meanwhile?.();
        }
        return await runtime.query<Row>(query);
      },
    } as unknown as PostgresqlRuntime;
    // Every look finds the shared one old and has it read anew for those after it.
    const more = { sharedForMs: 600_000, doneSharedForMs: 1, shownTasks: 10 };
    const servers = [1, 2].map(() => tasksFor(over, maxAgeMs, ada, more));
    const told = async () => await Promise.all(servers.map(async ({ list }) => {
      await pause(2);
      const page = await list.read(WorkTaskList.Inbox);
      return [named(page), causes(page)];
    }));
    const twice = <Told>(one: Told) => [one, one];
    assert.deepEqual(await told(), twice([["b/1", "c/1", "d/1"], { taskCompleted: 1 }]));

    meanwhile = async () => { throw new Error("the time of the statement is over"); };
    await complete("b");
    assert.deepEqual(await told(), twice([["c/1", "d/1"], { taskCompleted: 2 }]));
    const answer = Promise.withResolvers<void>();
    meanwhile = async () => { await answer.promise; };
    await Promise.all(servers.map(async ({ list }) => { await list.settled(); }));
    await complete("c");
    for (let looks = 0; looks < 3; looks += 1) assert.deepEqual(await told(), twice([["d/1"], { taskCompleted: 3 }]));
    await cancel(runtime, "d");
    assert.deepEqual(await told(), twice([[], { notReadYet: 1, taskCompleted: 3 }]));
    answer.resolve();
    await Promise.all(servers.map(async ({ list }) => { await list.settled(); }));

    // Who begins while that fails is told so, since without it nobody can say what is missing.
    meanwhile = async () => { throw new Error("the time of the statement is over"); };
    times = 0;
    await assert.rejects(tasksFor(over, maxAgeMs, ada, more).list.read(WorkTaskList.Inbox), WorkSnapshotUnavailableError);
    assert.equal(times, 1);
  },

  "a server reads what everybody shares before anybody looks, and waits for it only so long": async (runtime) => {
    const p = openLists(runtime);
    await p.start("a");
    // Nothing was read yet, which is no failure of a server that begins: only who looks is told.
    const early = tasksFor(runtime, maxAgeMs, ada, { sharedForMs: 600_000 });
    await early.list.prepare(60_000);
    assert.deepEqual(early.reported, []);
    for (let looks = 0; looks < 2; looks += 1) await assert.rejects(early.list.read(WorkTaskList.Inbox), WorkSnapshotUnavailableError);
    assert.deepEqual(early.reported.map((failure) => (failure as DiagnosedFailure).diagnosis), [FailureDiagnosis.NothingReadYet]);
    await p.turn();
    const { over, sent } = listened(runtime);
    const { list } = tasksFor(over, maxAgeMs, ada, { sharedForMs: 600_000 });
    await list.prepare(60_000);
    await list.settled();
    sent.length = 0;
    assert.deepEqual([named(await list.read(WorkTaskList.Inbox)), sent.length], [["a/1"], 2], "the first look reads the page and what was done since, as every other");
    const answer = Promise.withResolvers<void>();
    const slow = { query: async <Row extends PostgresqlRow>(query: PostgresqlQuery) => { await answer.promise; return await runtime.query<Row>(query); } } as unknown as PostgresqlRuntime;
    const waiting = tasksFor(slow, maxAgeMs, ada, { sharedForMs: 600_000 });
    await waiting.list.prepare(10);
    const looking = waiting.list.read(WorkTaskList.Inbox);
    answer.resolve();
    assert.deepEqual(named(await looking), ["a/1"]);
    await waiting.list.settled();
  },

  "who asks is decided for each look, also where the rest of the reading is shared: whoever left a group sees nothing of it any more": async (runtime) => {
    const p = openLists(runtime);
    await p.start("a", "b", "named");
    await p.turn();
    await claim(p, "ada", "a");
    let person: Readonly<{ id: string; groups: readonly string[] }> = { ...ada, groups: ["reviewers", "operators"] };
    const { list } = tasksFor(runtime, maxAgeMs, person, { sharedForMs: 600_000, shownTasks: 10, actors: { resolveActor: () => person } });
    assert.deepEqual(named(await list.read(WorkTaskList.Inbox)), ["a/1", "b/1"]);
    assert.equal((await list.read(WorkTaskList.Claimed)).value.tasks.length, 2);
    person = ada;
    assert.deepEqual(named(await list.read(WorkTaskList.Inbox)), ["a/1", "b/1"]);
    await assert.rejects(list.read(WorkTaskList.Claimed), ClaimsForbiddenError);
    person = { ...ada, groups: [] };
    assert.deepEqual(named(await list.read(WorkTaskList.Inbox)), []);
    person = anna;
    assert.deepEqual(named(await list.read(WorkTaskList.Inbox)), ["named/1"]);
  },

  "an instance that somebody cancelled has no task in the list, and the page reads on behind many of them": async (runtime) => {
    const p = openLists(runtime);
    const ids = Array.from({ length: 30 }, (_, index) => `i-${String(index).padStart(2, "0")}`);
    await p.start(...ids);
    await p.turn();
    const cancelled = ids.slice(1, 28);
    for (const id of cancelled) await cancel(runtime, id);
    const { over, sent } = listened(runtime);
    const { list } = tasksFor(over, maxAgeMs, ada, { shownTasks: 3, sharedForMs: 600_000 });
    const first = await list.read(WorkTaskList.Inbox);
    assert.deepEqual(named(first), ["i-00/1"]);
    assert.ok(first.next !== null);
    sent.length = 0;
    const second = await list.read(WorkTaskList.Inbox, first.next);
    // Five pages in a row without a task, and not the whole list for one look. The place says that it goes on.
    assert.deepEqual([named(second), second.next === null, sent.length], [[], false, 6]);
    assert.deepEqual((await allPages(list, WorkTaskList.Inbox)).flatMap(named), ["i-00/1", "i-28/1", "i-29/1"]);
    assert.deepEqual(causes(first), { notReadYet: cancelled.length });
    await comparePagesWithWholeList(runtime, maxAgeMs);
  },

  "of a stored task that is damaged the one that the engine told is shown, and where that is damaged too its instance alone is missing and told": async (runtime) => {
    const p = openLists(runtime);
    await p.start("a", "b", "c", "d", "e");
    await p.turn();
    const change = async (id: string, set: string) => {
      await runtime.query({ text: `UPDATE bpmn_platform.work_open_tasks SET ${set} WHERE process_instance_id = $1`, values: [Buffer.from(id)] });
    };
    await change("a", "shown_json = replace(shown_json, 'Review', 'Revise')");
    await change("b", "shown_form = 2");
    await change("c", "shown_json = '{', task_json = '{'");
    await change("d", "shown_form = 2, task_json = '{'");
    await runtime.query({ text: "UPDATE bpmn_platform.work_processes SET public_instance_json = '{' WHERE process_instance_id = $1", values: [Buffer.from("d")] });
    const { list, reported } = tasksFor(runtime, maxAgeMs, otto, { shownTasks: 10 });
    const ofAda = tasksFor(runtime, maxAgeMs, { ...ada, groups: ["reviewers", "operators"] }, { shownTasks: 10 });
    for (let looks = 0; looks < 2; looks += 1) {
      const page = await ofAda.list.read(WorkTaskList.Inbox);
      assert.deepEqual([named(page), page.value.tasks[0]!.task.name, causes(page)], [["a/1", "b/1", "e/1"], "Review", { unreadable: 2 }]);
      assert.deepEqual([page.value.unread!.instances?.map(({ hostingInstance }) => hostingInstance.processInstanceId), page.value.unread!.unnamed], [["c"], 1]);
      assert.deepEqual([causes(await list.read(WorkTaskList.Inbox)), reported], [{}, []], "nobody else's page reads it");
    }
    assert.deepEqual((ofAda.reported as DiagnosedFailure[]).map(({ diagnosis }) => diagnosis), ["a", "c", "d"].map(() => FailureDiagnosis.OpenTasksUnreadable), "each instance once");
  },

  "while the engine is silent, an instance that is recorded again after its record was lost has its task in the list with its age, as before the loss": async (runtime) => {
    const p = openLists(runtime);
    await p.start("a", "b", "c");
    await p.turn();
    await claim(p, "ada", "a");
    p.engine.isWorking = false;
    p.engine.isListed = false;
    await p.pass(maxAgeMs + 60_000);
    await p.turn();
    const seen = async () => {
      await comparePagesWithWholeList(runtime, maxAgeMs);
      const pages = await look(runtime, ada);
      return [pages.flatMap(named), causes(pages[0]), pages[0].value.aged?.processInstances, pages[0].value.lostRecords ?? 0];
    };
    assert.deepEqual(await seen(), [["a/1", "b/1", "c/1"], {}, 3, 0]);
    const publication = processPublication("a");
    /** The two ways to a new registration: from the stored start, as the guide for backups has it, and by the search for instances without a record. */
    const ways: readonly (() => Promise<unknown>)[] = [
      async () => { await runtime.transaction(async (session) => { await p.work.recordConfirmedProcessInstance(session, publication); }); },
      async () => await takingUp({
        operate: { takeUp: async () => undefined }, work: p.work, starts: { takeUp: async () => true }, locators: { canonicalLocator: () => publication.locator },
      })({ instance: publication.instance, directIntent: null, ended: false, startedByEngine: true }),
    ];
    for (const [index, recordAgain] of ways.entries()) {
      await runtime.query({ text: "DELETE FROM bpmn_platform.work_processes WHERE process_instance_id = $1", values: [Buffer.from("a")] });
      assert.deepEqual(await seen(), [["b/1", "c/1"], {}, 2, index + 1]);
      await recordAgain();
      assert.deepEqual(await seen(), [["a/1", "b/1", "c/1"], {}, 3, index + 1], `way ${String(index)}`);
      assert.ok((await p.due()).some((key) => Buffer.from(key).toString() === "a"), "it is due at once");
    }
    p.engine.isWorking = true;
    await p.pass(600_000);
    assert.ok((await p.turn()).includes("a"));
    assert.deepEqual((await look(runtime, ada)).flatMap(named), ["a/1", "b/1", "c/1"]);
    await comparePagesWithWholeList(runtime, maxAgeMs);
  },

  "tasks that were stored under another version than the one an instance is recorded again with go, and it counts as not read yet": async (runtime) => {
    const p = openLists(runtime);
    await p.start("a", "b");
    await p.turn();
    await runtime.query({ text: "DELETE FROM bpmn_platform.work_processes WHERE process_instance_id = $1", values: [Buffer.from("a")] });
    const { instance, locator } = processPublication("a");
    await p.work.recordConfirmedProcessInstance({ instance: { ...instance, definition: { ...instance.definition, version: instance.definition.version + 1 } }, locator });
    const [page] = await look(runtime, ada);
    assert.deepEqual([named(page), causes(page)], [["b/1"], { notReadYet: 1 }]);
    await comparePagesWithWholeList(runtime, maxAgeMs);
  },

  "a list is as old as the readings that it has, and not as those of instances of whose tasks nothing is stored": async (runtime) => {
    const p = openLists(runtime);
    await p.start("a");
    await p.turn();
    await p.pass(5_000);
    await p.start("b");
    await p.turn();
    // As migration 0067 leaves them.
    await runtime.query({ text: "DELETE FROM bpmn_platform.work_instance_readings" });
    await runtime.query({ text: "UPDATE bpmn_platform.work_processes SET has_part = false" });
    await comparePagesWithWholeList(runtime, maxAgeMs);
    const [page] = await look(runtime, ada);
    assert.deepEqual([named(page), causes(page)], [[], { notReadYet: 2 }]);
    assert.deepEqual(await p.turn(), ["a", "b"]);
    await comparePagesWithWholeList(runtime, maxAgeMs);
  },

  "what can be shown of no task is told to operators with its instance, until that ends": async (runtime) => {
    const p = openLists(runtime);
    await p.start("a", "b");
    await p.turn();
    await runtime.query({
      text: "UPDATE bpmn_platform.work_instance_readings SET unsupported_tasks_json = $1 WHERE process_instance_id = $2",
      values: [JSON.stringify([{ processInstanceId: "b", elementId: "Sign", reason: "formKey" }]), Buffer.from("b")],
    });
    const { list } = tasksFor(runtime, maxAgeMs, otto, { sharedForMs: 600_000 });
    const notices = async () => (await list.read(WorkTaskList.Inbox)).value.unsupportedTasks;
    assert.equal(JSON.stringify(await notices()).includes("Sign"), true);
    assert.equal((await look(runtime, ada))[0].value.unsupportedTasks, undefined);
    await cancel(runtime, "b");
    assert.equal(JSON.stringify(await notices() ?? null).includes("Sign"), false);
  },

  "a task is stored and listed by the longest names that the engine permits, and two long names that begin alike stay two": async (runtime) => {
    const p = openLists(runtime);
    // No two parts of them are alike, or the database would store them in less room.
    let seed = 20_270_102;
    const name = (start: string, bytes: number): string => start + Array.from({ length: bytes - start.length }, () => {
      seed = (seed * 48_271) % 2_147_483_647;
      return "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_"[seed % 64]!;
    }).join("");
    const [free, given] = [name("free-", 1_024), name("given-", 1_024)];
    const alike = name("", 300);
    const [group, otherGroup] = [name(alike, 1_024), name(alike, 1_024)];
    // The sign-in sets no limit for the name of a person.
    const [holder, otherHolder] = [name(alike, 1_024), name(alike, 4_000)];
    p.engine.groups.set(free, [group, otherGroup, group]);
    p.engine.groups.set(given, [group]);
    p.engine.steps.set(free, { elementId: name("", 256) });
    p.engine.steps.set(given, { elementId: name("", 256), namedPerson: holder });
    await p.start(free, given, "a");
    await p.turn();
    assert.deepEqual(p.reported, []);
    await comparePagesWithWholeList(runtime, maxAgeMs);
    // Holders whose names begin alike stand in the order of their checksums and not of their names.
    await claim(p, otherHolder, "a");
    const activations = async (person: Parameters<typeof tasksFor>[2], which?: WorkTaskList) =>
      (await look(runtime, person, which, { shownTasks: 1 })).flatMap(({ value }) => value.tasks.map(({ hostingInstance: { processInstanceId: id }, task }) => [id.slice(0, 5), task.id.activation]));
    assert.deepEqual(await activations({ id: "ada", groups: [group] }), [["free-", 1], ["free-", 3]]);
    assert.deepEqual(await activations({ id: "ada", groups: [otherGroup] }), [["free-", 2]]);
    assert.deepEqual(await activations({ id: holder, groups: [] }), [["given", 1]]);
    assert.deepEqual(await activations({ id: otherHolder, groups: ["reviewers"] }), [["a", 1]]);
    assert.deepEqual((await activations(otto, WorkTaskList.Claimed)).toSorted(), [["a", 1], ["given", 1]]);
  },

  "no look waits for what takes long to count: until it is counted the list says so of the lost records, and tells all instances as old where the looks stand still": async (runtime) => {
    const p = openLists(runtime);
    await p.start("a", "b", "c");
    await p.turn();
    await p.look();
    await p.pass(2 * maxAgeMs);
    // One is read again meanwhile, and Temporal's list stands still.
    p.engine.isListed = false;
    await p.store(await p.prepare(Buffer.from("b")));
    await runtime.query({ text: "DELETE FROM bpmn_platform.work_processes WHERE process_instance_id = $1", values: [Buffer.from("c")] });
    const { list } = tasksFor(runtime, maxAgeMs, ada);
    const first = (await list.read(WorkTaskList.Inbox)).value;
    assert.deepEqual([first.lostRecordsNotCounted, first.lostRecords, first.aged?.processInstances, first.aged?.ofProcessInstances], [true, undefined, 2, 2]);
    await list.settled();
    const second = (await list.read(WorkTaskList.Inbox)).value;
    assert.deepEqual([second.lostRecordsNotCounted, second.lostRecords, second.aged?.processInstances, second.aged?.ofProcessInstances], [undefined, 1, 1, 2]);
  },

  "however many are too old, no more than a thousand and one are counted, and the oldest is told, whether the looks go on or stand still": async (runtime) => {
    const p = openLists(runtime);
    const ids = Array.from({ length: 1_010 }, (_, index) => `i-${String(index).padStart(4, "0")}`);
    await p.start(...ids);
    await p.turn();
    await p.turn();
    await p.look();
    await p.pass(2 * maxAgeMs);
    p.engine.step(...ids);
    await p.look();
    const agedOf = async () => {
      const { list } = tasksFor(runtime, maxAgeMs, ada);
      await list.read(WorkTaskList.Inbox);
      await list.settled();
      return (await list.read(WorkTaskList.Inbox)).value.aged!;
    };
    const { rows: [behind] } = await runtime.query({ text: "SELECT min(behind_since_epoch_ms) AS oldest FROM bpmn_platform.instance_readings" });
    const going = await agedOf();
    assert.deepEqual([going.processInstances, going.ofProcessInstances, going.oldestEpochMs, going.nothingReadSinceEpochMs], [1_001, 1_010, Number(behind!.oldest), null]);
    p.engine.isListed = false;
    await p.pass(2 * maxAgeMs);
    const standing = await agedOf();
    assert.deepEqual([standing.processInstances, standing.ofProcessInstances, standing.oldestEpochMs], [1_001, 1_010, Number(behind!.oldest) - 2 * maxAgeMs]);
    assert.ok(standing.nothingReadSinceEpochMs !== null);
  },

  "while only pages of the engine's list come through, the list names the last of them as the last that was heard": async (runtime) => {
    const p = openLists(runtime);
    await p.start("a", "b");
    await p.turn();
    await p.look();
    await p.pass(2 * maxAgeMs);
    const { rows: [read] } = await runtime.query({ text: "SELECT max(read_at_epoch_ms) AS at FROM bpmn_platform.instance_readings" });
    const askedAt = Number(read!.at) + maxAgeMs / 2;
    await new PostgresqlInstanceLookRepository(runtime).writePage(null, { beganAtEpochMs: askedAt, endedAtEpochMs: askedAt + 10, listed: [{ processInstanceId: "a", mark: "run:1", listedAtEpochMs: askedAt }] });
    const { aged } = (await look(runtime, ada))[0].value;
    assert.deepEqual([aged?.processInstances, aged?.nothingReadSinceEpochMs], [2, askedAt]);
    await comparePagesWithWholeList(runtime, maxAgeMs);
  },

  "more than a thousand instances without a reading are only told to be more than that, and a hundred are named": async (runtime) => {
    const p = openLists(runtime);
    await p.start("read");
    await p.turn();
    const ids = Array.from({ length: 1_100 }, (_, index) => `silent-${String(index)}`);
    await p.start(...ids);
    const first = (await look(runtime, otto))[0];
    assert.ok(causes(first).notReadYet! > 1_000);
    // A turn takes a thousand.
    await p.turn();
    await p.turn();
    const second = (await look(runtime, otto))[0];
    assert.ok(causes(second).unanswered! > 1_000);
    assert.deepEqual([Object.keys(causes(second)), second.value.unread?.instances?.length], [["unanswered"], 100]);
  },
};
