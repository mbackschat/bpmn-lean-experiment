/** The open tasks read page by page beside the same list read as a whole, over whatever a test has made of the database. */
import assert from "node:assert/strict";

import { decodeWorkTaskSnapshot } from "@bpmn-lean/platform-contracts";
import type { WorkTaskSnapshot } from "@bpmn-lean/platform-contracts";
import { instanceCallersWithin } from "@bpmn-lean/platform-engine-gateway";
import { FakeActorResolver, OperationsAuthorizationPolicy, TaskAuthorizationPolicy } from "@bpmn-lean/platform-identity-policy";
import { readPostgresqlBusinessKeys } from "@bpmn-lean/platform-operate";
import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import {
  decodeTaskPlace, encodeTaskPlace, InstanceBusinessKeys, PostgresqlWorkSnapshotReader, PostgresqlWorkSnapshotService, PostgresqlWorkTaskList, TaskBusinessKeys, WorkSnapshotUnavailableError, WorkTaskList,
} from "@bpmn-lean/platform-work";
import type { PostgresqlWorkTaskListOptions, TaskPlace, WorkTaskPage } from "@bpmn-lean/platform-work";

const operators = "operators";
const persons = [
  { id: "ada", groups: ["reviewers"] }, { id: "ben", groups: ["reviewers", operators] }, { id: "anna", groups: [] }, { id: "otto", groups: [operators] }, { id: "ada", groups: ["clerks", "nobodies"] },
] as const;

const answerOf = async <Answer>(ask: () => Promise<Answer>): Promise<Answer | null> => {
  try {
    return await ask();
  } catch (error: unknown) {
    assert.ok(error instanceof WorkSnapshotUnavailableError, error instanceof Error ? error.stack : String(error));
    return null;
  }
};

/** Every page of a list, the first one first, as it is once everything is counted that no look waits for. */
export async function allPages(list: PostgresqlWorkTaskList, which: WorkTaskList, find?: string): Promise<readonly [WorkTaskPage, ...WorkTaskPage[]]> {
  const search = find === undefined ? undefined : { find };
  await list.read(which, null, search);
  await list.settled();
  const first = await list.read(which, null, search);
  assert.deepEqual(decodeWorkTaskSnapshot(JSON.parse(JSON.stringify(first.value))), JSON.parse(JSON.stringify(first.value)), "what the web page reads");
  const pages: [WorkTaskPage, ...WorkTaskPage[]] = [first];
  for (let next: TaskPlace | null = first.next; next !== null;) {
    const page = await list.read(which, next, search);
    pages.push(page);
    next = page.next;
    assert.ok(pages.length < 1_000, "the pages come to an end");
  }
  return pages;
}

/** The list as one person gets it from a server of its own, with everything that the server reported. */
export function tasksFor(runtime: PostgresqlRuntime, maxAgeMs: number, person: Readonly<{ id: string; groups: readonly string[] }>, more: Partial<PostgresqlWorkTaskListOptions> = {}) {
  const reported: unknown[] = [];
  const list = new PostgresqlWorkTaskList({
    actors: new FakeActorResolver({ id: person.id, groups: [...person.groups] }), authorization: new TaskAuthorizationPolicy(operators), operationsAuthorization: new OperationsAuthorizationPolicy(operators),
    runtime, maxAgeMs, shownTasks: 2, countedTasks: 1_000, businessKeys: new InstanceBusinessKeys(keysOf(runtime)), reportUnread: (failure) => { reported.push(failure); }, ...more,
  });
  return { list, reported };
}

const keysOf = (runtime: PostgresqlRuntime) => ({
  reader: { readBusinessKeys: async (instances: Parameters<typeof readPostgresqlBusinessKeys>[1]) => await readPostgresqlBusinessKeys(runtime, instances) },
  callersWithin: instanceCallersWithin, reportFailure: assert.ifError,
});

/** Holds what a page tells against the whole list, field by field, for people who may see all, some and none of the tasks, and with `find` what a search among them finds. */
export async function comparePagesWithWholeList(runtime: PostgresqlRuntime, maxAgeMs: number, find?: string): Promise<void> {
  for (const person of persons) {
    const policies = {
      actors: new FakeActorResolver({ id: person.id, groups: [...person.groups] }), authorization: new TaskAuthorizationPolicy(operators), operationsAuthorization: new OperationsAuthorizationPolicy(operators),
    };
    for (const which of [WorkTaskList.Inbox, WorkTaskList.Claimed]) {
      if (which === WorkTaskList.Claimed && !(person.groups as readonly string[]).includes(operators)) continue;
      const damaged: unknown[] = [];
      // The pages come first. Where nothing was read, the time that a list is from is the moment of the look, and theirs is then no later.
      const { list } = tasksFor(runtime, maxAgeMs, person);
      const pages = await answerOf(async () => await allPages(list, which, find));
      const whole = await answerOf(async () => {
        const reader = new PostgresqlWorkSnapshotReader({ runtime, maxAgeMs, reportUnread: (failure) => { damaged.push(failure); } });
        const service = new PostgresqlWorkSnapshotService({
          ...policies, reader, shownTasks: 10_000, countedTasks: 10_000,
        });
        const keys = new TaskBusinessKeys(keysOf(runtime));
        const read = await service.listTasks(keys.questionOf(find === undefined ? {} : { find }, which));
        return { ...read, value: await keys.addTo(read.value, find, which === WorkTaskList.Claimed) };
      });
      assert.equal(pages === null, whole === null, "both are there or neither is");
      if (pages === null || whole === null) continue;
      const label = `${which} of ${person.id} in ${person.groups.toString()}${find === undefined ? "" : ` with ${find}`}`;
      const shown = pages.flatMap(({ value }) => value.tasks);
      if (damaged.length > 0) {
        // Of a damaged instance the pages may show what is sound. Nothing that the whole list has is missing in them.
        const ids = shown.map(({ task }) => JSON.stringify(task.id));
        for (const { task } of whole.value.tasks) assert.ok(ids.includes(JSON.stringify(task.id)), label);
        continue;
      }
      assert.deepEqual(shown, whole.value.tasks, label);
      const { tasks: _whole, unread: wholeUnread, ...wanted } = whole.value;
      for (const [index, { value, freshness, next, tasksOfList }] of pages.entries()) {
        const { tasks: _tasks, unread, allTasks, nextPage, ...told } = value;
        assert.deepEqual(allTasks, pages.length === 1 ? undefined : { counted: Math.min(tasksOfList, 1_000) }, "a page says how many tasks there are where it is not the whole list");
        assert.deepEqual([nextPage ?? null, next === null], [next === null ? null : encodeTaskPlace(next), index === pages.length - 1], label);
        if (nextPage !== undefined) decodeTaskPlace(nextPage, which);
        assert.deepEqual(told, wanted, label);
        // For an instance that was never read this is the time that the list is from, which a page knows only as no later than it was.
        const since = (of: typeof unread) => of?.causes.find(({ cause }) => cause === "notReadYet")?.sinceEpochMs ?? 0;
        assert.ok(since(unread) <= since(wholeUnread), label);
        const withoutTime = (of: typeof unread) => of === undefined ? of : { ...of, causes: of.causes.map((cause) => cause.cause === "notReadYet" ? { ...cause, sinceEpochMs: 0 } : cause) };
        assert.deepEqual(withoutTime(unread), withoutTime(wholeUnread), label);
        assert.ok(freshness!.observedAfterEpochMs <= whole.freshness!.observedAfterEpochMs, label);
        assert.ok(tasksOfList >= whole.value.tasks.length, label);
      }
    }
  }
}
