import assert from "node:assert/strict";
import { test } from "node:test";
import type { TestContext } from "node:test";

import type { PublicTaskDetail, PublicWorkTask } from "@bpmn-lean/platform-contracts";
import { environmentManager, QueryObserver } from "@tanstack/react-query";

import { createQueryClient } from "../src/query-client.ts";
import { outdateTaskDetail, taskDetailCurrentness, taskDetailQuery } from "../src/task-detail-reading.ts";
import type { TaskDetailReading } from "../src/task-detail-reading.ts";

test("a task that misses an entry is read again soon, and later and not at the same moment as on other pages where it could not be read", () => {
  const { refetchInterval } = taskDetailQuery({ getTask: () => Promise.reject(new Error("Unexpected reading")) }, null);
  const after = (kind: "missing" | "ready", status: "success" | "error", errorUpdatedAt: number): number | false =>
    refetchInterval({ state: { data: { detail: { emptyCompletion: { kind } }, refusalsBefore: 0 } as unknown as TaskDetailReading, status, errorUpdatedAt } });
  assert.deepEqual([after("missing", "success", 0), after("missing", "error", 1_200), after("missing", "error", 8_388_001), after("ready", "error", 1_200)], [5_000, 11_200, 13_001, false]);
});

test("each task keeps its own outdated details until it is read again, while others are refused and left", async (context) => {
  const inbox = openInbox(context);
  const [a, b] = [inbox.task("A", 1), inbox.task("B", 1)];
  for (const each of [a, b]) {
    each.answerWith("read before the refusal");
    const leave = each.open();
    await each.settled();
    assert.equal(each.currentness(), "current");
    each.failNext();
    each.refuse();
    assert.equal(each.currentness(), "checking");
    await each.settled();
    assert.equal(each.currentness(), "unconfirmed");
    leave();
  }

  a.failNext();
  const leave = a.open();
  assert.equal(a.currentness(), "checking");
  await a.settled();
  assert.equal(a.currentness(), "unconfirmed");

  // The clock stands still, so the answer that ends it carries the same time as the outdated one.
  a.answerWith("read before the refusal");
  a.readAgain();
  assert.equal(a.currentness(), "checking");
  await a.settled();
  assert.equal(a.currentness(), "current");
  assert.equal(b.currentness(), "unconfirmed");
  leave();
});

for (const page of ["shown", "hidden"] as const) {
  test(`a reading started before the refusal never makes the details current, with the page ${page}`, async (context) => {
    const task = openInbox(context).task("A", 1);
    task.answerWith("first");
    const leave = task.open();
    await task.settled();

    const early = task.answerLater();
    task.readAgain();
    if (page === "hidden") leave();
    task.failNext();
    task.refuse();
    early.resolve(detail("answered after the refusal"));
    await task.settled();
    assert.equal(task.currentness(), "unconfirmed");

    if (page === "hidden") task.open();
    await task.settled();
    assert.equal(task.currentness(), "unconfirmed");

    task.answerWith("read after the refusal");
    task.readAgain();
    await task.settled();
    assert.equal(task.currentness(), "current");
    assert.equal(task.shown(), "read after the refusal");
  });
}

// The library cannot drop an answer that has settled its request and is not in the cache yet.
test("a reading answered just before the refusal never makes the details current, however far the library has taken it", async (context) => {
  const inbox = openInbox(context);
  for (let turns = 0; turns <= 8; turns += 1) {
    const task = inbox.task(`A${String(turns)}`, 1);
    task.answerWith("first");
    task.open();
    await task.settled();
    const early = task.answerLater();
    task.readAgain();
    task.failNext();
    early.resolve(detail("answered before the refusal"));
    for (let turn = 0; turn < turns; turn += 1) await Promise.resolve();
    task.refuse();
    await task.settled();
    assert.equal(task.currentness(), "unconfirmed", `${String(turns)} turns`);
  }
});

// The library asks up to four times in a browser and once elsewhere, and each question may take the server 24 seconds to answer.
test("whoever opens a task that cannot be read is told so after one question, in a browser too", async (context) => {
  environmentManager.setIsServer(() => false);
  context.after(() => { environmentManager.setIsServer(() => true); });
  const client = createQueryClient();
  let questions = 0;
  const getTask = () => { questions += 1; return Promise.reject<PublicTaskDetail>(new Error("This task cannot be read at the moment.")); };
  const observer = new QueryObserver(client, taskDetailQuery({ getTask }, workTask("A", 1)));
  const leave = observer.subscribe(() => undefined);
  context.after(() => { leave(); client.clear(); });
  for (let turn = 0; turn < 5; turn += 1) await new Promise((resolve) => { setImmediate(resolve); });
  const { status, fetchStatus, error } = observer.getCurrentResult();
  assert.deepEqual([questions, status, fetchStatus, error?.message], [1, "error", "idle", "This task cannot be read at the moment."]);
});

test("a failed reading without a refusal leaves the details current", async (context) => {
  const task = openInbox(context).task("A", 1);
  task.answerWith("first");
  task.open();
  await task.settled();
  task.failNext();
  task.readAgain();
  await task.settled();
  assert.equal(task.currentness(), "current");
});

test("a refusal outdates every kept reading of the task, whichever claim it was asked under, until each is read again", async (context) => {
  const inbox = openInbox(context);
  const [first, second] = [inbox.task("A", 1), inbox.task("A", 3)];
  for (const each of [first, second]) {
    each.answerWith("read");
    each.open();
    await each.settled();
  }
  first.failNext();
  first.refuse();
  await first.settled();
  assert.deepEqual([first.currentness(), second.currentness()], ["unconfirmed", "unconfirmed"]);
  second.answerWith("read after the refusal");
  second.readAgain();
  await second.settled();
  assert.deepEqual([first.currentness(), second.currentness()], ["unconfirmed", "current"]);
});

/** The inbox's queries under their real library, with the server's answers in hand and the clock standing still. */
function openInbox(context: TestContext) {
  context.mock.timers.enable({ apis: ["Date"], now: 8_388_001 });
  const client = createQueryClient();
  const leaving: (() => void)[] = [];
  context.after(() => { leaving.forEach((leave) => { leave(); }); client.clear(); });
  const task = (elementId: string, claimGeneration: number) => {
    const answers: Promise<PublicTaskDetail>[] = [];
    const chosen = workTask(elementId, claimGeneration);
    const query = taskDetailQuery({ getTask: () => answers.shift() ?? Promise.reject(new Error("Unexpected reading")) }, chosen);
    const state = () => client.getQueryState<TaskDetailReading>(query.queryKey)!;
    let observer: QueryObserver | null = null;
    return {
      answerWith: (value: string) => { answers.push(Promise.resolve(detail(value))); },
      answerLater: () => {
        const answer = Promise.withResolvers<PublicTaskDetail>();
        answers.push(answer.promise);
        return answer;
      },
      failNext: () => {
        const failure = Promise.reject<PublicTaskDetail>(new Error("503"));
        failure.catch(() => undefined);
        answers.push(failure);
      },
      /** Shows the task as its page does; the result leaves it again. */
      open: () => {
        observer = new QueryObserver(client, query) as unknown as QueryObserver;
        const leave = observer.subscribe(() => undefined);
        leaving.push(leave);
        return leave;
      },
      readAgain: () => { void observer!.refetch(); },
      refuse: () => {
        outdateTaskDetail(client, chosen);
        void client.invalidateQueries({ queryKey: query.queryKey });
      },
      settled: async () => {
        do await new Promise((resolve) => { setImmediate(resolve); });
        while (state().fetchStatus === "fetching");
      },
      currentness: () => taskDetailCurrentness(client, chosen, state().data!, state().fetchStatus === "fetching"),
      shown: () => (state().data!.detail as unknown as { value: string }).value,
    };
  };
  return { task };
}

function workTask(elementId: string, claimGeneration: number): PublicWorkTask {
  return {
    task: { id: { processInstanceId: "process-1", elementId, activation: 1 } },
    hostingInstance: { processInstanceId: "process-1" },
    claimGeneration,
  } as unknown as PublicWorkTask;
}

function detail(value: string): PublicTaskDetail {
  return { value } as unknown as PublicTaskDetail;
}
