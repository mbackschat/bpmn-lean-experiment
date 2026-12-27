import assert from "node:assert/strict";
import { test } from "node:test";
import type { TestContext } from "node:test";

import type { PublicTaskDetail, PublicWorkTask } from "@bpmn-lean/platform-contracts";
import { QueryClient, QueryObserver } from "@tanstack/react-query";

import { outdateTaskDetail, taskDetailCurrentness, taskDetailQuery } from "../src/task-detail-reading.ts";
import type { TaskDetailReading } from "../src/task-detail-reading.ts";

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
    assert.equal(task.shown(), "first");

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

test("another claim of the same task is judged by its own reading", async (context) => {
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
  assert.deepEqual([first.currentness(), second.currentness()], ["unconfirmed", "current"]);
});

/** The inbox's queries under their real library, with the server's answers in hand and the clock standing still. */
function openInbox(context: TestContext) {
  context.mock.timers.enable({ apis: ["Date"], now: 8_388_001 });
  const client = new QueryClient();
  const leaving: (() => void)[] = [];
  context.after(() => { leaving.forEach((leave) => { leave(); }); client.clear(); });
  const task = (elementId: string, claimGeneration: number) => {
    const answers: Promise<PublicTaskDetail>[] = [];
    const query = taskDetailQuery({ getTask: () => answers.shift() ?? Promise.reject(new Error("Unexpected reading")) }, workTask(elementId, claimGeneration));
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
        observer = new QueryObserver(client, { ...query, retry: false }) as unknown as QueryObserver;
        const leave = observer.subscribe(() => undefined);
        leaving.push(leave);
        return leave;
      },
      readAgain: () => { void observer!.refetch(); },
      refuse: () => {
        outdateTaskDetail(client, query.queryKey);
        void client.invalidateQueries({ queryKey: query.queryKey });
      },
      settled: async () => {
        do await new Promise((resolve) => { setImmediate(resolve); });
        while (state().fetchStatus === "fetching");
      },
      currentness: () => taskDetailCurrentness(state().data!, state().fetchStatus === "fetching"),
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
