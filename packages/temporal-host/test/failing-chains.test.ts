/**
 * What the host tells of the instances whose Workflow Task fails again and again: the server's own mark, which it sets from the
 * fifth failure in a row on and takes back with the next success, so a task that merely waits for a Worker is never told.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { Client } from "@temporalio/client";

const { FailingReason, failingChainsShown, failingReason, readFailingChains } = await import(new URL("../dist/failing-chains.js", import.meta.url).href) as
  typeof import("../src/failing-chains.ts");

const marked = (...problems: string[]) => ({ TemporalReportedProblems: problems });
const failed = marked("category=WorkflowTaskFailed", "cause=WorkflowTaskFailedCauseWorkflowWorkerUnhandledFailure");

const at = (seconds: number) => ({ eventTime: { seconds: { toNumber: () => seconds }, nanos: 5_000_000 } });
const scheduled = (seconds: number) => ({ ...at(seconds), workflowTaskScheduledEventAttributes: {} });
const failure = (seconds: number) => ({ ...at(seconds), workflowTaskFailedEventAttributes: {} });
const completed = (seconds: number) => ({ ...at(seconds), workflowTaskCompletedEventAttributes: {} });
const other = (seconds: number) => at(seconds);

/** A server that lists `runs` and keeps `histories`, each from its last Event back. */
function server(runs: readonly Readonly<{ workflowId: string; searchAttributes: Record<string, readonly string[]> }>[], histories: Readonly<Record<string, readonly object[]>>) {
  const asked: { query: string | undefined; pages: number } = { query: undefined, pages: 0 };
  const client = {
    options: { namespace: "default" },
    workflow: {
      list: async function* ({ query }: { query: string }) {
        asked.query = query;
        yield* runs.map((run) => ({ runId: `${run.workflowId}-run`, memo: { of: run.workflowId }, ...run }));
      },
    },
    workflowService: {
      getWorkflowExecutionHistoryReverse: async ({ execution, maximumPageSize, nextPageToken }: { execution: { workflowId: string }; maximumPageSize: number; nextPageToken: Uint8Array | null }) => {
        asked.pages += 1;
        const events = histories[execution.workflowId];
        if (events === undefined) throw new Error("the history cannot be read");
        const from = nextPageToken?.[0] ?? 0;
        const next = from + maximumPageSize;
        return { history: { events: events.slice(from, next) }, nextPageToken: next < events.length ? Uint8Array.of(next) : null };
      },
    },
  };
  return { client: client as unknown as Client, asked };
}

test("the server's mark tells how the attempts ended, and no mark tells nothing", () => {
  assert.equal(failingReason({}), null);
  assert.equal(failingReason(marked()), null);
  assert.equal(failingReason(failed), FailingReason.Failed);
  assert.equal(failingReason(marked("category=WorkflowTaskTimedOut", "cause=WorkflowTaskTimedOutCauseStartToClose")), FailingReason.NotFinished);
  assert.equal(failingReason(marked("category=WorkflowTaskFailed", "cause=WorkflowTaskFailedCauseNonDeterministicError")), FailingReason.OtherRelease);
  assert.equal(failingReason(marked("category=NewInALaterServer")), FailingReason.Failed, "a kind this release does not know is a failure all the same");
});

test("one question finds the running instances of this engine alone, and each tells since when its step waits", async () => {
  const { client, asked } = server([{ workflowId: "started", searchAttributes: failed }, { workflowId: "waited", searchAttributes: failed }], {
    // It never completed a task: the first one the start scheduled.
    started: [failure(12), other(11), scheduled(10), other(9)],
    // Its first failure was on the Worker's own queue, so the server wrote a second task for the same step.
    waited: [failure(32), other(31), scheduled(30), failure(22), other(21), scheduled(20), other(19), completed(2), other(1), scheduled(0)],
  });
  assert.deepEqual(await readFailingChains(client, 'queue "a"'), {
    chains: [
      { workflowId: "started", memo: { of: "started" }, reason: FailingReason.Failed, sinceMs: 10_005 },
      { workflowId: "waited", memo: { of: "waited" }, reason: FailingReason.Failed, sinceMs: 20_005 },
    ],
    more: false,
  });
  assert.equal(asked.query, 'TaskQueue = "queue \\"a\\"" AND WorkflowType = "runProcess" AND ExecutionStatus = "Running" AND ' +
    'TemporalReportedProblems IN ("category=WorkflowTaskFailed", "category=WorkflowTaskTimedOut")');
});

test("an instance is told without a time where its history is long or cannot be read", async () => {
  const { client, asked } = server([{ workflowId: "busy", searchAttributes: failed }, { workflowId: "unread", searchAttributes: failed }],
    { busy: Array.from({ length: 200 }, (_, index) => scheduled(1_000 - index)) });
  assert.deepEqual((await readFailingChains(client, "q")).chains.map(({ workflowId, sinceMs }) => [workflowId, sinceMs]), [["busy", null], ["unread", null]]);
  assert.equal(asked.pages, 11, "ten pages of the long one and one try of the other");
});

test("the instances told are bounded, and the bound is told", async () => {
  const runs = Array.from({ length: failingChainsShown + 1 }, (_, index) => ({ workflowId: `W${String(index)}`, searchAttributes: failed }));
  const histories = Object.fromEntries(runs.map(({ workflowId }) => [workflowId, [scheduled(1)]]));
  const over = await readFailingChains(server(runs, histories).client, "q");
  assert.deepEqual([over.chains.length, over.more], [failingChainsShown, true]);
  const within = await readFailingChains(server(runs.slice(1), histories).client, "q");
  assert.deepEqual([within.chains.length, within.more], [failingChainsShown, false]);
});
