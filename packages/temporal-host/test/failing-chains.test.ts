/**
 * What the host tells of the instances whose Workflow Task fails again and again: the server's own mark, which it sets from the
 * fifth failure in a row on and takes back with the next success, so a task that merely waits for a Worker is never told.
 */
import assert from "node:assert/strict";
import { createRequire } from "node:module";
import { test } from "node:test";

import { defaultPayloadConverter, type Client } from "@temporalio/client";

import { FailingReason, PopulationPart, failingChainsShown, sendLimitEpochMs } from "@bpmn-lean/temporal-host/host";

const { failingReason, partOf, readFailingChains } = await import(new URL("../dist/failing-chains.js", import.meta.url).href) as
  typeof import("../src/failing-chains.ts");
const { GateEvent, RebuildGate } = await import(new URL("../dist/rebuild-gate.js", import.meta.url).href) as typeof import("../src/rebuild-gate.ts");

const marked = (...problems: string[]) => ({ TemporalReportedProblems: problems });
const failed = marked("category=WorkflowTaskFailed", "cause=WorkflowTaskFailedCauseWorkflowWorkerUnhandledFailure");

const at = (seconds: number) => ({ eventTime: { seconds: { toNumber: () => seconds }, nanos: 5_000_000 } });
const scheduled = (seconds: number) => ({ ...at(seconds), workflowTaskScheduledEventAttributes: {} });
const failure = (seconds: number) => ({ ...at(seconds), workflowTaskFailedEventAttributes: {} });
const completed = (seconds: number) => ({ ...at(seconds), workflowTaskCompletedEventAttributes: {} });
const other = (seconds: number) => at(seconds);

const slow = "slow";
/** What a request does that gets no answer: gRPC ends it at the time its caller set, and past that `recordingRetries` sends none. */
const unanswered = () => new Promise<never>((_, reject) => {
  const late = () => { reject(new Error("deadline exceeded")); };
  const leftMs = sendLimitEpochMs() - Date.now();
  if (leftMs <= 0) late();
  else setTimeout(late, leftMs);
});

/** A server that lists `runs`, instances unless they name another type, and keeps `histories`, each from its last Event back; a `slow` one it does not answer for. */
function server(runs: readonly Readonly<{ workflowId: string; type?: string; taskQueue?: string; searchAttributes: Record<string, readonly string[]> }>[] | typeof slow,
  histories: Readonly<Record<string, readonly object[] | typeof slow>>) {
  const asked: { queries: string[]; pages: number; open: number; atOnce: number } = { queries: [], pages: 0, open: 0, atOnce: 0 };
  const client = {
    options: { namespace: "default" },
    workflow: {
      list: async function* ({ query }: { query: string }) {
        asked.queries.push(query);
        if (runs === slow) return await unanswered();
        yield* runs.map((run) => ({ runId: `${run.workflowId}-run`, type: "runProcess", taskQueue: "q", memo: { of: run.workflowId }, ...run }))
          .filter(({ type }) => query.includes(`"${type}"`));
      },
    },
    workflowService: {
      getWorkflowExecutionHistoryReverse: async ({ execution, maximumPageSize, nextPageToken }: { execution: { workflowId: string }; maximumPageSize: number; nextPageToken: Uint8Array | null }) => {
        asked.pages += 1;
        asked.open += 1;
        asked.atOnce = Math.max(asked.atOnce, asked.open);
        await new Promise((resolve) => { setImmediate(resolve); });
        const events = histories[execution.workflowId];
        if (events === slow) await unanswered();
        asked.open -= 1;
        if (events === undefined || events === slow) throw new Error("the history cannot be read");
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
  const taskQueue = 'queue "a"';
  const { client, asked } = server([
    { workflowId: "started", taskQueue, searchAttributes: failed }, { workflowId: "of another engine", taskQueue: 'queue "b"', searchAttributes: failed },
    { workflowId: "waited", taskQueue, searchAttributes: failed },
  ], {
    // It never completed a task: the first one the start scheduled.
    started: [failure(12), other(11), scheduled(10), other(9)],
    // Its first failure was on the Worker's own queue, so the server wrote a second task for the same step.
    waited: [failure(32), other(31), scheduled(30), failure(22), other(21), scheduled(20), other(19), completed(2), other(1), scheduled(0)],
  });
  assert.deepEqual(await readFailingChains(client, taskQueue), {
    chains: [
      { workflowId: "started", memo: { of: "started" }, reason: FailingReason.Failed, sinceMs: 10_005 },
      { workflowId: "waited", memo: { of: "waited" }, reason: FailingReason.Failed, sinceMs: 20_005 },
    ],
    more: false,
    population: { parts: [], more: false },
  });
  assert.deepEqual(asked.queries, ['"runProcess"', '"runPopulationIngress"', '"runRegistryShard","runKeyShard","runDeployment","runTimerStartFiring","runTimerDriver"'].map((types) =>
    `TaskQueue STARTS_WITH "queue " AND WorkflowType IN (${types}) AND ExecutionStatus = "Running" AND ` +
    'TemporalReportedProblems IN ("category=WorkflowTaskFailed", "category=WorkflowTaskTimedOut")'));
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
  const { client, asked } = server(runs, histories);
  const over = await readFailingChains(client, "q");
  assert.deepEqual([over.chains.length, over.more], [failingChainsShown, true]);
  assert.deepEqual([asked.pages, asked.atOnce], [failingChainsShown, 5], "a few histories at a time");
  const within = await readFailingChains(server(runs.slice(1), histories).client, "q");
  assert.deepEqual([within.chains.length, within.more], [failingChainsShown, false]);
});

test("an instance that completed its last step went on since it was listed, and is not told", async () => {
  const { client } = server([{ workflowId: "went on", searchAttributes: failed }, { workflowId: "stands", searchAttributes: failed }],
    { "went on": [other(41), completed(40), other(39), scheduled(30)], stands: [failure(12), scheduled(10)] });
  assert.deepEqual((await readFailingChains(client, "q")).chains.map(({ workflowId }) => workflowId), ["stands"]);
});

/** The SDK's own, which this package reaches only through a package that it names. */
const { DefaultFailureConverter } = createRequire(createRequire(import.meta.url).resolve("@temporalio/worker"))("@temporalio/common") as {
  readonly DefaultFailureConverter: new () => { errorToFailure(error: unknown, payloads: typeof defaultPayloadConverter): object };
};
/** The Event of a Task that a Worker reports as failed by `error`, as the SDK writes it. */
const reported = (seconds: number, error: unknown) => ({ ...at(seconds),
  workflowTaskFailedEventAttributes: { failure: new DefaultFailureConverter().errorToFailure(error, defaultPayloadConverter) } });

/** What the gate of a Worker that stops fails the Task of an instance in its line with. */
async function turnedAway(): Promise<unknown> {
  const stopping = new AbortController();
  const heard: string[] = [];
  const gate = new RebuildGate(stopping.signal, (event) => { heard.push(event); });
  const asks = (runId: string) => gate.enter({ workflowId: runId, runId, taskMs: 30_000, attempt: async () => ({ number: 1, startedMs: 0 }) });
  const leave = await asks("ahead");
  const behind = asks("behind").then(() => assert.fail("it had its turn"), (error: unknown) => error);
  stopping.abort();
  const error = await behind;
  leave(false);
  assert.ok(heard.includes(GateEvent.TurnedAway));
  return error;
}

test("an instance that a Worker gave back before its turn is told as not finished in time, as those whose time ran out in the line, unless something else failed too", async () => {
  const own = await turnedAway();
  const broken = new Error("it is broken");
  const stories: Readonly<Record<string, readonly object[]>> = {
    waits: [reported(12, own), other(11), scheduled(10), completed(2)],
    "waits again": [reported(32, own), scheduled(30), other(20), reported(12, own), scheduled(10)],
    broken: [reported(12, broken), scheduled(10)],
    "waited, and is broken": [reported(32, broken), scheduled(30), reported(12, own), scheduled(10)],
    "waited before": [reported(12, broken), scheduled(10), completed(9), reported(5, own), scheduled(4)],
    "went on": [completed(13), reported(12, own), scheduled(10)],
  };
  const { client } = server(Object.keys(stories).map((workflowId) => ({ workflowId, searchAttributes: failed })), stories);
  assert.deepEqual((await readFailingChains(client, "q")).chains.map(({ workflowId, reason }) => [workflowId, reason]), [
    ["waits", FailingReason.NotFinished], ["waits again", FailingReason.NotFinished], ["broken", FailingReason.Failed],
    ["waited, and is broken", FailingReason.Failed], ["waited before", FailingReason.Failed],
  ]);
  // The mark names what this release cannot replay, whatever stands before it.
  const replayed = marked("category=WorkflowTaskFailed", "cause=WorkflowTaskFailedCauseNonDeterministicError");
  assert.deepEqual((await readFailingChains(server([{ workflowId: "waits", searchAttributes: replayed }], stories).client, "q")).chains.map(({ reason }) => reason), [FailingReason.OtherRelease]);
});

test("the population's own Workflows are told apart from the instances, the ingress before all others", async () => {
  const { client } = server([
    { workflowId: "keys", type: "runKeyShard", searchAttributes: failed }, { workflowId: "instance", searchAttributes: failed },
    { workflowId: "registry", type: "runRegistryShard", searchAttributes: marked("category=WorkflowTaskTimedOut") },
    { workflowId: "went on", type: "runDeployment", searchAttributes: failed }, { workflowId: "deployment", type: "runDeployment", searchAttributes: failed },
    { workflowId: "ingress", type: "runPopulationIngress", searchAttributes: marked("cause=WorkflowTaskFailedCauseNonDeterministicError") },
  ], { instance: [scheduled(1)], keys: [scheduled(2)], registry: [scheduled(3)], deployment: [scheduled(4)], "went on": [completed(5)], ingress: [failure(7), scheduled(6)] });
  const { chains, population } = await readFailingChains(client, "q");
  assert.deepEqual(chains.map(({ workflowId }) => workflowId), ["instance"]);
  assert.deepEqual(population, { more: false, parts: [
    { part: PopulationPart.Ingress, reason: FailingReason.OtherRelease, sinceMs: 6_005 },
    { part: PopulationPart.KeyShard, reason: FailingReason.Failed, sinceMs: 2_005 },
    { part: PopulationPart.RegistryShard, reason: FailingReason.NotFinished, sinceMs: 3_005 },
    { part: PopulationPart.Deployment, reason: FailingReason.Failed, sinceMs: 4_005 },
  ] });
});

test("every Workflow type of the bundle is told, or left out for a reason", async () => {
  const leftOut = {
    runProcess: "an instance, told by itself",
    runCommandRecord: "a reader takes it from its first Event",
    runSettledRecord: "that it exists is all a reader asks",
    ...Object.fromEntries(["runIntakePart", "runIntakeKey", "runIntakeCommand", "runIntakeRoom"].map((type) => [type, "PROBE: no page knows it yet"])),
  };
  const types = Object.keys(await import(new URL("../dist/workflows.js", import.meta.url).href) as object);
  assert.deepEqual(types.filter((type) => !type.startsWith("runTrial")).sort(), [...Object.keys(partOf), ...Object.keys(leftOut)].sort());
});

test("neither many instances nor many shards hide the ingress", async () => {
  const many = (type: string) => Array.from({ length: failingChainsShown + 1 }, (_, index) => ({ workflowId: `${type}${String(index)}`, type, searchAttributes: failed }));
  const { client, asked } = server([...many("runProcess"), ...many("runKeyShard"), { workflowId: "ingress", type: "runPopulationIngress", searchAttributes: failed }], {});
  const { chains, more, population } = await readFailingChains(client, "q");
  assert.deepEqual([chains.length, more, population.parts.length, population.more], [failingChainsShown, true, failingChainsShown, true]);
  assert.equal(population.parts[0]?.part, PopulationPart.Ingress);
  assert.equal(asked.pages, 2 * failingChainsShown);
});

/** Lets `answer` come while the clock runs `seconds`, and says after how many it came. */
async function within<T>(clock: { tick(ms: number): void }, seconds: number, answer: Promise<T>): Promise<readonly [T | string, number]> {
  let came: T | string | undefined;
  void answer.then((value) => { came = value; }, (error: unknown) => { came = String(error); });
  for (let second = 0; second <= seconds; second += 1) {
    for (let turn = 0; turn < 400 && came === undefined; turn += 1) await new Promise((resolve) => { setImmediate(resolve); });
    if (came !== undefined) return [came, second];
    clock.tick(1_000);
  }
  throw new Error(`no answer within ${String(seconds)} seconds`);
}

test("histories that do not come cost their times and five seconds, however many they are", async (t) => {
  t.mock.timers.enable({ apis: ["setTimeout", "Date"], now: 0 });
  const names = ["read", ...Array.from({ length: 20 }, (_, index) => `W${String(index)}`)];
  const { client } = server(names.map((workflowId) => ({ workflowId, searchAttributes: failed })),
    { read: [scheduled(1)], ...Object.fromEntries(names.slice(1).map((name) => [name, slow])) });
  const [answer, seconds] = await within(t.mock.timers, 20, readFailingChains(client, "q"));
  assert.equal(seconds, 5);
  assert.ok(typeof answer !== "string");
  assert.deepEqual(answer.chains.map(({ workflowId, sinceMs }) => [workflowId, sinceMs]), names.map((name) => [name, name === "read" ? 1_005 : null]));
});

test("a list that does not come fails after ten seconds and passes for no empty one", async (t) => {
  t.mock.timers.enable({ apis: ["setTimeout", "Date"], now: 0 });
  assert.deepEqual(await within(t.mock.timers, 20, readFailingChains(server(slow, {}).client, "q")), ["Error: deadline exceeded", 10]);
});
