/**
 * What this host's protocols take the Temporal server to do, shown on the pinned server with small Workflows of the
 * test's own, so that a server or SDK upgrade which changes one of these answers is seen here and not in a protocol.
 *
 * The server's limit of Updates in one Run is lowered by its dynamic configuration, so that no test has to send the
 * default of 2,000; the limit of Updates in flight keeps its default of 10. Both are namespace settings of the server
 * (`history.maxTotalUpdates` and `history.maxInFlightUpdates`, `common/dynamicconfig/constants.go` of Temporal 1.31.2).
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { setTimeout as delay } from "node:timers/promises";
import { after, before, test, type TestContext } from "node:test";
import { fileURLToPath } from "node:url";

import { Context } from "@temporalio/activity";
import { Client, Connection, WithStartWorkflowOperation, WorkflowUpdateFailedError, WorkflowUpdateStage, isGrpcServiceError } from "@temporalio/client";
import type { TestWorkflowEnvironment } from "@temporalio/testing";
import { DefaultLogger, Worker, bundleWorkflowCode, type WorkflowBundle } from "@temporalio/worker";

import { ProcessClient } from "@bpmn-lean/temporal-host/client";
import { createCachedLocalEnvironment } from "@bpmn-lean/temporal-host/testing";
import { runIsClosing, updatesSpent } from "@bpmn-lean/temporal-host/transmissions";

import {
  add, addAndRoll, command, commanded, held, ledger, lender, note, release, releaseAndRoll, roll, sender, state, type LedgerInput, type Lending,
  type LentActivities, type LentEnd, type Offer, type PremiseActivities,
} from "./fixtures/premise-workflows.ts";

const { updateSkipped } = await import(new URL("../dist/skipped-update.js", import.meta.url).href) as typeof import("../src/skipped-update.ts");
const { saysNotFound } = await import(new URL("../dist/status-detail.js", import.meta.url).href) as typeof import("../src/status-detail.ts");

const projectRoot = new URL("../../../", import.meta.url);
const taskQueue = "temporal-premises";
const deadlineMs = 20_000;
/** Each test's own bound, which ends a wait the server never answers. */
const bounded = { timeout: 40_000 };
const totalLimit = 20;
const inFlightLimit = 10;

/** `temporal.api.enums.v1.UpdateWorkflowExecutionLifecycleStage`, an Update whose outcome is known. */
const updateCompleted = 3;
/** gRPC statuses the server refuses with. */
const Refusal = { NotFound: 5, ResourceExhausted: 8, FailedPrecondition: 9 } as const;

type Status = Readonly<{ code: number; details: string }>;
/** One attempt of a sender's Activity and, once it sent, what came of it. */
type Attempt = { readonly runId: string; readonly attempt: number; answer?: string; refusal?: Status };

let environment: TestWorkflowEnvironment;
/** A client whose calls are not repeated, so a refusal is the server's own; the SDK's default repeats some itself. */
let direct: Client;
let worker: Worker;
let workflowBundle: WorkflowBundle;
let polling: Promise<void>;
const attempts = new Map<string, Attempt[]>();
/** What an attempt of a sender, by Workflow ID, does before it sends. */
const beforeSending = new Map<string, (attempt: Attempt) => Promise<void>>();
const lingering = Promise.withResolvers<void>();

const attemptsOf = (workflowId: string): Attempt[] => attempts.get(workflowId) ?? [];

function statusOf(error: unknown): Status {
  const cause = error instanceof Error && !isGrpcServiceError(error) ? error.cause : error;
  if (!isGrpcServiceError(cause)) throw error;
  return { code: cause.code, details: cause.details };
}

const activities: PremiseActivities = {
  async offer({ target, update, name }) {
    const { attempt, workflowExecution } = Context.current().info;
    assert(workflowExecution !== undefined, "a Workflow schedules every offer");
    const { runId, workflowId } = workflowExecution;
    const made: Attempt = { runId, attempt };
    attempts.set(workflowId, [...attemptsOf(workflowId), made]);
    await beforeSending.get(workflowId)?.(made);
    try {
      return made.answer = await direct.workflow.getHandle(target).executeUpdate(update === "add" ? add : held, { args: [name], updateId: name });
    } catch (error) {
      made.refusal = statusOf(error);
      throw error;
    }
  },
  linger: () => lingering.promise,
};

before(async () => {
  environment = await createCachedLocalEnvironment({
    identity: taskQueue,
    downloadDirectory: fileURLToPath(new URL(".cache/temporal-cli/", projectRoot)),
    serverArguments: ["--dynamic-config-value", `history.maxTotalUpdates=${String(totalLimit)}`],
  });
  direct = new Client({ connection: await Connection.connect({ address: environment.address, interceptors: [] }) });
  workflowBundle = await bundleWorkflowCode({
    workflowsPath: fileURLToPath(new URL("fixtures/premise-workflows.ts", import.meta.url)), logger: new DefaultLogger("ERROR"),
  });
  worker = await Worker.create({
    connection: environment.nativeConnection,
    taskQueue,
    workflowBundle,
    activities,
  });
  polling = worker.run();
}, { timeout: 60_000 });

after(async () => {
  lingering.resolve();
  worker.shutdown();
  await polling;
  await direct.connection.close();
  await environment.teardown();
}, { timeout: 60_000 });

async function until<T>(label: string, read: () => T | Promise<T>, done: (value: T) => boolean): Promise<T> {
  const stop = Date.now() + deadlineMs;
  for (;;) {
    const value = await read();
    if (done(value)) return value;
    if (Date.now() > stop) throw new Error(`${label} not reached within ${String(deadlineMs)} ms`);
    await delay(20);
  }
}

const startLedger = (workflowId: string, input: Partial<LedgerInput> = {}) => environment.client.workflow.start(ledger, {
  taskQueue, workflowId, args: [{ run: 1, applied: [], calls: [], holdsActivity: false, ...input }],
});

const startSender = (workflowId: string, request: Offer, rolls: boolean) =>
  environment.client.workflow.start(sender, { taskQueue, workflowId, args: [request, rolls] });

/** The current Run of a chain, whichever Run that is. */
const chain = (workflowId: string) => environment.client.workflow.getHandle(workflowId);

const runOf = async (workflowId: string): Promise<string> => (await chain(workflowId).describe()).runId;

async function eventsOf(workflowId: string, runId: string) {
  return (await environment.client.workflow.getHandle(workflowId, runId).fetchHistory()).events ?? [];
}

const typesOf = async (workflowId: string, runId: string) => (await eventsOf(workflowId, runId)).map(({ eventType }) => eventType);

type HistoryEvent = Awaited<ReturnType<typeof eventsOf>>[number];

/** The Update IDs a Run's history accepted, in its order. */
const accepted = (events: ReadonlyArray<HistoryEvent>): string[] => events.flatMap((event) => {
  const id = event.workflowExecutionUpdateAcceptedEventAttributes?.acceptedRequest?.meta?.updateId;
  return typeof id === "string" ? [id] : [];
});

const addNamed = (workflowId: string, name: string): Promise<string> =>
  direct.workflow.getHandle(workflowId).executeUpdate(add, { args: [name], updateId: name });

async function statusOfCall(call: Promise<unknown>): Promise<Status> {
  try {
    await call;
  } catch (error) {
    return statusOf(error);
  }
  return assert.fail("the server took a call it was to refuse");
}

async function fill(workflowId: string, from: number): Promise<void> {
  for (let index = from; index <= totalLimit; index += 1) await addNamed(workflowId, `taken-${String(index)}`);
}

const totalReached = `The limit on the total number of distinct updates in this workflow has been reached (${String(totalLimit)}).`;
const inFlightReached = `limit on number of concurrent in-flight updates has been reached (${String(inFlightLimit)})`;

test("an Update its validator refuses leaves no Event and does not count towards the limit of a Run", bounded, async () => {
  const target = "refused-updates";
  const { firstExecutionRunId: runId } = await startLedger(target);
  await addNamed(target, "taken-1");
  const written = await typesOf(target, runId);
  for (let index = 0; index <= totalLimit; index += 1) await assert.rejects(addNamed(target, `refused-${String(index)}`), WorkflowUpdateFailedError);
  assert.deepEqual(await typesOf(target, runId), written);
  await fill(target, 2);
  assert.equal((await statusOfCall(addNamed(target, "one-too-many"))).code, Refusal.FailedPrecondition);
  assert.equal(accepted(await eventsOf(target, runId)).length, totalLimit);
});

test("an Update beyond the limit of a Run is refused without a trace, and the next Run takes its repeat", bounded, async (t: TestContext) => {
  const [target, from] = ["full-run", "full-run-sender"];
  const { firstExecutionRunId: runId } = await startLedger(target);
  await fill(target, 1);
  const written = await typesOf(target, runId);
  const sending = await startSender(from, { target, update: "add", name: "late" }, false);
  const refused = (await until("two refusals", () => attemptsOf(from).filter(({ refusal }) => refusal !== undefined), ({ length }) => length >= 2)).slice(0, 2);
  for (const { refusal } of refused) {
    assert.equal(refusal?.code, Refusal.FailedPrecondition);
    assert(refusal.details.startsWith(totalReached), refusal.details);
  }
  t.diagnostic(`refused beyond the total: ${JSON.stringify(refused[0]?.refusal)}`);
  assert.deepEqual(await typesOf(target, runId), written);
  assert.equal((await chain(target).query(state)).calls.length, totalLimit);

  await chain(target).signal(roll);
  assert.equal(await sending.result(), `call ${String(totalLimit + 1)} in run 2`);
  assert(!accepted(await eventsOf(target, runId)).includes("late"));
  assert.deepEqual(accepted(await eventsOf(target, await runOf(target))), ["late"]);
});

// The population's Activities send over their Worker's connection, whose errors hold the server's text elsewhere (`updatesSpent`).
test("an Update beyond the limit of a Run, one sent with a start included, is known for that over a client's and a Worker's connection", bounded, async (t: TestContext) => {
  const target = "full-run-by-both";
  await startLedger(target);
  await fill(target, 1);
  const workers = new Client({ connection: environment.nativeConnection, namespace: environment.client.options.namespace });
  for (const [connection, client] of [["a client's", direct], ["a Worker's", workers]] as const) {
    const startWorkflowOperation = new WithStartWorkflowOperation(ledger, {
      taskQueue, workflowId: target, workflowIdConflictPolicy: "USE_EXISTING", args: [{ run: 1, applied: [], calls: [], holdsActivity: false }],
    });
    for (const [sending, call] of [
      ["alone", () => client.workflow.getHandle(target).executeUpdate(add, { args: ["late"], updateId: "late" })],
      ["with a start", () => client.workflow.executeUpdateWithStart(add, { args: ["late"], updateId: "late", startWorkflowOperation })],
    ] as const) {
      const error = await call().then(() => assert.fail("the server took an Update it was to refuse"), (refused: unknown) => refused);
      const cause = error instanceof Error && !isGrpcServiceError(error) ? error.cause : error;
      if (isGrpcServiceError(cause)) t.diagnostic(`${sending} over ${connection} connection: ${JSON.stringify({ code: cause.code, details: cause.details, message: cause.message })}`);
      assert.ok(updatesSpent(error), `${sending} over ${connection} connection: ${String(error)}`);
    }
  }
  assert.equal((await chain(target).query(state)).calls.length, totalLimit);
});

test("an Update beyond those in flight is refused without a trace, and the next Run takes its repeat", bounded, async (t: TestContext) => {
  const [target, from] = ["crowded-run", "crowded-run-sender"];
  const { firstExecutionRunId: runId } = await startLedger(target);
  const waiting = await Promise.all(Array.from({ length: inFlightLimit }, (_, index) => chain(target).startUpdate(held, {
    args: [`held-${String(index)}`], updateId: `held-${String(index)}`, waitForStage: WorkflowUpdateStage.ACCEPTED,
  })));
  const written = await typesOf(target, runId);
  const sending = await startSender(from, { target, update: "add", name: "late" }, false);
  const refused = (await until("two refusals", () => attemptsOf(from).filter(({ refusal }) => refusal !== undefined), ({ length }) => length >= 2)).slice(0, 2);
  for (const { refusal } of refused) assert.deepEqual(refusal, { code: Refusal.ResourceExhausted, details: inFlightReached });
  t.diagnostic(`refused beyond those in flight: ${JSON.stringify(refused[0]?.refusal)}`);
  assert.deepEqual(await typesOf(target, runId), written);

  await chain(target).signal(releaseAndRoll);
  assert.equal(await sending.result(), `call ${String(inFlightLimit + 1)} in run 2`);
  assert.equal(new Set(await Promise.all(waiting.map((update) => update.result()))).size, inFlightLimit);
  assert(!accepted(await eventsOf(target, runId)).includes("late"));
});

test("an Activity's attempt outlives the Run that scheduled it, and its late Update meets the target's own ledger", bounded, async () => {
  const [target, from] = ["outlived", "outlived-sender"];
  const gate = Promise.withResolvers<void>();
  const { firstExecutionRunId: targetRun } = await startLedger(target);
  beforeSending.set(from, async (made) => { if (made === attemptsOf(from)[0]) await gate.promise; });
  const { firstExecutionRunId: first } = await startSender(from, { target, update: "add", name: "once" }, true);
  await until("the first attempt under way", () => attemptsOf(from).length, (length) => length === 1);
  await chain(from).signal(roll);
  assert.equal(await chain(from).result(), "call 1 in run 1", "the next Run offers the same, and it is taken");
  assert.equal(attemptsOf(from)[0]?.answer, undefined, "the first Run's attempt is still under way");

  await chain(target).signal(roll);
  await until("the target's next Run", () => runOf(target), (runId) => runId !== targetRun);
  gate.resolve();
  const late = await until("the late attempt's end", () => attemptsOf(from)[0], (made) => (made?.answer ?? made?.refusal) !== undefined);
  assert.deepEqual(late, { runId: first, attempt: 1, answer: "call 2 in run 2" }, "the server forgets an Update ID with its Run, so the late Update reaches the handler");
  assert.deepEqual((await chain(target).query(state)).applied, ["once"]);
  assert.equal(attemptsOf(from).filter(({ runId }) => runId === first).length, 1);
});

test("an Activity whose Run ended is not tried again, and a heartbeat tells its attempt so", bounded, async (t: TestContext) => {
  const [target, from] = ["untried", "untried-sender"];
  const gate = Promise.withResolvers<void>();
  let told: string | undefined;
  await startLedger(target);
  beforeSending.set(from, async (made) => {
    if (made !== attemptsOf(from)[0]) return;
    await gate.promise;
    const context = Context.current();
    context.heartbeat();
    await Promise.race([context.cancelled.catch(() => undefined), delay(5_000)]);
    told = JSON.stringify(context.cancellationDetails ?? {});
    throw new Error("the attempt fails after its Run ended");
  });
  const { firstExecutionRunId: first } = await startSender(from, { target, update: "add", name: "once" }, true);
  await until("the first attempt under way", () => attemptsOf(from).length, (length) => length === 1);
  await chain(from).signal(roll);
  assert.equal(await chain(from).result(), "call 1 in run 1");
  gate.resolve();
  await until("the late attempt's failure", () => told, (details) => details !== undefined);
  t.diagnostic(`a heartbeat after the Run's end was told: ${String(told)}`);
  assert.equal((JSON.parse(told ?? "{}") as { notFound?: boolean }).notFound, true);
  // Twenty times the retry interval: an attempt the server still owed would have come.
  await delay(2_000);
  assert.deepEqual(attemptsOf(from).filter(({ runId }) => runId === first).map(({ attempt }) => attempt), [1]);
});

test("a second sender of an Update ID gets the first answer within a Run, also when the first sender's Run is gone", bounded, async () => {
  const [target, from] = ["same-answer", "same-answer-sender"];
  const { firstExecutionRunId: runId } = await startLedger(target);
  const { firstExecutionRunId: first } = await startSender(from, { target, update: "held", name: "once" }, true);
  await until("the first Run's Update", () => chain(target).query(state), ({ calls }) => calls.length === 1);
  await chain(from).signal(roll);
  await until("the next Run's attempt", () => attemptsOf(from), (made) => made.some((attempt) => attempt.runId !== first));
  await chain(target).signal(release);
  assert.equal(await chain(from).result(), "call 1 in run 1");
  assert.equal((await until("the first Run's answer", () => attemptsOf(from)[0], (attempt) => attempt?.answer !== undefined))?.answer, "call 1 in run 1");

  const again = await startSender(`${from}-later`, { target, update: "held", name: "once" }, false);
  assert.equal(await again.result(), "call 1 in run 1", "an Update long completed answers another Workflow's sender");
  assert.equal((await chain(target).query(state)).calls.length, 1);
  assert.deepEqual(accepted(await eventsOf(target, runId)), ["once"]);
});

test("a Run continues as new in the Workflow Task that answers its waiting Updates, an Activity still under way", bounded, async () => {
  const target = "answering-roll";
  const { firstExecutionRunId: runId } = await startLedger(target, { holdsActivity: true });
  const waiting = [
    chain(target).executeUpdate(held, { args: ["first"], updateId: "first" }),
    chain(target).executeUpdate(held, { args: ["second"], updateId: "second" }),
  ];
  await until("both Updates waiting", () => chain(target).query(state), ({ calls }) => calls.length === 2);
  await until("the Activity under way", async () => (await chain(target).describe()).raw.pendingActivities ?? [], ({ length }) => length === 1);
  await chain(target).signal(releaseAndRoll);
  assert.deepEqual((await Promise.all(waiting)).sort(), ["call 1 in run 1", "call 2 in run 1"]);

  const events = await eventsOf(target, runId);
  const closing = events.at(-1)?.workflowExecutionContinuedAsNewEventAttributes;
  assert(closing?.workflowTaskCompletedEventId != null, "the Run ended by continuing as new");
  const task = String(closing.workflowTaskCompletedEventId);
  const completed = events.filter((event) => event.workflowExecutionUpdateCompletedEventAttributes != null);
  assert.equal(completed.length, 2);
  const taskCompleted = events.findIndex(({ eventId }) => String(eventId) === task);
  assert(completed.every((event) => events.indexOf(event) > taskCompleted), "one Workflow Task wrote both answers and the Run's end");
  assert(events.every((event) => event.activityTaskCompletedEventAttributes == null), "the Activity is still under way");
  assert.equal((await chain(target).query(state)).run, 2);
});

type Hold = { readonly reached: PromiseWithResolvers<void>; readonly opened: PromiseWithResolvers<void> };
/** A Worker of `queue` that from `holds` on holds what it encodes, as the next Run's argument, which it encodes before it completes the task. */
async function holdingWorker(queue: string): Promise<{ readonly holding: Worker; readonly holds: () => Hold }> {
  let hold: Hold | null = null;
  const holding = await Worker.create({
    connection: environment.nativeConnection, taskQueue: queue, workflowBundle,
    dataConverter: { payloadCodecs: [{
      encode: async (payloads) => {
        hold?.reached.resolve();
        await hold?.opened.promise;
        return payloads;
      },
      decode: (payloads) => Promise.resolve(payloads),
    }] },
  });
  return { holding, holds: () => hold = { reached: Promise.withResolvers(), opened: Promise.withResolvers() } };
}

test("a Signal that comes while its Run continues as new is handled once, and the next Run holds what it did", bounded, async () => {
  const [workflowId, queue] = ["signaled", `${taskQueue}-signaled`];
  const { holding, holds } = await holdingWorker(queue);
  await holding.runUntil(async () => {
    const { firstExecutionRunId: first } = await environment.client.workflow.start(ledger, {
      taskQueue: queue, workflowId, args: [{ run: 1, applied: [], calls: [], holdsActivity: false }],
    });
    assert.equal(await addNamed(workflowId, "early"), "call 1 in run 1");
    const hold = holds();
    await chain(workflowId).signal(roll);
    await hold.reached.promise;
    await chain(workflowId).signal(note, "late");
    hold.opened.resolve();
    await until("the next Run", () => runOf(workflowId), (runId) => runId !== first);
    const { run, calls } = await chain(workflowId).query(state);
    assert.equal(run, 2);
    assert.deepEqual(calls.map(({ name }) => name), ["early", "late"]);
  });
});

/** The names the ledger `workflowId` took, in their order, as a Worker without a memory finds them by the replay of its history. */
async function replayedCalls(queue: string, workflowId: string): Promise<readonly string[]> {
  const replaying = await Worker.create({ connection: environment.nativeConnection, taskQueue: queue, workflowBundle, maxCachedWorkflows: 0 });
  return replaying.runUntil(async () => (await chain(workflowId).query(state)).calls.map(({ name }) => name));
}

const isSignal = (event: HistoryEvent): boolean => event.workflowExecutionSignaledEventAttributes != null;
const accepts = (name: string) => (event: HistoryEvent): boolean => accepted([event]).includes(name);
const currentEvents = async (workflowId: string) => (await chain(workflowId).fetchHistory()).events ?? [];

/**
 * A Worker of `queue` that fails every Workflow Task from the first one on that brings an Update with the argument `name`; `met` tells of that one.
 * It cannot decode them, which fails a Task as a step does that the Workflow cannot carry out.
 */
async function failingWorker(queue: string, name: string): Promise<{ readonly failing: Worker; readonly met: Promise<void> }> {
  const { promise: met, resolve } = Promise.withResolvers<void>();
  let fails = false;
  const failing = await Worker.create({
    connection: environment.nativeConnection, taskQueue: queue, workflowBundle,
    dataConverter: { payloadCodecs: [{
      encode: (payloads) => Promise.resolve(payloads),
      decode: async (payloads) => {
        fails ||= payloads.some(({ data }) => Buffer.from(data ?? []).toString() === JSON.stringify(name));
        if (!fails) return payloads;
        resolve();
        throw new Error("this Worker reads nothing any more");
      },
    }] },
  });
  return { failing, met };
}

// By the sources: the server lets every Update of a Task be processed behind the Events before that Task's start, whenever it was sent (Server 1.31.2,
// `service/history/workflow/update/registry.go`, `Send`), and Core keeps to that (SDK 1.27.0, `workflow_machines.rs`). In a Run's first Task the SDK
// holds both back until their handlers are set, so there the handler of the Signal has to be set first, as the ledger does (`setHandler`).
for (const [when, first] of [["later", false], ["first", true]] as const) {
  test(`a Signal is handled before an Update that was sent earlier and failed with its Task, in a Run's ${when} Task`, bounded, async () => {
    const [workflowId, queue] = [`overtaken-${when}`, `${taskQueue}-overtaken-${when}`];
    const { client } = environment;
    // The server waits so long for each attempt of the failing Task but the first, and keeps the Signal back meanwhile.
    const options = { taskQueue: queue, workflowId, workflowTaskTimeout: "2s" as const, args: [{ run: 1, applied: [], calls: [], holdsActivity: false }] as [LedgerInput] };
    const update = { args: ["earlier"] as [string], updateId: "earlier" };
    const { failing, met } = await failingWorker(queue, "earlier");
    await failing.runUntil(async () => {
      if (!first) {
        await client.workflow.start(ledger, options);
        assert.equal(await addNamed(workflowId, "kept"), "call 1 in run 1");
      }
      const sent = first
        ? client.workflow.executeUpdateWithStart(add, { ...update, startWorkflowOperation: new WithStartWorkflowOperation(ledger, { ...options, workflowIdConflictPolicy: "FAIL" }) })
        : chain(workflowId).executeUpdate(add, update);
      // Whether its sender is told of the failure or its call is repeated is not what is shown here.
      sent.catch(() => undefined);
      await met;
      const failed = await until("the failed Task", () => currentEvents(workflowId), (events) => events.some(({ workflowTaskFailedEventAttributes: failure }) => failure != null));
      assert.equal(failed.some(({ workflowTaskCompletedEventAttributes: completed }) => completed != null), !first);
    });
    await chain(workflowId).signal(note, "withdraw");
    await until("the Signal in the history", () => currentEvents(workflowId), (events) => events.some(isSignal));

    const names = [...first ? [] : ["kept"], "withdraw", "earlier"];
    const serving = await Worker.create({ connection: environment.nativeConnection, taskQueue: queue, workflowBundle });
    await serving.runUntil(async () => {
      assert.equal(await chain(workflowId).executeUpdate(add, update), `call ${String(names.length)} in run 1`);
    });
    const events = await currentEvents(workflowId);
    assert.ok(events.findIndex(isSignal) < events.findIndex(accepts("earlier")), "the history has them in the same order");
    assert.deepEqual(await replayedCalls(queue, workflowId), names);
  });
}

// The server keeps the Signal back until the Task ends and gives it its number only then (Server 1.31.2, `service/history/historybuilder/event_store.go`,
// `bufferEvent`), behind the Events of the Task's own completion (`respondworkflowtaskcompleted/api.go`).
test("a Signal sent during a Workflow Task stands in the history only behind the Update that this Task accepted, and is handled after it", bounded, async () => {
  const [workflowId, queue] = ["behind", `${taskQueue}-behind`];
  const { holding, holds } = await holdingWorker(queue);
  await holding.runUntil(async () => {
    await environment.client.workflow.start(ledger, { taskQueue: queue, workflowId, args: [{ run: 1, applied: [], calls: [], holdsActivity: false }] });
    assert.equal(await addNamed(workflowId, "kept"), "call 1 in run 1");
    const hold = holds();
    const taken = addNamed(workflowId, "taken");
    await hold.reached.promise;
    await chain(workflowId).signal(note, "withdraw");
    assert.equal((await currentEvents(workflowId)).some(isSignal), false, "it is kept back");
    hold.opened.resolve();
    assert.equal(await taken, "call 2 in run 1");
    const events = await until("the Signal in the history", () => currentEvents(workflowId), (found) => found.some(isSignal));
    const [acceptedAt, signaledAt] = [events.findIndex(accepts("taken")), events.findIndex(isSignal)];
    assert.ok(acceptedAt >= 0 && acceptedAt < signaledAt, `${String(acceptedAt)} and ${String(signaledAt)}`);
    assert.ok(events.slice(0, acceptedAt).some(({ workflowTaskCompletedEventAttributes: completed }) => completed != null));
  });
  assert.deepEqual(await replayedCalls(queue, workflowId), ["kept", "taken", "withdraw"]);
});

test("a Reset to before a Signal applies it again, once, as it does the Updates taken since", bounded, async (t: TestContext) => {
  const [workflowId, queue] = ["reset", `${taskQueue}-reset`];
  const names = ["taken", "withdraw", "later"];
  const serving = await Worker.create({ connection: environment.nativeConnection, taskQueue: queue, workflowBundle });
  await serving.runUntil(async () => {
    const { client } = environment;
    const { firstExecutionRunId: before } = await client.workflow.start(ledger, { taskQueue: queue, workflowId, args: [{ run: 1, applied: [], calls: [], holdsActivity: false }] });
    const point = (await until("the first Task", () => currentEvents(workflowId), (events) => events.some((event) => event.workflowTaskCompletedEventAttributes != null)))
      .find((event) => event.workflowTaskCompletedEventAttributes != null);
    assert.ok(point?.eventId);
    assert.equal(await addNamed(workflowId, "taken"), "call 1 in run 1");
    await chain(workflowId).signal(note, "withdraw");
    assert.equal(await addNamed(workflowId, "later"), "call 3 in run 1");
    await client.workflowService.resetWorkflowExecution({ namespace: client.options.namespace, workflowExecution: { workflowId, runId: before }, requestId: randomUUID(),
      reason: "to before the Signal", workflowTaskFinishEventId: point.eventId });
    const { calls } = await until("all three again", () => chain(workflowId).query(state), ({ calls: { length } }) => length >= names.length);
    assert.notEqual(await runOf(workflowId), before);
    assert.deepEqual(calls.map(({ name }) => name).toSorted(), names.toSorted());
    t.diagnostic(`after a Reset the Worker that carried them out took ${JSON.stringify(calls.map(({ name }) => name))}`);
  });
  const replayed = await replayedCalls(queue, workflowId);
  // Core puts an Update that it replays behind all Events of its Task, and one that a Reset brings again at its own place, so the two orders may differ.
  t.diagnostic(`after a Reset a replay takes ${JSON.stringify(replayed)}`);
  assert.deepEqual(replayed.toSorted(), names.toSorted());
});

test("an Update that comes while its Run continues as new is told each time that the Run is closing, and the host's client has the next Run take it", bounded, async () => {
  const [workflowId, queue] = ["closing", `${taskQueue}-held`];
  const { holding, holds } = await holdingWorker(queue);
  await holding.runUntil(async () => {
    const { firstExecutionRunId: first } = await environment.client.workflow.start(commanded, { taskQueue: queue, workflowId, args: [1] });
    assert.equal((await chain(workflowId).executeUpdate(command, { args: ["early"], updateId: "early" })).revision, 1);
    const hold = holds();
    await chain(workflowId).signal(roll);
    await hold.reached.promise;
    const run = direct.workflow.getHandle(workflowId, first);
    const send = () => run.startUpdate(command, { args: ["late"], updateId: "late", waitForStage: WorkflowUpdateStage.ACCEPTED });
    const refused = assert.rejects(send(), runIsClosing);
    const answered = new ProcessClient(environment.client, queue).command(workflowId, "sent", "sent");
    // Both requests have reached the server by then, as the refusal below confirms.
    await delay(1_000);
    const opened = performance.now();
    hold.opened.resolve();
    assert.deepEqual(await answered, { outcome: "committed", code: null, revision: 2 });
    assert(performance.now() - opened < 10_000, "the client does not repeat it to the closed Run");
    await refused;
    assert.equal((await run.describe()).status.name, "CONTINUED_AS_NEW");
    await assert.rejects(send(), runIsClosing, "sent again");
    await assert.rejects(run.getUpdateHandle("late").result(), runIsClosing, "asked for its outcome");
    assert.equal((await run.getUpdateHandle<{ revision: number }>("early").result()).revision, 1, "one the Run took keeps its answer");
  });
});

// Temporal's SDK can complete a Task without having read an Update that came with it (TD-012), which nobody can bring about at
// will. The server hears no more of it than here, where the test itself completes the Tasks.
test("an Update that a Worker skipped is ended by the server with its own failure, and taken when it is sent again under its ID", bounded, async () => {
  const [workflowId, queue] = ["skipping", `${taskQueue}-skips`];
  const { client } = environment;
  const { workflowService, options: { namespace } } = client;
  /** Completes the next Task and says nothing of what came with it. */
  const completesOne = () => until("a Workflow Task", async () => {
    const { taskToken, messages } = await client.withDeadline(Date.now() + deadlineMs, () =>
      workflowService.pollWorkflowTaskQueue({ namespace, taskQueue: { name: queue }, identity: "skips" }));
    if (taskToken.length > 0) await workflowService.respondWorkflowTaskCompleted({ namespace, taskToken, identity: "skips", commands: [] });
    return { taken: taskToken.length > 0, updates: messages.length };
  }, ({ taken }) => taken);
  const { firstExecutionRunId: run } = await client.workflow.start(commanded, { taskQueue: queue, workflowId, args: [1] });
  assert.equal((await completesOne()).updates, 0);

  const skipped = assert.rejects(direct.workflow.getHandle(workflowId).executeUpdate(command, { args: ["bare"], updateId: "bare" }), updateSkipped);
  assert.equal((await completesOne()).updates, 1);
  await skipped;
  const answered = new ProcessClient(client, queue).command(workflowId, "sent", "sent");
  assert.equal((await completesOne()).updates, 1);
  const serving = await Worker.create({ connection: environment.nativeConnection, taskQueue: queue, workflowBundle });
  await serving.runUntil(async () => {
    assert.deepEqual(await answered, { outcome: "committed", code: null, revision: 1 });
    assert.equal((await chain(workflowId).executeUpdate(command, { args: ["bare"], updateId: "bare" })).revision, 1);
  });
  assert.deepEqual(accepted(await eventsOf(workflowId, run)), ["sent", "bare"], "no Event tells of the skipped ones");
});

test("a Query sent after an answer sees its effect, also right after the Run continued as new", bounded, async () => {
  const target = "seen";
  await startLedger(target);
  for (let round = 1; round <= 5; round += 1) {
    await addNamed(target, `added-${String(round)}`);
    assert((await chain(target).query(state)).applied.includes(`added-${String(round)}`));
    await chain(target).signal(note, `noted-${String(round)}`);
    assert((await chain(target).query(state)).applied.includes(`noted-${String(round)}`), "a Signal the server took is seen as well");
    await chain(target).executeUpdate(addAndRoll, { args: [`rolled-${String(round)}`], updateId: `rolled-${String(round)}` });
    const seen = await chain(target).query(state);
    assert(seen.applied.includes(`rolled-${String(round)}`));
    assert.equal(seen.run, round + 1);
  }
});

test("a Workflow terminated before its first Workflow Task is described at once and refuses a Query and an Update", bounded, async (t: TestContext) => {
  const workflowId = "untasked";
  const handle = await environment.client.workflow.start(ledger, {
    taskQueue: `${taskQueue}-nobody-polls`, workflowId, args: [{ run: 1, applied: [], calls: [], holdsActivity: false }],
  });
  await handle.terminate("closed before a Worker took it");
  const { workflowService, options: { namespace } } = direct;
  const timed = async <T>(label: string, call: Promise<T>): Promise<T> => {
    const from = performance.now();
    const result = await call;
    const took = performance.now() - from;
    t.diagnostic(`${label}: ${took.toFixed(1)} ms, ${JSON.stringify(result)}`);
    assert(took < 2_000, `${label} took ${took.toFixed(0)} ms`);
    return result;
  };
  assert.equal(await timed("describe", direct.workflow.getHandle(workflowId).describe().then(({ status }) => status.name)), "TERMINATED");
  assert.deepEqual(await timed("Query", statusOfCall(workflowService.queryWorkflow({
    namespace, execution: { workflowId }, query: { queryType: state.name },
  }))), { code: Refusal.FailedPrecondition, details: "Workflow execution closed before WorkflowTaskStarted event" });
  assert.deepEqual(await timed("Update", statusOfCall(workflowService.updateWorkflowExecution({
    namespace, workflowExecution: { workflowId }, request: { meta: { updateId: "late" }, input: { name: add.name } },
    waitPolicy: { lifecycleStage: updateCompleted },
  }))), { code: Refusal.NotFound, details: "workflow execution already completed" });
});

// `not-found.ts` and `closed-chain.ts` take a chain, a Schedule or an Update for unknown only by this detail, so without it a new command, whose record it looks for, would never act.
test("the server gives its own not-found the typed detail, over the client's connection and over the Worker's", bounded, async (t: TestContext) => {
  const [open, closed, rolled, scheduleId] = ["unfound-open", "unfound-closed", "unfound-rolled", "unfound-schedule"];
  const { firstExecutionRunId: openRun } = await startLedger(open);
  const ended = await startLedger(closed);
  await chain(closed).query(state);
  await ended.terminate("closed for the test");
  const { firstExecutionRunId: rolledRun } = await startLedger(rolled);
  await chain(rolled).executeUpdate(addAndRoll, { args: ["rolled"], updateId: "rolled" });
  await until("the next Run", () => runOf(rolled), (runId) => runId !== rolledRun);
  const schedule = await direct.schedule.create({
    scheduleId, spec: {}, state: { paused: true }, action: { type: "startWorkflow", workflowType: ledger, taskQueue, args: [{ run: 1, applied: [], calls: [], holdsActivity: false }] },
  });
  await schedule.delete();

  const found: Record<string, unknown> = {};
  const expected: Record<string, unknown> = {};
  for (const [connection, client] of [["client", direct], ["Worker", new Client({ connection: environment.nativeConnection })]] as const) {
    const { workflowService, options: { namespace } } = client;
    const poll = (workflowId: string, runId?: string) => workflowService.pollWorkflowExecutionUpdate({
      namespace, updateRef: { workflowExecution: { workflowId, ...runId === undefined ? {} : { runId } }, updateId: "never sent" }, waitPolicy: { lifecycleStage: updateCompleted },
    });
    const calls: Readonly<Record<string, () => Promise<unknown>>> = {
      "describe of an unknown chain": () => workflowService.describeWorkflowExecution({ namespace, execution: { workflowId: "unfound" } }),
      "history of an unknown chain": () => workflowService.getWorkflowExecutionHistory({ namespace, execution: { workflowId: "unfound" }, maximumPageSize: 1 }),
      "poll of an unknown chain": () => poll("unfound"),
      "poll of an unknown Update of an open Run": () => poll(open, openRun),
      "poll of an unknown Update of a closed Run": () => poll(closed, ended.firstExecutionRunId),
      "poll of an unknown Update of a continued Run": () => poll(rolled, rolledRun),
      "describe of an unknown Schedule": () => workflowService.describeSchedule({ namespace, scheduleId: "unfound" }),
      "describe of a deleted Schedule": () => workflowService.describeSchedule({ namespace, scheduleId }),
      "deletion of an unknown Schedule": () => workflowService.deleteSchedule({ namespace, scheduleId: "unfound" }),
    };
    for (const [name, call] of Object.entries(calls)) {
      const label = `${connection}: ${name}`;
      const from = performance.now();
      const error: unknown = await client.withDeadline(Date.now() + 5_000, call).then(() => "answered", (failure: unknown) => failure);
      const details = isGrpcServiceError(error) ? error.metadata.get("grpc-status-details-bin") : [];
      t.diagnostic(`${label}: ${isGrpcServiceError(error) ? `${String(error.code)} ${error.details}` : String(error)}, ${(performance.now() - from).toFixed(0)} ms, ${
        details.map((detail) => JSON.stringify(Buffer.from(detail).toString("latin1"))).join() || "no detail"}`);
      found[label] = isGrpcServiceError(error) && error.code === Refusal.NotFound && saysNotFound(details);
      expected[label] = true;
    }
  }
  assert.deepEqual(found, expected);
});

/** What a Workflow is told of an Activity that no Worker took in the time it may stand in its queue. */
const untaken = { kind: "ended", retryState: "TIMEOUT", timeout: "SCHEDULE_TO_START" } as const;

const startLender = (workflowId: string, lending: Omit<Lending, "queue">) =>
  environment.client.workflow.start(lender, { taskQueue, workflowId, args: [{ queue: `${taskQueue}-${workflowId}`, ...lending }] });

/** Runs `act` while a Worker with one place serves the queue of the lender `workflowId`. */
async function lentTo<T>(workflowId: string, work: LentActivities["work"], act: () => Promise<T>): Promise<T> {
  const lent = await Worker.create({
    connection: environment.nativeConnection, taskQueue: `${taskQueue}-${workflowId}`, activities: { work }, maxConcurrentActivityTaskExecutions: 1,
  });
  return lent.runUntil(act);
}

/** The Events of the Activities of a lender's only Run, and the milliseconds from the first to the last of them. */
async function lentEvents(workflowId: string) {
  const events = (await eventsOf(workflowId, await runOf(workflowId))).filter((event) => event.activityTaskScheduledEventAttributes != null ||
    event.activityTaskStartedEventAttributes != null || event.activityTaskTimedOutEventAttributes != null || event.activityTaskCompletedEventAttributes != null);
  const at = events.map(({ eventTime }) => Number(eventTime?.seconds ?? 0) * 1_000 + (eventTime?.nanos ?? 0) / 1_000_000);
  return { count: events.length, tookMs: (at.at(-1) ?? 0) - (at[0] ?? 0) };
}

test("an Activity that no Worker takes in its schedule-to-start time ends with that timeout, without another attempt and with two Events", bounded, async (t: TestContext) => {
  const handle = await startLender("never-taken", { count: 1, lentMs: 1_000, attemptMs: 10_000, pauseMs: 100 });
  assert.deepEqual(await handle.result(), [{ ...untaken, details: null, before: false }] satisfies LentEnd[]);
  const { count, tookMs } = await lentEvents("never-taken");
  t.diagnostic(`given back after ${tookMs.toFixed(0)} ms`);
  assert.equal(count, 2);
  assert(tookMs >= 1_000 && tookMs < 5_000);
});

test("the time to take a next attempt begins after the pause before it, and its end hands over the lost attempt's heartbeat and names that attempt's end as its cause", bounded, async (t: TestContext) => {
  const [lentMs, attemptMs, pauseMs] = [1_000, 2_000, 6_000];
  const gate = Promise.withResolvers<void>();
  const calls: number[] = [];
  const handle = await startLender("lost-worker", { count: 1, lentMs, attemptMs, pauseMs });
  await lentTo("lost-worker", async () => {
    const context = Context.current();
    calls.push(context.info.attempt);
    context.heartbeat({ done: 7 });
    // To the server a Worker that is lost is one that reports nothing until the attempt's time is over.
    await gate.promise;
    return "too late";
  }, async () => {
    await until("the pause before the second attempt", async () => (await handle.describe()).raw.pendingActivities?.[0]?.attempt, (attempt) => attempt === 2);
    gate.resolve();
  });
  assert.deepEqual(await handle.result(), [{ ...untaken, details: { done: 7 }, before: true }] satisfies LentEnd[]);
  assert.deepEqual(calls, [1]);
  const { count, tookMs } = await lentEvents("lost-worker");
  t.diagnostic(`given back after ${tookMs.toFixed(0)} ms`);
  assert.equal(count, 2);
  assert(tookMs >= attemptMs + pauseMs + lentMs, "the pause does not count");
});

test("an Activity a Worker took is never ended by its schedule-to-start time, and one that time ended is never handed out", bounded, async (t: TestContext) => {
  const long = await startLender("long-work", { count: 1, lentMs: 1_000, attemptMs: 10_000, pauseMs: 100 });
  const attemptsMade: number[] = [];
  assert.deepEqual(await lentTo("long-work", async () => {
    attemptsMade.push(Context.current().info.attempt);
    await delay(3_000);
    return "worked";
  }, () => long.result()), [{ kind: "answered", answer: "worked" }] satisfies LentEnd[]);
  assert.deepEqual(attemptsMade, [1]);

  // One place and many Activities, so that their times end while the Worker takes one after the other.
  const taken: number[] = [];
  const ends = await lentTo("crowded", async (place) => {
    taken.push(place);
    await delay(100);
    return String(place);
  }, async () => {
    const answers = await (await startLender("crowded", { count: 30, lentMs: 1_000, attemptMs: 10_000, pauseMs: 100 })).result();
    // Time for one more to be handed out, were the queue to hold any.
    await delay(1_000);
    return answers;
  });
  const answered = ends.flatMap((end, place) => end.kind === "answered" ? [place] : []);
  t.diagnostic(`${String(answered.length)} of ${String(ends.length)} were taken`);
  assert.deepEqual(taken.toSorted((left, right) => left - right), answered);
  assert(answered.length > 0 && answered.length < ends.length);
  for (const end of ends) if (end.kind === "ended") assert.deepEqual(end, { ...untaken, details: null, before: false } satisfies LentEnd);
});
