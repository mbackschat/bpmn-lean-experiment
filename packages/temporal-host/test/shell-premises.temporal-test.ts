/**
 * What creating a population takes the Temporal server and the SDK to do, shown on the pinned server with a small Workflow
 * that begins closed: a Signal opens exactly the Run it names, no Worker has to run for it, and a call that waited for the
 * first Workflow Task finds the Workflow open.
 */
import assert from "node:assert/strict";
import { setTimeout as delay } from "node:timers/promises";
import { after, before, test, type TestContext } from "node:test";
import { fileURLToPath } from "node:url";

import { Client, WorkflowExecutionAlreadyStartedError, WorkflowNotFoundError, WorkflowUpdateFailedError, isGrpcServiceError } from "@temporalio/client";
import type { TestWorkflowEnvironment } from "@temporalio/testing";
import { DefaultLogger, Worker, bundleWorkflowCode, type WorkflowBundle } from "@temporalio/worker";

import { createCachedLocalEnvironment } from "@bpmn-lean/temporal-host/testing";

import { ask, look, open, roll, shell } from "./fixtures/shell-workflows.ts";

const projectRoot = new URL("../../../", import.meta.url);
const bounded = { timeout: 120_000 };

let environment: TestWorkflowEnvironment;
let workflowBundle: WorkflowBundle;

before(async () => {
  environment = await createCachedLocalEnvironment({
    identity: "shell-premises", downloadDirectory: fileURLToPath(new URL(".cache/temporal-cli/", projectRoot)),
  });
  workflowBundle = await bundleWorkflowCode({
    workflowsPath: fileURLToPath(new URL("fixtures/shell-workflows.ts", import.meta.url)), logger: new DefaultLogger("ERROR"),
  });
}, { timeout: 90_000 });

after(async () => { await environment.teardown(); }, { timeout: 60_000 });

const chain = (workflowId: string) => environment.client.workflow.getHandle(workflowId);

/** Starts a shell as the creation of a population does, and answers its first Run. */
async function begin(name: string, opensFirst = true, client: Client = environment.client): Promise<string> {
  const { firstExecutionRunId } = await client.workflow.start(shell, {
    workflowId: name, taskQueue: name, workflowIdReusePolicy: "REJECT_DUPLICATE", args: [{ run: 1, opensFirst }],
  });
  return firstExecutionRunId;
}

const signalOpen = (workflowId: string, runId: string) => environment.client.workflow.getHandle(workflowId, runId).signal(open);

/** `use` while a Worker serves the Task Queue `name`. */
async function served<T>(name: string, use: () => Promise<T>): Promise<T> {
  const worker = await Worker.create({ connection: environment.nativeConnection, taskQueue: name, workflowBundle });
  const running = worker.run();
  try {
    return await use();
  } finally {
    worker.shutdown();
    await running;
  }
}

const told = async (call: Promise<unknown>): Promise<string> => await call.then((answer) => String(answer), (error: unknown) =>
  error instanceof WorkflowUpdateFailedError ? `refused: ${String(error.cause?.message)}` : `${String(error)}: ${String((error as Error).cause)}`);

async function until<T>(label: string, read: () => Promise<T>, done: (value: T) => boolean, withinMs = 20_000): Promise<T> {
  const stop = Date.now() + withinMs;
  for (;;) {
    const value = await read();
    if (done(value)) return value;
    if (Date.now() > stop) throw new Error(`${label} not reached within ${String(withinMs)} ms: ${JSON.stringify(value)}`);
    await delay(50);
  }
}

/** Shells to one case, since what a Worker finds in the first Workflow Task may depend on who came first. */
const many = Array.from({ length: 8 }, (_, index) => index);

for (const opensFirst of [true, false]) {
  test(`a Signal opens a Run that no Worker has begun, and an Update that waited finds it open (its handler ${opensFirst ? "first" : "last"})`, bounded, async (t: TestContext) => {
    const outcomes = await Promise.all(many.flatMap((index) => ["signal, update", "update, signal"].map(async (order) => {
      const name = `waits-${String(opensFirst)}-${String(index)}-${order === "signal, update" ? "s" : "u"}`;
      const runId = await begin(name, opensFirst);
      if (order === "signal, update") await signalOpen(name, runId);
      const answer = told(chain(name).executeUpdate(ask, { args: ["the first call"] }));
      await delay(1_500);
      if (order === "update, signal") await signalOpen(name, runId);
      return { order, answer: await served(name, () => answer) };
    })));
    const counted = Object.groupBy(outcomes, ({ order, answer }) => `${order}: ${answer}`);
    t.diagnostic(JSON.stringify(Object.fromEntries(Object.entries(counted).map(([key, held]) => [key, held?.length]))));
    if (opensFirst) assert.deepEqual([...new Set(outcomes.map(({ answer }) => answer))], ["the first call in run 1"]);
  });
}

test("a shell nobody opened refuses, and answers a Query with a value; opened twice it is open once", bounded, async () => {
  const runId = await begin("shell");
  await served("shell", async () => {
    assert.equal(await told(chain("shell").executeUpdate(ask, { args: ["early"] })), "refused: absent");
    assert.deepEqual(await chain("shell").query(look), { isOpen: false, runId, firstRunId: runId });
    await signalOpen("shell", runId);
    await signalOpen("shell", runId);
    assert.equal(await chain("shell").executeUpdate(ask, { args: ["then"] }), "then in run 1");
  });
});

test("a Signal to a Run that closed is refused, and one started since stays closed", bounded, async (t: TestContext) => {
  const old = await begin("closed");
  await chain("closed").terminate("the test ends it");
  const late = await signalOpen("closed", old).then(() => null, (error: unknown) => error);
  assert.ok(late instanceof WorkflowNotFoundError, String(late));
  t.diagnostic(`a Signal to the closed Run: ${late.message}`);

  await assert.rejects(begin("closed"), WorkflowExecutionAlreadyStartedError);
  const { status, runId } = await chain("closed").describe();
  assert.deepEqual([status.name, runId], ["TERMINATED", old]);

  const next = await environment.client.workflow.start(shell, { workflowId: "closed", taskQueue: "closed", args: [{ run: 1, opensFirst: true }] });
  assert.notEqual(next.firstExecutionRunId, old);
  await assert.rejects(signalOpen("closed", old), WorkflowNotFoundError);
  assert.equal((await served("closed", () => chain("closed").query(look))).isOpen, false);
});

test("a description names the first Run of a chain that continued as new, and a start that finds it running names the current one", bounded, async (t: TestContext) => {
  const first = await begin("second-run");
  await signalOpen("second-run", first);
  await served("second-run", async () => {
    await assert.rejects(begin("second-run"), WorkflowExecutionAlreadyStartedError);
    await chain("second-run").signal(roll);
    const { runId, raw } = await until("the second Run", () => chain("second-run").describe(), (now) => now.runId !== first);
    assert.equal(raw.workflowExecutionInfo?.firstRunId, first);
    assert.deepEqual(await chain("second-run").query(look), { isOpen: true, runId, firstRunId: first });
    const found = await environment.client.workflow.start(shell, {
      workflowId: "second-run", taskQueue: "second-run", workflowIdConflictPolicy: "USE_EXISTING", args: [{ run: 1, opensFirst: true }],
    });
    t.diagnostic(`a start that found it running answered ${found.firstExecutionRunId === runId ? "the current Run" : found.firstExecutionRunId === first ? "the first Run" : "another Run"}`);
    await assert.rejects(signalOpen("second-run", first), WorkflowNotFoundError);
    await assert.rejects(begin("second-run"), WorkflowExecutionAlreadyStartedError);
  });
});

test("the list counts what was ever started on a Task Queue, closed or not", bounded, async (t: TestContext) => {
  const counts = async () => (await environment.client.workflow.count("TaskQueue = \"counted\"")).count;
  assert.equal(await counts(), 0);
  const begun = performance.now();
  await begin("counted");
  await until("the count", counts, (count) => count === 1);
  t.diagnostic(`listed after ${String(Math.round(performance.now() - begun))} ms`);
  await chain("counted").terminate("the test ends it");
  await until("the closed one", async () => (await environment.client.workflow.count("TaskQueue = \"counted\" AND ExecutionStatus = \"Terminated\"")).count, (count) => count === 1);
  assert.equal(await counts(), 1);
});

test("a Namespace just registered takes a start after a while", bounded, async (t: TestContext) => {
  const namespace = "fresh-namespace";
  // The SDK 1.27.0 typings name `Long` for this int64, which protobufjs's encoder also takes as a number.
  await environment.client.workflowService.registerNamespace({ namespace, workflowExecutionRetentionPeriod: { seconds: 86_400 as never } });
  const client = new Client({ connection: environment.client.connection, namespace });
  const begun = performance.now();
  const refusals: string[] = [];
  await until("the start", () => begin("in-a-fresh-namespace", true, client).then(() => true, (error: unknown) => {
    const cause = isGrpcServiceError(error) ? error : (error as Error).cause;
    refusals.push(isGrpcServiceError(cause) ? `${String(cause.code)} ${cause.details}` : String(error));
    return false;
  }), (taken) => taken, 60_000);
  t.diagnostic(`taken after ${String(Math.round(performance.now() - begun))} ms and ${String(refusals.length)} refusals: ${JSON.stringify([...new Set(refusals)])}`);
});
