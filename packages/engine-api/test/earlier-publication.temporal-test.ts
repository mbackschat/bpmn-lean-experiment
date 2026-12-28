/**
 * Hosted witness that both observations of a publication, the committed execution and the flow-node occurrences, read a
 * chain of several Runs from revision 0 over a Temporal server, and what they answer once Temporal removed one of its Runs.
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { fileURLToPath } from "node:url";
import { after, before, test, type TestContext } from "node:test";
import { setTimeout as delay } from "node:timers/promises";

import {
  EngineDefinitionStartStatus,
  EnginePublicationStatus,
  completeWork,
  createEngineHostRuntime,
  engineProcessLocatorForCanonicalProcess,
  observeEngineProcessExecution,
  observeEngineProcessFlowNodeOccurrences,
  observeOpenWork,
  setEngineProcessVariables,
  startBpmnDefinitionVersion,
  type EngineHost,
  type EngineHostRuntime,
} from "@bpmn-lean/engine-api";
import { servesEverything } from "@bpmn-lean/engine-api/testing";
import { ProcessClient, setUpEnginePopulation } from "@bpmn-lean/temporal-host/client";
import type { ProcessHost } from "@bpmn-lean/temporal-host/host";
import { chainHistories, createCachedLocalEnvironment } from "@bpmn-lean/temporal-host/testing";
import { createHostWorker } from "@bpmn-lean/temporal-host/worker";

import { cibProfile, deployed, limits, scenarioBytes, sha256 } from "./support.ts";

const taskQueue = `bpmn-lean-engine-api-earlier-${randomUUID()}`;
const processInstanceId = `earlier-${randomUUID()}`;
const locator = engineProcessLocatorForCanonicalProcess(taskQueue, processInstanceId);
const workflowId = decodeURIComponent(locator.slice("bpmn-process:".length));

let environment: Awaited<ReturnType<typeof createCachedLocalEnvironment>>;
let worker: Awaited<ReturnType<typeof createHostWorker>>;
let running: Promise<void>;
const runtimes: EngineHostRuntime[] = [];

/** A deployment's host as another process of it has: it remembers nothing of the chain. */
function engine(): EngineHost {
  const runtime = createEngineHostRuntime({
    address: environment.address, tls: null, namespace: environment.namespace ?? "default", connectTimeoutMs: 10_000,
    served: servesEverything, taskQueue, reportFailure: () => undefined,
  });
  runtimes.push(runtime);
  return runtime.host;
}

/** `host` whose instances continue as new after each input they took: a Run has more than one Event from its beginning. */
const rolling = (host: EngineHost): EngineHost => {
  const { processes } = host;
  const bound: ProcessHost = {
    start: (request) => processes.start({ ...request, config: { ...request.config, historyEventBudget: 1 } }),
    command: (...given) => processes.command(...given), deliver: (...given) => processes.deliver(...given),
    release: (...given) => processes.release(...given), observation: (id) => processes.observation(id),
    hostView: (id) => processes.hostView(id), publication: (...given) => processes.publication(...given),
    describe: (id) => processes.describe(id), failing: (queue) => processes.failing(queue), instancesSince: (...given) => processes.instancesSince(...given), retentionMs: () => processes.retentionMs(),
  };
  return { ...host, processes: bound };
};

before(async () => {
  environment = await createCachedLocalEnvironment({
    identity: "bpmn-lean-engine-api-earlier",
    downloadDirectory: fileURLToPath(new URL("../../../.cache/temporal-cli/", import.meta.url)),
    // The server deletes a Run only once it stored that it handled the Run's close, which it does every 30 seconds
    // otherwise (`transfer_queue_task_executor_base.go:253-259`, Server 1.31.2).
    serverArguments: ["--dynamic-config-value", 'history.transferProcessorUpdateAckInterval="1s"'],
  });
  worker = await createHostWorker({ connection: environment.nativeConnection, taskQueue, scriptTimeoutMs: 1_000, effects: [] });
  running = worker.run();
  await setUpEnginePopulation(environment.client, taskQueue);
});

after(async () => {
  for (const runtime of runtimes) await runtime.close();
  worker.shutdown();
  await running;
  await environment.teardown();
});

/** Asks until the answer is no longer that an earlier Run is being read, for 20 seconds at most. */
async function read<A extends { readonly status: EnginePublicationStatus; readonly paused?: true }>(ask: () => Promise<A>): Promise<A> {
  for (const stop = Date.now() + 20_000; ;) {
    const answer = await ask();
    if (answer.status !== EnginePublicationStatus.Unavailable || answer.paused === true || Date.now() > stop) return answer;
    await delay(50);
  }
}

/** Asks new hosts until the server has removed the Run, which it does some time after it was told to. */
async function untilNoPage<A extends { readonly status: EnginePublicationStatus; readonly paused?: true }>(ask: () => Promise<A>): Promise<A> {
  for (const stop = Date.now() + 30_000; ;) {
    const answer = await ask();
    if (answer.paused === true || Date.now() > stop) return answer;
    await delay(200);
  }
}

test("both observations read a chain of several Runs from revision 0, and a removed Run is no page and no answer for later ones", async (context: TestContext) => {
  const host = rolling(engine());
  const bytes = await scenarioBytes("user-task-preserved-notation/process.bpmn");
  const started = await startBpmnDefinitionVersion(await deployed({
    host, bytes, sourceId: "approval", expectedSha256: await sha256(bytes), profile: await cibProfile(),
    expectedProcessId: "Process_SequentialUserTask", version: 1, processInstanceId, initialVariables: [], limits,
  }));
  if (started.status !== EngineDefinitionStartStatus.Started) return assert.fail(JSON.stringify(started));
  for (const value of ["first", "second"]) {
    await setEngineProcessVariables({ host, locator, hostingProcessInstanceId: processInstanceId, commandId: value,
      subject: { processInstanceId }, values: [{ name: "note", value: { kind: "string", value } }] }, Infinity);
  }
  const open = await observeOpenWork({ host, locator, hostingProcessInstanceId: processInstanceId });
  if (!("openUserTasks" in open)) return assert.fail(open.status);
  await completeWork({ host, locator, hostingProcessInstanceId: processInstanceId,
    completion: { commandId: "complete", taskId: open.openUserTasks[0]!.id, values: [] } }, Infinity);
  const runs = (await chainHistories(environment.client, workflowId)).toReversed();
  // Four, unless an input comes so soon after another that the same Run takes both.
  assert.ok(runs.length >= 3, `${String(runs.length)} Runs`);

  const request = { locator, definition: started.definition, processInstanceId };
  const reader = engine();
  const heads = new Set<number>();
  const commands: Record<string, readonly string[]> = {};
  /** Where the first Run ends, and the first command after it. */
  let firstEnd = 0;
  let afterFirst: string | undefined;
  for (const [family, observe] of [["execution", observeEngineProcessExecution], ["occurrences", observeEngineProcessFlowNodeOccurrences]] as const) {
    const told: string[] = [];
    let afterRevision = 0;
    for (let head = 1; afterRevision < head;) {
      const page = await read(async () => await observe({ ...request, host: reader, afterRevision }));
      if (page.status !== EnginePublicationStatus.Available) return assert.fail(`${family} after ${String(afterRevision)}: ${JSON.stringify(page)}`);
      assert.equal(page.batches[0]?.fromRevision, afterRevision);
      if (afterRevision === 0) firstEnd = page.batches.at(-1)!.throughRevision;
      else if (afterRevision === firstEnd) afterFirst = page.batches[0]!.commandId;
      told.push(...page.batches.map(({ commandId }) => commandId));
      afterRevision = page.batches.at(-1)!.throughRevision;
      head = page.headRevision;
      heads.add(head);
    }
    commands[family] = told;
  }
  assert.deepEqual(commands["execution"]?.slice(1), ["first", "second", "complete"], "after the start");
  assert.deepEqual(commands["occurrences"], commands["execution"]);
  assert.equal(heads.size, 1, "every page names the chain's head");

  // Whether Queries that come together share a replay: the closed Run is not kept, so each other one replays it.
  const runId = (await environment.client.workflow.getHandle(workflowId).describe()).raw.workflowExecutionInfo?.firstRunId ?? "";
  const queried = async (count: number): Promise<string> => {
    const from = performance.now();
    const each = await Promise.all(Array.from({ length: count }, async () => {
      await environment.client.workflow.getHandle(workflowId, runId).query("publication", 0, 100);
      return (performance.now() - from).toFixed(1);
    }));
    return `${String(count)} together: ${each.join(", ")} ms`;
  };
  context.diagnostic(`MEASURE queries of one closed Run, ${[await queried(1), await queried(1), await queried(2), await queried(2), await queried(5)].join("; ")}`);

  await environment.client.workflowService.deleteWorkflowExecution({
    namespace: environment.namespace ?? "default", workflowExecution: { workflowId, runId } });
  const removed = await untilNoPage(() => observeEngineProcessExecution({ ...request, host: engine(), afterRevision: 0 }));
  assert.deepEqual(removed, { status: EnginePublicationStatus.Unavailable, paused: true }, "it is looked for again before it counts as gone");
  const another = engine();
  const later = await read(() => observeEngineProcessExecution({ ...request, host: another, afterRevision: firstEnd }));
  assert.equal(later.status === EnginePublicationStatus.Available ? later.batches[0]?.commandId : later.status, afterFirst);
  /** What a client tells that counts a Run as gone at its second look, however soon that is. */
  const goneFor = async (client: typeof environment.client) => {
    const hasty = new ProcessClient(client, taskQueue, { secondLookMs: 0, goneEarlyMs: 0 });
    assert.deepEqual(await hasty.publication(workflowId, 0), { kind: "pending", paused: true });
    return await hasty.publication(workflowId, 0);
  };
  const gap = { kind: "gap", retainedAfterRevision: firstEnd, headRevision: [...heads][0] };
  // The Run closed seconds ago and somebody deleted it, long before the server would have by itself: that is early.
  assert.ok((await new ProcessClient(environment.client, taskQueue).retentionMs())! >= 3_600_000, "the server tells how long it keeps a Run");
  assert.deepEqual(await goneFor(environment.client), { ...gap, early: true });
  // No Namespace keeps a Run so shortly that a test could wait for it, so only the period is told otherwise here.
  const service = Object.create(environment.client.workflowService, { describeNamespace: {
    value: async () => ({ config: { workflowExecutionRetentionTtl: { seconds: { toNumber: () => 0 } } } }) } });
  const passed = Object.create(environment.client, { workflowService: { value: service } }) as typeof environment.client;
  assert.deepEqual(await goneFor(passed), { ...gap, early: false });
});
