/** What the pinned server's list of Workflows tells of the process chains, which the search for lost instances is built on. */
import assert from "node:assert/strict";
import { setTimeout as delay } from "node:timers/promises";
import { after, before, test } from "node:test";
import { fileURLToPath } from "node:url";

import type { TestWorkflowEnvironment } from "@temporalio/testing";
import { DefaultLogger, Worker, bundleWorkflowCode } from "@temporalio/worker";

import { ProcessClient, setUpEnginePopulation } from "@bpmn-lean/temporal-host/client";
import type { ListedChain, ListedChains } from "@bpmn-lean/temporal-host/host";
import { createCachedLocalEnvironment } from "@bpmn-lean/temporal-host/testing";

import { runProcess } from "./fixtures/listed-workflows.ts";

/** The names whose chains are listed: one the server compares as it is, and those with what it changes in a question. */
const taskQueues = { "a plain name": "listed-chains", "a name with quotes": 'listed "chains"', "a name with a backslash and a question mark": "listed \\ chains?", "a name between apostrophes": "'listed chains'" };
let environment: TestWorkflowEnvironment;
let workers: readonly Worker[];
let polling: Promise<unknown>;

before(async () => {
  environment = await createCachedLocalEnvironment({ identity: "listed-chains", downloadDirectory: fileURLToPath(new URL("../../../.cache/temporal-cli/", import.meta.url)), serverArguments: [] });
  const workflowBundle = await bundleWorkflowCode({ workflowsPath: fileURLToPath(new URL("fixtures/listed-workflows.ts", import.meta.url)), logger: new DefaultLogger("ERROR") });
  workers = await Promise.all(Object.values(taskQueues).map((taskQueue) => Worker.create({ connection: environment.nativeConnection, taskQueue, workflowBundle })));
  polling = Promise.all(workers.map((worker) => worker.run()));
}, { timeout: 60_000 });

after(async () => {
  for (const worker of workers) worker.shutdown();
  await polling;
  await environment.teardown();
}, { timeout: 60_000 });

for (const [name, taskQueue] of Object.entries(taskQueues)) {
  test(`on ${name} each chain is listed once by its last Run, with the memo of its start, whether it runs, ended or was ended`, { timeout: 40_000 }, async () => {
    // The other queue differs in its last character alone, so a question that cannot name either lists the chains of both.
    const other = `${taskQueue}2`;
    const begin = async (kind: string, rolls: number, stays: boolean, queue = taskQueue) => {
      const workflowId = `${kind} on ${queue}`;
      return await environment.client.workflow.start(runProcess, { workflowId, taskQueue: queue, args: [rolls, stays], memo: { definition: { of: workflowId } } });
    };
    await (await begin("ended", 2, false)).result();
    const rolled = await begin("rolled", 2, true);
    await (await begin("terminated", 0, true)).terminate("by hand");
    await begin("without a Worker", 0, true, other);
    const processes = new ProcessClient(environment.client, taskQueue);
    const listed = async (queue: string, sinceMs: number | null) => {
      const chains: ListedChain[] = [];
      let page: string | null = null;
      do {
        const answer: ListedChains = await processes.instancesSince(queue, sinceMs, page);
        chains.push(...answer.chains);
        page = answer.next;
      } while (page !== null);
      return chains;
    };
    const stop = Date.now() + 20_000;
    // A Run that still goes on begins its next one later than all that was listed, and a further look would find it as new.
    while (await rollsLeft(environment, rolled.workflowId) !== 0) {
      assert.ok(Date.now() < stop, "the chain never came to its last Run");
      await delay(20);
    }
    for (;;) {
      const chains = await listed(taskQueue, null);
      const elsewhere = (await listed(other, null)).map(({ workflowId }) => workflowId);
      const settled = await Promise.all(chains.map(async ({ workflowId, startedMs }) =>
        (await environment.client.workflow.getHandle(workflowId).describe()).startTime.getTime() === startedMs));
      const { chains: running } = await processes.instancesSince(taskQueue, null, null, true);
      if (chains.length === 3 && running.length === 1 && settled.every(Boolean) && elsewhere.length > 0 || Date.now() > stop) {
        assert.deepEqual(chains.map(({ workflowId, memo }) => [workflowId, memo]).sort(),
          ["ended", "rolled", "terminated"].map((kind) => `${kind} on ${taskQueue}`).map((id) => [id, { definition: { of: id } }]));
        assert.deepEqual(settled, [true, true, true]);
        assert.deepEqual(elsewhere, [`without a Worker on ${other}`]);
        const last = Math.max(...chains.map(({ startedMs }) => startedMs));
        const since = async (ms: number) => (await listed(taskQueue, ms)).map(({ workflowId }) => workflowId).sort();
        assert.deepEqual(await since(last), chains.filter(({ startedMs }) => startedMs >= last).map(({ workflowId }) => workflowId).sort());
        assert.deepEqual(await since(last + 60_000), []);
        assert.deepEqual(running.map(({ workflowId }) => workflowId), [`rolled on ${taskQueue}`]);
        const endedSince = async (ms: number) => (await processes.endedSince(taskQueue, ms, null)).chains.map(({ workflowId }) => workflowId).sort();
        assert.deepEqual(await endedSince(0), [`ended on ${taskQueue}`, `terminated on ${taskQueue}`], "neither the one that runs nor a Run that went on");
        const closedMs = (await environment.client.workflow.getHandle(`terminated on ${taskQueue}`).describe()).closeTime!.getTime();
        assert.deepEqual(await endedSince(closedMs), [`terminated on ${taskQueue}`]);
        assert.deepEqual(await endedSince(closedMs + 60_000), []);
        break;
      }
      await delay(100);
    }
    await assert.rejects(setUpEnginePopulation(environment.client, taskQueue), /not free for a new population: Temporal holds Workflows/u);
  });
}

/** How often the chain at `workflowId` still goes on, by the arguments its newest Run began with. */
async function rollsLeft({ client }: TestWorkflowEnvironment, workflowId: string): Promise<unknown> {
  const { events } = await client.workflow.getHandle(workflowId).fetchHistory();
  const rolls = events?.[0]?.workflowExecutionStartedEventAttributes?.input?.payloads?.[0]?.data;
  assert.ok(rolls, "a Run begins with its arguments");
  return JSON.parse(Buffer.from(rolls).toString("utf8"));
}
