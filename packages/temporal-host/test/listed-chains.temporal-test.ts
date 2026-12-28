/** What the pinned server's list of Workflows tells of the process chains, which the search for lost instances is built on. */
import assert from "node:assert/strict";
import { setTimeout as delay } from "node:timers/promises";
import { after, before, test } from "node:test";
import { fileURLToPath } from "node:url";

import type { TestWorkflowEnvironment } from "@temporalio/testing";
import { DefaultLogger, Worker, bundleWorkflowCode } from "@temporalio/worker";

import { ProcessClient } from "@bpmn-lean/temporal-host/client";
import { createCachedLocalEnvironment } from "@bpmn-lean/temporal-host/testing";

import { runProcess } from "./fixtures/listed-workflows.ts";

const taskQueue = 'listed "chains"';
let environment: TestWorkflowEnvironment;
let worker: Worker;
let polling: Promise<void>;

before(async () => {
  environment = await createCachedLocalEnvironment({ identity: "listed-chains", downloadDirectory: fileURLToPath(new URL("../../../.cache/temporal-cli/", import.meta.url)), serverArguments: [] });
  worker = await Worker.create({
    connection: environment.nativeConnection, taskQueue,
    workflowBundle: await bundleWorkflowCode({ workflowsPath: fileURLToPath(new URL("fixtures/listed-workflows.ts", import.meta.url)), logger: new DefaultLogger("ERROR") }),
  });
  polling = worker.run();
}, { timeout: 60_000 });

after(async () => {
  worker.shutdown();
  await polling;
  await environment.teardown();
}, { timeout: 60_000 });

test("each chain is listed once by its last Run, with the memo of its start, whether it runs, ended or was ended", { timeout: 40_000 }, async () => {
  const begin = async (workflowId: string, rolls: number, stays: boolean, queue = taskQueue) =>
    await environment.client.workflow.start(runProcess, { workflowId, taskQueue: queue, args: [rolls, stays], memo: { definition: { of: workflowId } } });
  await (await begin("ended", 2, false)).result();
  await begin("rolled", 2, true);
  await (await begin("terminated", 0, true)).terminate("by hand");
  await begin("without a Worker", 0, true, "another queue");
  const processes = new ProcessClient(environment.client, taskQueue);
  const stop = Date.now() + 20_000;
  for (;;) {
    const { chains, next } = await processes.instancesSince(taskQueue, null, null);
    const elsewhere = (await processes.instancesSince("another queue", null, null)).chains.map(({ workflowId }) => workflowId);
    const settled = await Promise.all(chains.map(async ({ workflowId, startedMs }) =>
      (await environment.client.workflow.getHandle(workflowId).describe()).startTime.getTime() === startedMs));
    if (chains.length === 3 && settled.every(Boolean) && elsewhere.length > 0 || Date.now() > stop) {
      assert.deepEqual(chains.map(({ workflowId, memo }) => [workflowId, memo]).sort(), ["ended", "rolled", "terminated"].map((id) => [id, { definition: { of: id } }]));
      assert.deepEqual([next, settled], [null, [true, true, true]]);
      assert.deepEqual(elsewhere, ["without a Worker"]);
      const last = Math.max(...chains.map(({ startedMs }) => startedMs));
      const since = async (ms: number) => (await processes.instancesSince(taskQueue, ms, null)).chains.map(({ workflowId }) => workflowId).sort();
      assert.deepEqual(await since(last), chains.filter(({ startedMs }) => startedMs >= last).map(({ workflowId }) => workflowId).sort());
      assert.deepEqual(await since(last + 60_000), []);
      break;
    }
    await delay(100);
  }
});
