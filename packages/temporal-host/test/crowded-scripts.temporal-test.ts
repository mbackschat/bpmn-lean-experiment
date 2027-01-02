/**
 * More Scripts at once than an engine's Worker has places for its Activities, run in hosted CI only: they wait at Temporal for a
 * process and hold up neither the engine nor each other. What each part of the queue is for, `worker-parts.test.ts` and
 * `effect-routing.test.ts` hold without a server.
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { fileURLToPath } from "node:url";
import { after, before, test } from "node:test";

import type { TestWorkflowEnvironment } from "@temporalio/testing";

import { ProcessClient, ResultKind, Scheduling, type HostConfig, type JsonValue } from "@bpmn-lean/temporal-host/client";
import { createCachedLocalEnvironment } from "@bpmn-lean/temporal-host/testing";
import { createHostWorker, type HostWorker } from "@bpmn-lean/temporal-host/worker";

import { createdPopulation } from "./fixtures/created-population.ts";
import { until } from "./fixtures/live-instance.ts";
import { Order, orderInstances, orderProgram } from "./fixtures/order-burst.ts";
import { flows, model } from "./fixtures/service-tasks.ts";

const { PendingStand } = await import(new URL("../dist/untaken-steps.js", import.meta.url).href) as typeof import("../src/untaken-steps.ts");
const { scriptProcessLimits } = await import(new URL("../dist/script-processes.js", import.meta.url).href) as typeof import("../src/script-processes.ts");

const config: HostConfig = { scheduling: Scheduling.Durable, historyEventBudget: null };
let environment: TestWorkflowEnvironment;

before(async () => {
  environment = await createCachedLocalEnvironment({ identity: "crowded-scripts",
    downloadDirectory: fileURLToPath(new URL("../../../.cache/temporal-cli/", import.meta.url)) });
}, { timeout: 60_000 });
after(async () => { await environment.teardown(); }, { timeout: 60_000 });

const serve = async (taskQueue: string, scriptTimeoutMs: number): Promise<{ readonly worker: HostWorker; readonly over: Promise<void> }> => {
  const worker = await createHostWorker({ connection: environment.nativeConnection, taskQueue, scriptTimeoutMs, effects: [] });
  return { worker, over: worker.run() };
};
/** Scripts one after the other. */
const scripts = (...sources: readonly string[]): Promise<JsonValue> => model(
  ...sources.map((source, index) => `<bpmn:scriptTask id="S${String(index)}" scriptFormat="javascript"><bpmn:script><![CDATA[${source}]]></bpmn:script></bpmn:scriptTask>`),
  flows(["Start", "S0"], ...sources.slice(1).map((_, index) => [`S${String(index)}`, `S${String(index + 1)}`] as const), [`S${String(sources.length - 1)}`, "End"]));
/** Holds its process without using a processor. */
const holds = (ms: number): string => `Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, ${String(ms)}); 1`;

/** With what the Worker has under way, more than the 100 places a Worker has by default. */
const waitingScripts = 120;

test("Scripts that wait for a process hold up no deployment and no start, and a Worker that ends meanwhile costs them no attempt", { timeout: 150_000 }, async (t) => {
  const queue = `crowded-scripts-${randomUUID()}`;
  const client = new ProcessClient(environment.client, queue);
  const starting = async (program: JsonValue): Promise<string> => {
    const id = `${queue}-${randomUUID()}`;
    const { outcome } = await client.start({ workflowId: id, program, config, start: { kind: "start", commandId: "start", instanceId: "I", variables: [] } });
    assert.equal(outcome, "committed");
    return id;
  };
  const pending = async (id: string) => (await client.describe(id))?.pending ?? [];
  const [long, short] = [await scripts(holds(45_000)), await scripts("1")];
  const first = await serve(queue, 50_000);
  let crowd: readonly string[] = [];
  let shutMs = 0;
  try {
    const population = await createdPopulation(environment.client, queue, `crowded-scripts-${randomUUID()}`, config);
    const holding = await Promise.all(Array.from({ length: scriptProcessLimits.places }, () => starting(long)));
    for (const id of holding) await until("a Script that keeps its process", () => pending(id), (steps) => steps[0]?.stand === PendingStand.Taken);
    crowd = await Promise.all(Array.from({ length: waitingScripts }, () => starting(short)));
    const begun = performance.now();
    const program = await orderProgram(Order.Recalled);
    const deployed = await population.registerDeployment({ deploymentRequestId: "orders", label: null, digest: "orders", program });
    assert.ok("deploymentId" in deployed, JSON.stringify(deployed));
    const deployedMs = performance.now() - begun;
    const { start } = orderInstances(0, 1)[0]!;
    const started = await client.start({ workflowId: `${queue}-order`, program, config, population: { population: population.population, deploymentId: deployed.deploymentId }, start });
    assert.equal(started.outcome, "committed");
    const startedMs = performance.now() - begun - deployedMs;
    t.diagnostic(`beside ${String(waitingScripts)} waiting Scripts a deployment took ${String(Math.round(deployedMs))} ms and a start ${String(Math.round(startedMs))} ms`);
    const stands = await Promise.all(crowd.map(async (id) => (await pending(id)).map(({ stand, attempt }) => ({ stand, attempt }))));
    assert.deepEqual(stands, crowd.map(() => [{ stand: PendingStand.Waiting, attempt: 1 }]), "every one of them still waited, and none had tried in vain");
  } finally {
    const begun = performance.now();
    first.worker.shutdown();
    await first.over;
    shutMs = performance.now() - begun;
  }
  // The Scripts that keep a process fail at this one's limit and leave their places.
  const second = await serve(queue, 1_000);
  try {
    const begun = performance.now();
    for (const { kind } of await Promise.all(crowd.map((id) => client.result(id)))) assert.equal(kind, ResultKind.Ended);
    t.diagnostic(`the Worker stopped in ${String(Math.round(shutMs))} ms, and the next one evaluated the ${String(waitingScripts)} Scripts within ${String(Math.round(performance.now() - begun))} ms`);
    const attempts = (await Promise.all(crowd.map(async (id) => (await environment.client.workflow.getHandle(id).fetchHistory()).events ?? []))).flat()
      .flatMap(({ activityTaskStartedEventAttributes: began }) => began == null ? [] : [began.attempt]);
    assert.deepEqual(attempts, crowd.map(() => 1));
  } finally {
    second.worker.shutdown();
    await second.over;
  }
});

// Numbers to compare two versions of the host by, and no limit: a queue of their own may cost small Scripts time.
test("small Scripts, one after the other and many at once, are evaluated, and the output tells how long they took", { timeout: 100_000 }, async (t) => {
  const queue = `small-scripts-${randomUUID()}`;
  const client = new ProcessClient(environment.client, queue);
  const { worker, over } = await serve(queue, 1_000);
  const run = async (program: JsonValue): Promise<void> => {
    const id = `${queue}-${randomUUID()}`;
    await client.start({ workflowId: id, program, config, start: { kind: "start", commandId: "start", instanceId: "I", variables: [] } });
    assert.equal((await client.result(id)).kind, ResultKind.Ended);
  };
  const [inOne, single] = [await scripts(...Array.from({ length: 40 }, () => "1")), await scripts("1")];
  try {
    await run(single);
    for (const [label, work] of [
      ["40 one after the other in one instance", () => run(inOne)],
      ["200 at once, one in each instance, the starts included", () => Promise.all(Array.from({ length: 200 }, () => run(single)))],
    ] as const) {
      const begun = performance.now();
      await work();
      t.diagnostic(`small Scripts, ${label}: ${String(Math.round(performance.now() - begun))} ms`);
    }
  } finally {
    worker.shutdown();
    await over;
  }
});
