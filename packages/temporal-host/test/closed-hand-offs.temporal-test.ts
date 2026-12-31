/**
 * What a closed instance still owes of the Signals it threw, on the pinned server: read from its history where no Worker can
 * replay it, and nothing once the ingress said that it dealt with them.
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { after, before, test } from "node:test";
import { fileURLToPath } from "node:url";

import { Client, QueryNotRegisteredError, WorkflowNotFoundError } from "@temporalio/client";
import { MockActivityEnvironment, type TestWorkflowEnvironment } from "@temporalio/testing";
import { Worker } from "@temporalio/worker";

import { ProcessClient, Scheduling } from "@bpmn-lean/temporal-host/client";
import { createCachedLocalEnvironment } from "@bpmn-lean/temporal-host/testing";
import { createHostActivities, loadWorkflowBundle } from "@bpmn-lean/temporal-host/worker";

import { instanceId } from "./fixtures/capacity-journey.ts";
import * as closing from "./fixtures/closed-receiver.ts";

const { EngineWorker } = await import(new URL("../dist/engine-worker.js", import.meta.url).href) as typeof import("../src/engine-worker.ts");
const { waitingQueue } = await import(new URL("../dist/handler-queue.js", import.meta.url).href) as typeof import("../src/handler-queue.ts");
const { createPopulationActivities } = await import(new URL("../dist/population-activities.js", import.meta.url).href) as typeof import("../src/population-activities.ts");
const { settledRecordWorkflowId } = await import(new URL("../dist/population-address.js", import.meta.url).href) as typeof import("../src/population-address.ts");

let environment: TestWorkflowEnvironment;

before(async () => {
  environment = await createCachedLocalEnvironment({ identity: "closed-hand-offs",
    downloadDirectory: fileURLToPath(new URL("../../../.cache/temporal-cli/", import.meta.url)) });
}, { timeout: 60_000 });
after(async () => { await environment.teardown(); }, { timeout: 60_000 });

/** The time the ingress gives an attempt; the mock's own is a second, which a slow runner may need for one Query. */
const startToCloseTimeoutMs = 60_000;
const workflowId = (label: string): string => `closed-hand-offs-${label}-${randomUUID()}`;
const withoutEffects = () => createHostActivities({ effects: async () => { throw new Error("no effect runs"); }, scriptTimeoutMs: 1_000 });
/** The host's Workflows and `activities` on `queue` and on the queue of those that wait for the ingress, for as long as some work runs. */
const workerOf = async (queue: string, activities: object = withoutEffects()): Promise<Pick<Worker, "runUntil">> => {
  const [engine, waiting] = await Promise.all([
    EngineWorker.create({ connection: environment.nativeConnection, taskQueue: queue, workflowBundle: await loadWorkflowBundle(), activities }),
    Worker.create({ connection: environment.nativeConnection, taskQueue: waitingQueue(queue), activities }),
  ]);
  return { runUntil: <T>(work: Promise<T> | (() => Promise<T>)): Promise<T> => waiting.runUntil(() => engine.runUntil(work)) };
};
/** A Worker of `queue` that can read no payload, so every activation of a chain fails, a Query's replay included. */
const brokenWorkerOf = async (queue: string): Promise<Worker> => Worker.create({
  connection: environment.nativeConnection, taskQueue: queue, workflowBundle: await loadWorkflowBundle(),
  dataConverter: { payloadCodecs: [{ encode: async (payloads) => payloads, decode: async () => { throw new Error("no payload can be read"); } }] },
});

// The server gives a history from its end by a call of its own, here over a Worker's connection as the Activity makes it.
test("the Signals of a terminated chain whose replay fails are read from the offer its last Run made of them", async () => {
  const queue = `closed-hand-offs-offered-${randomUUID()}`;
  // Its own, so that the chain's keeps the broken Worker: with none there a Query fails only after 29 s (2026-12-31).
  const recordQueue = `${queue}-record`;
  const id = workflowId("offered");
  const activities = { ...withoutEffects(),
    registerPopulation: async () => ({ kind: "current" }), offerEmit: async () => ({ kind: "accepted" }) };
  const worker = await workerOf(queue, activities);
  const processes = new ProcessClient(environment.client, queue);
  const workersClient = new Client({ connection: environment.nativeConnection, namespace: environment.client.options.namespace });
  const population = createPopulationActivities();
  const owed = (revision: number) => new MockActivityEnvironment({ startToCloseTimeoutMs }, { client: workersClient }).run(population.readPopulationIntents, { workflowId: id, revision });
  const { revision, held } = await worker.runUntil(async () => {
    assert.equal((await processes.start({ workflowId: id, program: closing.receiver, config: { scheduling: Scheduling.Durable, historyEventBudget: null },
      population: { population: "nobody", deploymentId: 1 }, start: { kind: "start", commandId: "start", instanceId, variables: [] } })).outcome, "committed");
    const { outcome, revision } = await processes.deliver(id, { kind: "deliver", commandId: "deliver-first",
      occurrence: { processInstanceId: instanceId, elementId: "First", activation: 1 },
      trigger: { kind: "message", channel: { kind: "directMessage", messageId: "N" } } });
    if (outcome !== "committed" || revision === null) throw new Error(outcome);
    return { revision, held: await owed(revision) };
  });
  assert.equal(held?.intents.length, 1);
  await environment.client.workflow.getHandle(id).terminate("its Worker cannot run it");
  await (await brokenWorkerOf(queue)).runUntil(async () => {
    await assert.rejects(processes.hostView(id), QueryNotRegisteredError);
    assert.deepEqual(await owed(revision), held);
    // The server refuses the settlement of a closed chain, so a record keeps it, one however often the Activity is repeated.
    const { firstRunId } = (await environment.client.workflow.getHandle(id).describe()).raw.workflowExecutionInfo ?? {};
    assert.ok(firstRunId, "the server names the chain's first Run");
    for (const attempt of [1, 2]) {
      await new MockActivityEnvironment({ taskQueue: recordQueue, attempt }, { client: workersClient }).run(population.settlePopulationEmit, { workflowId: id, revision });
    }
    const record = environment.client.workflow.getHandle(settledRecordWorkflowId(id, firstRunId, revision));
    assert.equal((await record.describe()).status.name, "RUNNING");
    assert.equal(await owed(revision), null, "settled before any Worker served the record");
    await (await workerOf(recordQueue)).runUntil(() => record.result());
    assert.equal((await record.describe()).status.name, "COMPLETED");
    assert.equal(await owed(revision), null, "settled");
  });
});

// The server takes a Signal without a Worker, so the ingress goes on, and no handler ever runs for one that a chain got last.
test("a chain that was told that its Signals are settled and closed before it took a Workflow Task owes none", async () => {
  const queue = `closed-hand-offs-unheard-${randomUUID()}`;
  const id = workflowId("unheard");
  const activities = { ...withoutEffects(),
    registerPopulation: async () => ({ kind: "current" }), offerEmit: async () => ({ kind: "accepted" }) };
  const processes = new ProcessClient(environment.client, queue);
  const population = createPopulationActivities();
  const workersClient = new Client({ connection: environment.nativeConnection, namespace: environment.client.options.namespace });
  const inActivity = () => new MockActivityEnvironment({ taskQueue: queue, startToCloseTimeoutMs }, { client: workersClient });
  const revision = await (await workerOf(queue, activities)).runUntil(async () => {
    assert.equal((await processes.start({ workflowId: id, program: closing.receiver, config: { scheduling: Scheduling.Durable, historyEventBudget: null },
      population: { population: "nobody", deploymentId: 1 }, start: { kind: "start", commandId: "start", instanceId, variables: [] } })).outcome, "committed");
    const { revision } = await processes.deliver(id, { kind: "deliver", commandId: "deliver-first",
      occurrence: { processInstanceId: instanceId, elementId: "First", activation: 1 },
      trigger: { kind: "message", channel: { kind: "directMessage", messageId: "N" } } });
    if (revision === null) throw new Error("the delivery committed nothing");
    assert.equal((await inActivity().run(population.readPopulationIntents, { workflowId: id, revision }))?.intents.length, 1);
    return revision;
  });
  await inActivity().run(population.settlePopulationEmit, { workflowId: id, revision });
  const chain = environment.client.workflow.getHandle(id);
  await chain.terminate("before a Worker took it");
  const { firstRunId } = (await chain.describe()).raw.workflowExecutionInfo ?? {};
  assert.ok(firstRunId, "the server names the chain's first Run");
  await assert.rejects(environment.client.workflow.getHandle(settledRecordWorkflowId(id, firstRunId, revision)).describe(), WorkflowNotFoundError, "no record was needed");
  for (const serving of [() => workerOf(queue, activities), () => brokenWorkerOf(queue)]) {
    await (await serving()).runUntil(async () => {
      assert.equal(await inActivity().run(population.readPopulationIntents, { workflowId: id, revision }), null);
    });
  }
});
