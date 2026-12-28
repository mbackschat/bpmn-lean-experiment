/**
 * An instance whose step fails again and again, on the pinned server: the server marks it, its list finds it by the mark, and
 * the mark goes with the first success. A step that only waits for a Worker carries none.
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { fileURLToPath } from "node:url";
import { after, before, test } from "node:test";

import type { TestWorkflowEnvironment } from "@temporalio/testing";
import { DefaultLogger, bundleWorkflowCode } from "@temporalio/worker";

import { ProcessClient, Scheduling } from "@bpmn-lean/temporal-host/client";
import { loadWorkflowBundle } from "@bpmn-lean/temporal-host/worker";
import { FailingReason } from "@bpmn-lean/temporal-host/host";
import { createCachedLocalEnvironment } from "@bpmn-lean/temporal-host/testing";

import { instanceId } from "../fixtures/capacity-journey.ts";
import { hasUserTask, servedBy, until } from "../fixtures/live-instance.ts";
import { flows, model, timer, user } from "../fixtures/service-tasks.ts";

const { EngineWorker } = await import(new URL("../../dist/engine-worker.js", import.meta.url).href) as typeof import("../../src/engine-worker.ts");
const { RunKind, workflowType } = await import(new URL("../../dist/host-contract.js", import.meta.url).href) as typeof import("../../src/host-contract.ts");

let environment: TestWorkflowEnvironment;

before(async () => {
  environment = await createCachedLocalEnvironment({ identity: "failing-chains",
    downloadDirectory: fileURLToPath(new URL("../../../../.cache/temporal-cli/", import.meta.url)) });
}, { timeout: 60_000 });
after(async () => { await environment.teardown(); }, { timeout: 60_000 });

/** `until` for what takes the server its own pauses, which it adds to the time limit of an attempt from the fourth on. */
async function inTime<T>(label: string, read: () => Promise<T>, done: (value: T) => boolean): Promise<T> {
  for (let left = 3; ; left -= 1) {
    try {
      return await until(label, read, done);
    } catch (error) {
      if (left === 0) throw error;
    }
  }
}

test("failing chains: a step that five attempts fail is marked, listed and forgotten again, and one without a Worker is not", { timeout: 170_000 }, async (context) => {
  const queue = `failing-${randomUUID()}`;
  // The fixture's Workflows cannot replay an instance of such a name.
  const id = `failing-silent-${randomUUID()}`;
  const processes = new ProcessClient(environment.client, queue);
  const failing = async () => (await processes.describe(id))!.failing;
  const program = await model(`<bpmn:intermediateCatchEvent id="Tick">${timer("PT3S")}</bpmn:intermediateCatchEvent>`, user("U"),
    flows(["Start", "Tick"], ["Tick", "U"], ["U", "End"]));
  const began = Date.now();
  await servedBy(environment.nativeConnection, queue, [], async () => {
    // The engine's own start gives an attempt `instanceTaskTimeout`, five of which are too long for a test.
    await environment.client.workflow.start(workflowType, { taskQueue: queue, workflowId: id, workflowTaskTimeout: "1s", args: [{
      kind: RunKind.Start, program, config: { scheduling: Scheduling.Durable, historyEventBudget: null }, population: null,
      start: { kind: "start", commandId: "start", instanceId, variables: [] },
    }] });
    await until("the Timer", () => processes.hostView(id), (snapshot) => snapshot.view?.openWaits.some((wait) => wait.id.elementId === "Tick") ?? false);
  });
  await new Promise((resolve) => setTimeout(resolve, 6_000));
  assert.equal(await failing(), null, "the Timer has fired, and no Worker is there");
  assert.deepEqual(await processes.failing(queue), { chains: [], more: false, population: { parts: [], more: false } });

  const other = await EngineWorker.create({ connection: environment.nativeConnection, taskQueue: queue, workflowBundle: await bundleWorkflowCode({
    workflowsPath: fileURLToPath(new URL("../fixtures/unreplayable-workflows.ts", import.meta.url)), logger: new DefaultLogger("ERROR") }) });
  const over = other.run();
  try {
    assert.equal(await inTime("the mark", failing, (reason) => reason !== null), FailingReason.OtherRelease);
    context.diagnostic(`marked ${String(Math.round((Date.now() - began) / 1_000))} s after the start`);
    const { chains, more } = await inTime("the list", () => processes.failing(queue), (told) => told.chains.length > 0);
    assert.deepEqual([chains.map(({ workflowId, reason }) => [workflowId, reason]), more], [[[id, FailingReason.OtherRelease]], false]);
    // The server runs on this computer, by the same clock.
    const since = chains[0]!.sinceMs;
    assert.ok(since !== null && since >= began + 3_000 && since <= began + 20_000, "since the Timer fired, not since the last attempt");
    assert.deepEqual(await processes.failing(`${queue}-other`), { chains: [], more: false, population: { parts: [], more: false } }, "another engine on the same server is not told of it");
  } finally {
    other.shutdown();
    await over;
  }

  await servedBy(environment.nativeConnection, queue, [], async () => {
    await inTime("the step after the repair", async () => (await failing()) === null, Boolean);
    await until("the User Task", () => processes.hostView(id), hasUserTask("U"));
    await inTime("the empty list", async () => (await processes.failing(queue)).chains.length, (count) => count === 0);
  });
});

test("a Worker that needs longer than ten seconds for a Workflow Task completes it at the first attempt", { timeout: 60_000 }, async () => {
  const queue = `slow-${randomUUID()}`;
  const id = `slow-${randomUUID()}`;
  const processes = new ProcessClient(environment.client, queue);
  const program = await model(user("U"), flows(["Start", "U"], ["U", "End"]));
  // A long replay in small: reading the first Task's input takes 11 s, past Temporal's own 10 s for a Task.
  let slow = true;
  const worker = await EngineWorker.create({ connection: environment.nativeConnection, taskQueue: queue, workflowBundle: await loadWorkflowBundle(),
    dataConverter: { payloadCodecs: [{
      encode: async (payloads) => payloads,
      decode: async (payloads) => {
        if (slow) {
          slow = false;
          await new Promise((resolve) => setTimeout(resolve, 11_000));
        }
        return payloads;
      },
    }] } });
  const over = worker.run();
  try {
    const { outcome } = await processes.start({ workflowId: id, program, config: { scheduling: Scheduling.Durable, historyEventBudget: null },
      start: { kind: "start", commandId: "start", instanceId, variables: [] } });
    assert.equal(outcome, "committed");
  } finally {
    worker.shutdown();
    await over;
  }
  const { events } = await environment.client.workflow.getHandle(id).fetchHistory();
  assert.equal(slow, false);
  assert.deepEqual((events ?? []).flatMap((event) => event.workflowTaskTimedOutEventAttributes == null ? [] : [Number(event.eventId)]), []);
});
