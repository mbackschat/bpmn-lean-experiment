/**
 * Many answers that reach an instance in one Workflow Task, on the pinned server: each is applied in an entry of its own into the
 * Workflow's code, live and at a replay, so together they may take longer than the SDK gives one entry. The entries are counted,
 * since the time they take is the machine's.
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { fileURLToPath } from "node:url";
import { after, before, test } from "node:test";

import type { TestWorkflowEnvironment } from "@temporalio/testing";
import { Worker } from "@temporalio/worker";

import { ProcessClient, ResultKind, Scheduling } from "@bpmn-lean/temporal-host/client";
import { chainHistories, createCachedLocalEnvironment } from "@bpmn-lean/temporal-host/testing";
import { EffectResultKind, createHostActivities } from "@bpmn-lean/temporal-host/worker";

import { completeTask, instanceId } from "./fixtures/capacity-journey.ts";
import { probe, servedBy, until } from "./fixtures/live-instance.ts";
import { flows, model, service, user } from "./fixtures/service-tasks.ts";
import { activationsOf } from "./fixtures/workflow-entries.ts";

const { handlerQueue } = await import(new URL("../dist/handler-queue.js", import.meta.url).href) as typeof import("../src/handler-queue.ts");

let environment: TestWorkflowEnvironment;
before(async () => {
  environment = await createCachedLocalEnvironment({ identity: "arrival-entries",
    downloadDirectory: fileURLToPath(new URL("../../../.cache/temporal-cli/", import.meta.url)) });
}, { timeout: 60_000 });
after(async () => { await environment.teardown(); }, { timeout: 60_000 });

test("eight answers that came while no Worker served the engine are taken in one Workflow Task, each in an entry of its own", { timeout: 80_000 }, async () => {
  const queue = `entries-${randomUUID()}`;
  const id = `entries-${randomUUID()}`;
  const steps = Array.from({ length: 8 }, (_, index) => `S${String(index + 1)}`);
  const program = await model('<bpmn:parallelGateway id="Split"/><bpmn:parallelGateway id="Join"/>', user("U"), ...steps.map((step) => service(step)),
    flows(["Start", "Split"], ["Split", "U"], ["U", "Join"], ...steps.flatMap((step) => [["Split", step], [step, "Join"]] as const), ["Join", "End"]));
  const processes = new ProcessClient(environment.client, queue);
  const handle = environment.client.workflow.getHandle(id);
  let called = 0;
  const gate = Promise.withResolvers<void>();
  const handlers = await Worker.create({ connection: environment.nativeConnection, taskQueue: handlerQueue(queue, probe),
    activities: { ...createHostActivities({ scriptTimeoutMs: 1_000, handlerTimeoutMs: 60_000, effects: async () => {
      called += 1;
      await gate.promise;
      return { kind: EffectResultKind.Success, outputs: [] };
    } }) } });
  await handlers.runUntil(async () => {
    try {
      await servedBy(environment.nativeConnection, queue, [], async () => {
        assert.equal((await processes.start({ workflowId: id, program, config: { scheduling: Scheduling.Durable, historyEventBudget: null },
          start: { kind: "start", commandId: "start", instanceId, variables: [] } })).outcome, "committed");
        await until("all eight calls", async () => called, (count) => count === 8);
      });
    } finally {
      gate.resolve();
    }
    await until("the end of the eight calls", async () => (await handle.describe()).raw.pendingActivities ?? [], (pending) => pending.length === 0);
  });
  await servedBy(environment.nativeConnection, queue, [], async () => {
    await until("the eight steps' ends", async () => (await processes.hostView(id)).view?.openWaits.length, (open) => open === 1);
    assert.equal((await processes.command(id, completeTask("complete-U", "U", 1))).outcome, "committed");
    assert.equal((await processes.result(id)).kind, ResultKind.Ended);
  });
  const [history, ...others] = await chainHistories(environment.client, id);
  assert.equal(others.length, 0);
  assert.equal(history!.events.filter((event) => event.workflowTaskFailedEventAttributes != null).length, 0);
  const taken = (await activationsOf(history, id)).filter(({ resolved }) => resolved > 0);
  assert.deepEqual(taken.map(({ resolved, woken }) => [resolved, woken.length]), [[8, 9]], "one entry wakes the loop, and one more takes each answer");
});
