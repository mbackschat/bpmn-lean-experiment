/**
 * Who serves an effect, on the pinned server: the Worker of its handler alone, on a queue of its own. Until one takes it the
 * effect waits without an attempt, and what the server says of that is all that the reading of the untaken steps knows.
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { fileURLToPath } from "node:url";
import { after, before, test } from "node:test";

import type { TestWorkflowEnvironment } from "@temporalio/testing";
import { Worker } from "@temporalio/worker";

import { ProcessClient, ResultKind, Scheduling, type HostConfig, type JsonValue } from "@bpmn-lean/temporal-host/client";
import { chainHistories, createCachedLocalEnvironment, replayClosedRuns } from "@bpmn-lean/temporal-host/testing";
import { EffectResultKind, type EffectHandler } from "@bpmn-lean/temporal-host/worker";

import { completeTask, instanceId } from "./fixtures/capacity-journey.ts";
import { hasUserTask, probe, servedBy, until } from "./fixtures/live-instance.ts";
import { flows, model, service, user } from "./fixtures/service-tasks.ts";

const { handlerQueue } = await import(new URL("../dist/handler-queue.js", import.meta.url).href) as typeof import("../src/handler-queue.ts");
const { PendingStand, UntakenReason, readUntakenSteps, untakenAfterMs } = await import(new URL("../dist/untaken-steps.js", import.meta.url).href) as typeof import("../src/untaken-steps.ts");

/** `temporal.api.enums.v1.PendingActivityState`, an Activity no Worker has taken. */
const pendingScheduled = 1;
const bounded = { timeout: 80_000 };
const configured = (effectStartToCloseMs: number): HostConfig => ({ scheduling: Scheduling.Durable, effectStartToCloseMs, historyEventBudget: null });
const firstStart: JsonValue = { kind: "start", commandId: "start", instanceId, variables: [] };
let environment: TestWorkflowEnvironment;

before(async () => {
  environment = await createCachedLocalEnvironment({ identity: "effect-serving",
    downloadDirectory: fileURLToPath(new URL("../../../.cache/temporal-cli/", import.meta.url)) });
}, { timeout: 60_000 });
after(async () => { await environment.teardown(); }, { timeout: 60_000 });

test("handler queues: an effect waits without an attempt while no Worker serves its handler, runs once one does, and a handler that hangs holds back no other", bounded, async () => {
  const queue = `served-${randomUUID()}`;
  // A topic with characters that part names elsewhere.
  const shipping = { protocol: "urn:bpmn-lean:effect-protocol:camunda-external-task-v1", operation: 'ship/order:1 "ü"' };
  const program = await model(`<bpmn:parallelGateway id="Split"/><bpmn:parallelGateway id="Join"/>`, service("Probe"), user("U"),
    `<bpmn:serviceTask id="Ship" camunda:type="external" camunda:topic="ship/order:1 &quot;ü&quot;"/>`, user("V"),
    flows(["Start", "Split"], ["Split", "Probe"], ["Probe", "U"], ["U", "Join"], ["Split", "Ship"], ["Ship", "V"], ["V", "Join"], ["Join", "End"]));
  const processes = new ProcessClient(environment.client, queue);
  const start = async (label: string): Promise<string> => {
    const id = `served-${label}-${randomUUID()}`;
    assert.equal((await processes.start({ workflowId: id, program, config: configured(60_000), start: firstStart })).outcome, "committed");
    return id;
  };
  const succeeds: EffectHandler = async () => ({ kind: EffectResultKind.Success, outputs: [] });

  let first = "";
  await servedBy(environment.nativeConnection, queue, [{ ...probe, handler: succeeds }], async () => {
    first = await start("unserved");
    await until("the served effect", () => processes.hostView(first), hasUserTask("U"));
    const { raw } = await environment.client.workflow.getHandle(first).describe();
    const pending = raw.pendingActivities ?? [];
    assert.deepEqual(pending.map(({ activityType, attempt, state, lastFailure }) => [activityType?.name, attempt, state, lastFailure ?? null]),
      [["executeEffect", 1, pendingScheduled, null]], "it stands scheduled for its first attempt");
  });

  let shipped = 0;
  let probed = 0;
  let release = (): void => undefined;
  const released = new Promise<void>((resolve) => { release = resolve; });
  await servedBy(environment.nativeConnection, queue, [
    { ...probe, handler: async () => { probed += 1; await released; return { kind: EffectResultKind.Success, outputs: [] }; } },
    { ...shipping, handler: async () => { shipped += 1; return { kind: EffectResultKind.Success, outputs: [] }; } },
  ], async () => {
    try {
      await until("the effect whose handler started", () => processes.hostView(first), hasUserTask("V"));
      const others = [await start("hanging"), await start("behind")];
      for (const id of others) await until("the other handler's effect", () => processes.hostView(id), hasUserTask("V"));
      assert.deepEqual([shipped, probed], [3, 1], "the hanging handler has its one place, and the other handler its own");
      release();
      for (const id of [first, ...others]) {
        await until("the released effect", () => processes.hostView(id), hasUserTask("U"));
        for (const task of ["U", "V"]) assert.equal((await processes.command(id, completeTask(`complete-${task}`, task, 1))).outcome, "committed");
        assert.equal((await processes.result(id)).kind, ResultKind.Ended);
        await replayClosedRuns(id, await chainHistories(environment.client, id));
      }
    } finally {
      release();
    }
  });
  const queues = (await environment.client.workflow.getHandle(first).fetchHistory()).events?.flatMap((event) =>
    event.activityTaskScheduledEventAttributes?.taskQueue?.name ?? []);
  assert.deepEqual([...queues ?? []].sort(), [handlerQueue(queue, probe), handlerQueue(queue, shipping)].sort());
});

test("untaken steps: the server tells of a step nobody took, and of the next attempt of one whose Worker was lost, what the reading needs", bounded, async () => {
  const queue = `served-${randomUUID()}`;
  const program = await model(service("Probe"), flows(["Start", "Probe"], ["Probe", "End"]));
  const processes = new ProcessClient(environment.client, queue);
  const id = `served-${randomUUID()}`;
  /** The one pending step while it waits for its attempt `attempt`, and what is told of it five minutes after that attempt was due. */
  const waiting = async (attempt: number) => {
    const described = await until(`attempt ${String(attempt)} waits`, () => processes.describe(id),
      (value) => value?.pending?.some((step) => step.attempt === attempt && step.stand === PendingStand.Waiting) ?? false);
    const [step, ...others] = described?.pending ?? [];
    assert.ok(step !== undefined && others.length === 0);
    assert.deepEqual([step.activity, step.taskQueue], ["executeEffect", handlerQueue(queue, probe)]);
    const again = async () => (await processes.describe(id))?.pending ?? null;
    const at = async (sinceMs: number) => (await readUntakenSteps([step], await processes.hostView(id), queue, step.scheduledAtMs + sinceMs, again)).untaken;
    assert.deepEqual(await at(untakenAfterMs - 1), []);
    return { step, told: await at(untakenAfterMs) };
  };
  await servedBy(environment.nativeConnection, queue, [], async () => {
    const before = Date.now();
    assert.equal((await processes.start({ workflowId: id, program, config: configured(2_000), start: firstStart })).outcome, "committed");
    const first = await waiting(1);
    // The server runs on this computer, by the same clock.
    assert.ok(first.step.scheduledAtMs >= before - 1 && first.step.scheduledAtMs <= Date.now(), "it was scheduled when the effect opened");
    const line = { handler: probe, steps: 1, elements: [{ elementId: "Probe", calledProcessId: null }], among: false };
    assert.deepEqual(first.told, [{ ...line, reason: UntakenReason.NotTaken, sinceMs: first.step.scheduledAtMs }]);

    // A Worker that takes the step, polls no more and never answers: to the server it is lost.
    let give = (): void => undefined;
    const given = new Promise<void>((resolve) => { give = resolve; });
    let took = false;
    const lost = await Worker.create({ connection: environment.nativeConnection, taskQueue: handlerQueue(queue, probe),
      activities: { executeEffect: async () => { took = true; await given; } } });
    const over = lost.run();
    try {
      await until("the first attempt", async () => took, Boolean);
      const taken = await processes.describe(id);
      assert.deepEqual(taken?.pending?.map(({ stand, attempt }) => [stand, attempt]), [[PendingStand.Taken, 1]]);
      lost.shutdown();
      const second = await waiting(2);
      assert.ok(second.step.scheduledAtMs > first.step.scheduledAtMs, "the time is the next attempt's own");
      assert.deepEqual(second.told, [{ ...line, reason: UntakenReason.NextAttemptNotTaken, sinceMs: second.step.scheduledAtMs }]);
    } finally {
      give();
      if (lost.getState() === "RUNNING") lost.shutdown();
      await over;
    }
  });
  await servedBy(environment.nativeConnection, queue, [{ ...probe, handler: async () => ({ kind: EffectResultKind.Success, outputs: [] }) }], async () => {
    assert.equal((await processes.result(id)).kind, ResultKind.Ended);
  });
  await replayClosedRuns(id, await chainHistories(environment.client, id));
});
