/**
 * Who serves an effect, on the pinned server: the Worker of its handler alone, on a queue of its own. Until one takes it the
 * effect waits without an attempt, and what the server says of that is all that the reading of the untaken steps knows. The
 * server also keeps the count of a handler's own errors between the attempts (`handler-errors.ts`).
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { fileURLToPath } from "node:url";
import { after, before, test } from "node:test";

import { ApplicationFailure, activityInfo, heartbeat } from "@temporalio/activity";
import type { TestWorkflowEnvironment } from "@temporalio/testing";
import { Worker } from "@temporalio/worker";

import { ProcessClient, ResultKind, Scheduling, type HostConfig, type JsonValue } from "@bpmn-lean/temporal-host/client";
import { chainHistories, createCachedLocalEnvironment, replayClosedRuns } from "@bpmn-lean/temporal-host/testing";
import { EffectResultKind, type EffectHandler } from "@bpmn-lean/temporal-host/worker";

import { completeTask, instanceId } from "../fixtures/capacity-journey.ts";
import { hasUserTask, probe, servedBy, until } from "../fixtures/live-instance.ts";
import { bundleOfRelease } from "../fixtures/other-release.ts";
import { flows, model, service, user } from "../fixtures/service-tasks.ts";

const { EngineWorker } = await import(new URL("../../dist/engine-worker.js", import.meta.url).href) as typeof import("../../src/engine-worker.ts");
const { createEffectActivities } = await import(new URL("../../dist/effect-activities.js", import.meta.url).href) as typeof import("../../src/effect-activities.ts");
const { unansweredType } = await import(new URL("../../dist/handler-failures.js", import.meta.url).href) as typeof import("../../src/handler-failures.ts");
const { handlerQueue } = await import(new URL("../../dist/handler-queue.js", import.meta.url).href) as typeof import("../../src/handler-queue.ts");
const { PendingStand, UntakenReason, readUntakenSteps, unansweredCalls, untakenAfterMs } = await import(new URL("../../dist/untaken-steps.js", import.meta.url).href) as typeof import("../../src/untaken-steps.ts");

/** `temporal.api.enums.v1.PendingActivityState`, an Activity no Worker has taken. */
const pendingScheduled = 1;
const bounded = { timeout: 80_000 };
const config: HostConfig = { scheduling: Scheduling.Durable, historyEventBudget: null };
const firstStart: JsonValue = { kind: "start", commandId: "start", instanceId, variables: [] };
let environment: TestWorkflowEnvironment;

before(async () => {
  environment = await createCachedLocalEnvironment({ identity: "effect-serving",
    downloadDirectory: fileURLToPath(new URL("../../../../.cache/temporal-cli/", import.meta.url)) });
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
    assert.equal((await processes.start({ workflowId: id, program, config, start: firstStart })).outcome, "committed");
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
    { ...probe, timeoutMs: 60_000, handler: async () => { probed += 1; await released; return { kind: EffectResultKind.Success, outputs: [] }; } },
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

test("a handler's time: one that is changed reaches the step already open, at the next attempt and without a new Activity", bounded, async () => {
  const queue = `timed-${randomUUID()}`;
  const id = `timed-${randomUUID()}`;
  const program = await model(service("Probe"), flows(["Start", "Probe"], ["Probe", "End"]));
  const processes = new ProcessClient(environment.client, queue);
  const aborted: boolean[] = [];
  const slow: EffectHandler = async (_request, { cancellationSignal }) => {
    await new Promise((resolve) => setTimeout(resolve, 2_500));
    aborted.push(cancellationSignal.aborted);
    return { kind: EffectResultKind.Success, outputs: [] };
  };
  await servedBy(environment.nativeConnection, queue, [{ ...probe, timeoutMs: 1_000, handler: slow }], async () => {
    assert.equal((await processes.start({ workflowId: id, program, config, start: firstStart })).outcome, "committed");
    const described = await until("the third attempt", () => processes.describe(id), (value) => value?.pending?.some(({ attempt }) => attempt >= 3) ?? false);
    const [step, ...others] = described?.pending ?? [];
    assert.ok(step !== undefined && others.length === 0);
    // The server names the end of the attempt before, also while the next is under way. Three more would take half a minute.
    const late = { ...step, attempt: unansweredCalls + 1 };
    const { known, untaken } = await readUntakenSteps([late], await processes.hostView(id), queue, Date.now(), async () => [late]);
    assert.deepEqual([known, untaken.map(({ handler, reason, steps }) => [handler, reason, steps])], [true, [[probe, UntakenReason.Unanswered, 1]]]);
  });
  assert.ok(aborted.length > 0 && aborted.every(Boolean), "the handler was told that its time was over");
  await servedBy(environment.nativeConnection, queue, [{ ...probe, timeoutMs: 20_000, handler: slow }], async () => {
    assert.equal((await processes.result(id)).kind, ResultKind.Ended);
  });
  const events = (await environment.client.workflow.getHandle(id).fetchHistory()).events ?? [];
  assert.equal(events.filter((event) => event.activityTaskScheduledEventAttributes != null).length, 1, "the same Activity went on");
  await replayClosedRuns(id, await chainHistories(environment.client, id));
});

// The Activity's heartbeat timeout is a minute, which both halves have to wait for.
test("untaken steps: the server tells of a step nobody took, and of the next attempt of one whose Worker was lost, what the reading needs, and a handler that takes longer than a lost Worker keeps its attempt", { timeout: 130_000 }, async () => {
  const queue = `served-${randomUUID()}`;
  const program = await model(service("Probe"), flows(["Start", "Probe"], ["Probe", "End"]));
  const processes = new ProcessClient(environment.client, queue);
  const id = `served-${randomUUID()}`;
  /** The one pending step while it waits for its attempt `attempt`, and what is told of it five minutes after that attempt was due. */
  const waiting = async (attempt: number, withinMs?: number) => {
    const described = await until(`attempt ${String(attempt)} waits`, () => processes.describe(id),
      (value) => value?.pending?.some((step) => step.attempt === attempt && step.stand === PendingStand.Waiting) ?? false, withinMs);
    const [step, ...others] = described?.pending ?? [];
    assert.ok(step !== undefined && others.length === 0);
    assert.deepEqual([step.activity, step.taskQueue], ["executeEffect", handlerQueue(queue, probe)]);
    const again = async () => (await processes.describe(id))?.pending ?? null;
    const at = async (sinceMs: number) => (await readUntakenSteps([step], await processes.hostView(id), queue, step.scheduledAtMs + sinceMs, again)).untaken;
    assert.deepEqual(await at(untakenAfterMs - 1), []);
    return { step, told: await at(untakenAfterMs) };
  };
  const long = { protocol: "urn:bpmn-lean:effect-protocol:camunda-external-task-v1", operation: "long" };
  const longId = `served-${randomUUID()}`;
  let called = 0;
  const longer = { ...long, timeoutMs: 120_000, handler: async () => {
    called += 1;
    await new Promise((resolve) => setTimeout(resolve, 65_000));
    return { kind: EffectResultKind.Success, outputs: [] } as const;
  } };
  await servedBy(environment.nativeConnection, queue, [longer], async () => {
    const longProgram = await model(`<bpmn:serviceTask id="Long" camunda:type="external" camunda:topic="long"/>`, flows(["Start", "Long"], ["Long", "End"]));
    assert.equal((await processes.start({ workflowId: longId, program: longProgram, config, start: firstStart })).outcome, "committed");
    const before = Date.now();
    assert.equal((await processes.start({ workflowId: id, program, config, start: firstStart })).outcome, "committed");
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
      const second = await waiting(2, 75_000);
      assert.ok(second.step.scheduledAtMs > first.step.scheduledAtMs, "the time is the next attempt's own");
      assert.deepEqual(second.told, [{ ...line, reason: UntakenReason.NextAttemptNotTaken, sinceMs: second.step.scheduledAtMs }]);
      // The server names the missed sign of life as the end of the attempt before. Four more would take four minutes.
      const late = { ...second.step, attempt: unansweredCalls + 1 };
      const { known, untaken } = await readUntakenSteps([late], await processes.hostView(id), queue, late.scheduledAtMs, async () => [late]);
      assert.deepEqual([known, untaken.map(({ handler, reason, steps }) => [handler, reason, steps])], [true, [[probe, UntakenReason.WorkerLost, 1]]]);
    } finally {
      give();
      if (lost.getState() === "RUNNING") lost.shutdown();
      await over;
    }
    assert.equal((await processes.result(longId)).kind, ResultKind.Ended);
    assert.equal(called, 1, "the Worker's heartbeats kept the long call's attempt");
  });
  await servedBy(environment.nativeConnection, queue, [{ ...probe, handler: async () => ({ kind: EffectResultKind.Success, outputs: [] }) }], async () => {
    assert.equal((await processes.result(id)).kind, ResultKind.Ended);
  });
  await replayClosedRuns(id, await chainHistories(environment.client, id));
});

/** An error whose next attempt comes after `nextRetryDelay` instead of the pauses of `transportRetry`. */
const fails = (nextRetryDelay: "50ms" | "3s"): never => { throw ApplicationFailure.create({ message: "the service is away", nextRetryDelay }); };

test("handler errors: five of a handler's own in one run are one failure of its job, counted by the server through a change of Worker and beside the handler's own heartbeats", bounded, async () => {
  const queue = `errors-${randomUUID()}`;
  const id = `errors-${randomUUID()}`;
  const program = await model(service("Probe"), flows(["Start", "Probe"], ["Probe", "End"]));
  const processes = new ProcessClient(environment.client, queue);
  const calls: { readonly key: string; readonly found: unknown }[] = [];
  let away = true;
  const handler: EffectHandler = async (_request, { idempotencyKey }) => {
    calls.push({ key: idempotencyKey, found: activityInfo().heartbeatDetails as unknown });
    if (!away) return { kind: EffectResultKind.Success, outputs: [] };
    // The fourth sends none, so the fifth finds what the third left.
    if (calls.length !== 4) heartbeat({ call: calls.length });
    // The first Worker stops in the long pause, so none of its attempts meets its end.
    return fails(calls.length === 2 ? "3s" : "50ms");
  };
  const effects = [{ ...probe, handler }];
  const probed = async () => (await processes.hostView(id)).view?.openWaits.find((wait) => wait.id.elementId === "Probe");
  await servedBy(environment.nativeConnection, queue, effects, async () => {
    assert.equal((await processes.start({ workflowId: id, program, config, start: firstStart })).outcome, "committed");
    await until("the second error", async () => calls.length, (count) => count === 2);
  });
  await servedBy(environment.nativeConnection, queue, effects, async () => {
    const wait = await until("the incident", probed, (open) => open?.incident !== undefined);
    assert.equal(wait?.incident?.generation, 1);
    const runs = [...Map.groupBy(calls, ({ key }) => key).values()];
    assert.deepEqual(runs.map(({ length }) => length), [5, 5, 5], "each run of the job has its own key and its own five");
    for (const [index, run] of runs.entries()) {
      assert.deepEqual(run.map(({ found }) => found ?? null), run.map((_, nth) => nth === 0 ? null : { call: index * 5 + nth === 4 ? 3 : index * 5 + nth }), "the handler reads its own details, never the count");
    }
    away = false;
    assert.equal((await processes.command(id, { kind: "command", commandId: "retry", occurrence: wait!.id,
      action: { kind: "retryIncident", generation: 1 } } as unknown as JsonValue)).outcome, "committed");
    assert.equal((await processes.result(id)).kind, ResultKind.Ended);
  });
  const events = (await environment.client.workflow.getHandle(id).fetchHistory()).events ?? [];
  assert.deepEqual(events.flatMap(({ activityTaskStartedEventAttributes: begun }) => begun?.attempt ?? []), [5, 5, 5, 1]);
  assert.equal(events.filter((event) => event.activityTaskFailedEventAttributes != null).length, 0, "no error reached the Workflow as one");
  await replayClosedRuns(id, await chainHistories(environment.client, id));
});

test("handler errors: one that is thrown after its call's time is not counted", bounded, async () => {
  const queue = `errors-${randomUUID()}`;
  const id = `errors-${randomUUID()}`;
  const program = await model(service("Probe"), flows(["Start", "Probe"], ["Probe", "End"]));
  const processes = new ProcessClient(environment.client, queue);
  const keys: string[] = [];
  let overtaken = (): void => undefined;
  const second = new Promise<void>((resolve) => { overtaken = resolve; });
  const handler: EffectHandler = async (_request, { idempotencyKey }) => {
    keys.push(idempotencyKey);
    const own = keys.filter((key) => key === idempotencyKey).length;
    if (idempotencyKey !== keys[0]) return { kind: EffectResultKind.Success, outputs: [] };
    // Its attempt has failed by then, and the server has begun the next.
    if (own === 1) await second;
    if (own === 2) {
      overtaken();
      await new Promise((resolve) => setTimeout(resolve, 1_000));
    }
    return fails("50ms");
  };
  await servedBy(environment.nativeConnection, queue, [{ ...probe, timeoutMs: 3_000, handler }], async () => {
    try {
      assert.equal((await processes.start({ workflowId: id, program, config, start: firstStart })).outcome, "committed");
      assert.equal((await processes.result(id)).kind, ResultKind.Ended);
    } finally {
      overtaken();
    }
  }, 2);
  assert.deepEqual([...Map.groupBy(keys, (key) => key).values()].map(({ length }) => length), [6, 1], "the late one and five that count");
});

test("a handler that never answers gives its step back once its Activity is old enough: the Run that waited for it continues as new, and the next one calls it with the same key and the count of its errors", bounded, async () => {
  const queue = `silent-${randomUUID()}`;
  const id = `silent-${randomUUID()}`;
  const program = await model('<bpmn:parallelGateway id="Split"/><bpmn:parallelGateway id="Join"/>', service("Probe"), user("U"), user("V"),
    flows(["Start", "Split"], ["Split", "Probe"], ["Probe", "Join"], ["Split", "U"], ["U", "V"], ["V", "Join"], ["Join", "End"]));
  const processes = new ProcessClient(environment.client, queue);
  const handle = environment.client.workflow.getHandle(id);
  const runId = async (): Promise<string> => (await handle.describe()).runId;
  const calls: { readonly key: string; readonly runId: string }[] = [];
  let under = 0;
  let most = 0;
  const handler: EffectHandler = async (_request, { idempotencyKey, cancellationSignal }) => {
    const run = activityInfo().workflowExecution!.runId;
    calls.push({ key: idempotencyKey, runId: run });
    if (calls.length === 1) return fails("50ms");
    under += 1;
    most = Math.max(most, under);
    // No call of the first Activity answers within its second.
    if (run === calls[0]!.runId) await new Promise((resolve) => { cancellationSignal.addEventListener("abort", resolve); });
    under -= 1;
    return { kind: EffectResultKind.Success, outputs: [] };
  };
  // Its third call is due about three seconds after the first.
  const handlers = await Worker.create({ connection: environment.nativeConnection, taskQueue: handlerQueue(queue, probe),
    activities: createEffectActivities({ handler, timeoutMs: 1_000 }, 3_000) });
  await handlers.runUntil(async () => servedBy(environment.nativeConnection, queue, [], async () => {
    // Every Run is told to continue as new once it took something.
    assert.equal((await processes.start({ workflowId: id, program, config: { ...config, historyEventBudget: 1 }, start: firstStart })).outcome, "committed");
    await until("the second call", async () => calls.length, (count) => count >= 2);
    const waiting = await runId();
    assert.equal(calls[0]!.runId, waiting);
    assert.equal((await processes.command(id, completeTask("complete-U", "U", 1))).outcome, "committed");
    assert.equal(await runId(), waiting, "the Run waits for the call under way");
    await until("the next Run", runId, (now) => now !== waiting);
    await until("the answer", async () => (await processes.hostView(id)).view?.openWaits.map((wait) => wait.id.elementId).join(), (open) => open === "V");
    assert.equal((await processes.command(id, completeTask("complete-V", "V", 1))).outcome, "committed");
    assert.equal((await processes.result(id)).kind, ResultKind.Ended);
  }));
  const histories = (await chainHistories(environment.client, id)).toReversed();
  const events = histories.flatMap((history) => history.events);
  const effects = events.flatMap(({ activityTaskScheduledEventAttributes: scheduled }) => scheduled?.activityType?.name === "executeEffect" ? [scheduled.input?.payloads ?? []] : []);
  assert.deepEqual(effects.map(([, errors]) => JSON.parse(Buffer.from(errors!.data!).toString()) as unknown), [0, 1], "two Activities, the second with the count");
  assert.deepEqual(events.flatMap(({ activityTaskFailedEventAttributes: failed }) => failed?.failure?.applicationFailureInfo?.type ?? []), [unansweredType]);
  assert.deepEqual([new Set(calls.map(({ key }) => key)).size, calls.length, most], [1, 4, 1], "three calls in the first Activity and one in the next, never two at once");
  await replayClosedRuns(id, histories);
});

test("forty parallel steps, thirty-two of which nobody serves: the eight others get slots that come back, and each of the thirty-two runs once its Worker starts", bounded, async () => {
  const queue = `served-${randomUUID()}`;
  const named = (prefix: string, count: number): string[] => Array.from({ length: count }, (_, index) => `${prefix}${String(index + 1)}`);
  const [away, here] = [named("Away", 32), named("Here", 8)];
  const external = (topic: string) => (id: string): string => `<bpmn:serviceTask id="${id}" camunda:type="external" camunda:topic="${topic}"/>`;
  const beside = (gateway: string, ids: readonly string[]): [string, string][] => ids.flatMap((id): [string, string][] => [[gateway, id], [id, "Join"]]);
  const program = await model('<bpmn:parallelGateway id="Split"/><bpmn:parallelGateway id="Then"/><bpmn:parallelGateway id="Join"/>', user("U"),
    ...away.map(external("away")), ...here.map(external("here")),
    flows(["Start", "Split"], ["Split", "U"], ["U", "Then"], ...beside("Split", away), ...beside("Then", here), ["Join", "End"]));
  const processes = new ProcessClient(environment.client, queue);
  const id = `served-${randomUUID()}`;
  const workflowBundle = await bundleOfRelease("quick-loans");
  const connection = environment.nativeConnection;
  const called: string[] = [];
  const serving = (topic: string) => Worker.create({ connection, taskQueue: handlerQueue(queue, { protocol: "urn:bpmn-lean:effect-protocol:camunda-external-task-v1", operation: topic }),
    activities: { executeEffect: async ({ occurrence }: { readonly occurrence: { readonly elementId: string } }) => {
      called.push(occurrence.elementId);
      return { kind: EffectResultKind.Success, outputs: [] };
    } } });
  const openSteps = async (): Promise<number> => (await processes.hostView(id)).view?.openWaits.length ?? 0;
  const engine = await EngineWorker.create({ connection, taskQueue: queue, workflowBundle });
  await engine.runUntil(async () => {
    await (await serving("here")).runUntil(async () => {
      assert.equal((await processes.start({ workflowId: id, program, config, start: firstStart })).outcome, "committed");
      assert.equal((await processes.command(id, completeTask("complete-U", "U", 1))).outcome, "committed");
      await until("the served steps", openSteps, (open) => open === 32);
    });
    assert.deepEqual([...called].sort(), here);
    const { slots } = await processes.hostView(id);
    assert.ok(slots.givenBack.length >= 8 && slots.givenBack.length <= 32, "those of the short loans alone");
    await (await serving("away")).runUntil(async () => {
      assert.equal((await processes.result(id)).kind, ResultKind.Ended);
    });
    assert.deepEqual([...called].sort(), [...away, ...here].sort(), "each once");
  });
  for (const history of await chainHistories(environment.client, id)) await EngineWorker.runReplayHistory({ workflowBundle }, history, id);
});
