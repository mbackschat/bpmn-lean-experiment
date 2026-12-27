/**
 * The spike of a held step on the pinned server: an Update releases a delayed effect whose second run answered what the
 * kernel cannot read, and returns while the effect's Activity is under way. The Run is told to continue as new, its Worker
 * is replaced, and the Activity it scheduled from the Update's handler still answers it before the next Run begins.
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { fileURLToPath } from "node:url";
import { after, before, test, type TestContext } from "node:test";

import type { TestWorkflowEnvironment } from "@temporalio/testing";
import { Worker } from "@temporalio/worker";

import { ProcessClient, ResultKind, Scheduling, type HostSnapshot } from "@bpmn-lean/temporal-host/client";
import { chainHistories, createCachedLocalEnvironment, replayClosedRuns, type RunHistory } from "@bpmn-lean/temporal-host/testing";
import { EffectResultKind, createHostActivities, createHostWorker, type EffectResult } from "@bpmn-lean/temporal-host/worker";

import type { CommandResult, HeldStep, HoldRelease } from "../src/host-contract.ts";
import { completeTask, instanceId } from "./fixtures/capacity-journey.ts";
import { retryBeside } from "./fixtures/service-tasks.ts";

const { handlerQueue } = await import(new URL("../dist/handler-queue.js", import.meta.url).href) as typeof import("../src/handler-queue.ts");

const probe = { protocol: "urn:bpmn-lean:effect-protocol:activity-v1", operation: "urn:bpmn-lean:effect-operation:probe-v1" };
const deadlineMs = 25_000;
const bounded = { timeout: 80_000 };
const success: EffectResult = { kind: EffectResultKind.Success, outputs: [] };
let environment: TestWorkflowEnvironment;

before(async () => {
  environment = await createCachedLocalEnvironment({ identity: "held-step",
    downloadDirectory: fileURLToPath(new URL("../../../.cache/temporal-cli/", import.meta.url)) });
}, { timeout: 60_000 });
after(async () => { await environment.teardown(); }, { timeout: 60_000 });

async function until<T>(label: string, read: () => T | Promise<T>, done: (value: T) => boolean): Promise<T> {
  const stop = Date.now() + deadlineMs;
  for (;;) {
    const value = await read();
    if (done(value)) return value;
    if (Date.now() > stop) throw new Error(`${label} not reached within ${String(deadlineMs)} ms: ${JSON.stringify(value)}`);
    await new Promise((resolve) => setTimeout(resolve, 50));
  }
}

/** An instance whose step `Slow` is held under number 1 in a Run that took nothing yet, its third call answered by `third`. */
async function held(deadline: string | null, third: () => Promise<EffectResult>) {
  const queue = `held-step-${randomUUID()}`;
  const id = `held-step-${randomUUID()}`;
  const keys: string[] = [];
  const answers: readonly (() => Promise<EffectResult>)[] = [
    async () => ({ kind: EffectResultKind.TechnicalFailure }) as EffectResult,
    async () => ({ kind: EffectResultKind.Success, outputs: "no list" }) as unknown as EffectResult,
    third,
  ];
  const handlers = await Worker.create({ connection: environment.nativeConnection, taskQueue: handlerQueue(queue, probe), identity: "handlers",
    activities: { ...createHostActivities({ scriptTimeoutMs: 1_000, effects: async ({ occurrence }, { idempotencyKey }) => {
      if (occurrence.elementId !== "Slow") return success;
      keys.push(idempotencyKey);
      return (answers[keys.length - 1] ?? (() => assert.fail("the handler is called a fourth time")))();
    } }) } });
  const serving = handlers.run();
  const engine = async (identity: string) => {
    const worker = await createHostWorker({ connection: environment.nativeConnection, taskQueue: queue, scriptTimeoutMs: 1_000, effects: [], identity });
    const over = worker.run();
    return { stop: async (): Promise<void> => { if (worker.getState() === "RUNNING") worker.shutdown(); await over; } };
  };
  const stops: (() => Promise<void>)[] = [async () => { handlers.shutdown(); await serving; }];
  const first = await engine("engine-1");
  stops.unshift(first.stop);
  const client = new ProcessClient(environment.client, queue);
  // A budget below any Run's history tells every Run to continue as new once it took something.
  const started = await client.start({ workflowId: id, program: await retryBeside("PT1S", deadline),
    config: { scheduling: Scheduling.Durable, effectStartToCloseMs: 60_000, historyEventBudget: 1 }, start: { kind: "start", commandId: "start", instanceId, variables: [] } });
  assert.equal(started.outcome, "committed");
  const handle = environment.client.workflow.getHandle(id);
  const snapshot = async (): Promise<HostSnapshot & { readonly holds?: readonly HeldStep[] }> => client.hostView(id);
  const [step] = (await until("the hold", snapshot, ({ holds }) => (holds ?? []).length === 1)).holds ?? [];
  assert.ok(step !== undefined);
  const { firstRunId, halt } = await snapshot();
  assert.deepEqual([step.number, step.work, halt, keys.length], [1, "effect", null, 2]);
  const release = (commandId: string): Promise<CommandResult> => {
    const release: HoldRelease = { firstRunId, number: step.number, occurrence: step.occurrence, commandId };
    return handle.executeUpdate<CommandResult, [HoldRelease]>("releaseHold", { args: [release], updateId: `input-sha256:${commandId}` });
  };
  return {
    id, keys, step, client, snapshot, release, runId: async (): Promise<string> => (await handle.describe()).runId,
    replaceEngine: async (): Promise<void> => {
      await first.stop();
      stops.unshift((await engine("engine-2")).stop);
    },
    stop: async (): Promise<void> => { for (const stop of stops) await stop(); },
  };
}

/** The keys of the effects a Run scheduled, in order. */
const scheduled = ({ events }: RunHistory): string[] => events.flatMap(({ activityTaskScheduledEventAttributes: activity }) => {
  const data = activity?.input?.payloads?.[0]?.data;
  return data == null ? [] : [(JSON.parse(Buffer.from(data).toString("utf8")) as { readonly key: string }).key];
});
const updateIds = ({ events }: RunHistory): string[] => events.flatMap(({ workflowExecutionUpdateAcceptedEventAttributes: accepted }) =>
  accepted?.acceptedRequest?.meta?.updateId ?? []);

test("a delayed effect released by an Update outlives the Update, a drain and its Worker, and answers the Run that scheduled it", bounded, async (t: TestContext) => {
  const gate = Promise.withResolvers<EffectResult>();
  const run = await held(null, () => gate.promise);
  try {
    const resting = await run.runId();
    const answer = await run.release("release");
    assert.deepEqual([answer.outcome, answer.code], ["committed", null]);
    await until("the third call", () => run.keys.length, (calls) => calls === 3);
    assert.deepEqual(await run.release("release"), answer, "the Run answers a repeat the same");
    assert.deepEqual([(await run.release("another")).code, (await run.snapshot()).holds], ["hold-over", []]);

    await run.replaceEngine();
    // The new Worker holds no state of the Run, so it rebuilds the released effect from the history.
    assert.deepEqual((await run.snapshot()).holds, []);
    assert.equal((await run.client.command(run.id, completeTask("complete-U", "U", 1))).outcome, "committed");
    assert.equal(await run.runId(), resting, "the Run told to continue as new waits for the released effect");
    assert.equal(run.keys.length, 3);

    gate.resolve(success);
    const next = await until("the next Run", run.runId, (runId) => runId !== resting);
    assert.deepEqual(await run.release("release"), answer, "a later Run answers the repeat as the first did");
    await until("Quick", run.snapshot, ({ view }) => view?.openWaits.some((wait) => wait.id.elementId === "V") ?? false);
    assert.equal((await run.client.command(run.id, completeTask("complete-V", "V", 1))).outcome, "committed");
    assert.equal((await run.client.result(run.id)).kind, ResultKind.Ended);

    const histories = (await chainHistories(environment.client, run.id)).toReversed();
    const owner = histories.find((history) => updateIds(history).includes("input-sha256:release"));
    assert.ok(owner !== undefined);
    const runs = histories.map((history) => scheduled(history).filter((key) => key === run.step.key).length);
    t.diagnostic(`Runs and their schedules of the held key: ${JSON.stringify(runs)}; the next Run was ${next}`);
    assert.equal(scheduled(owner).filter((key) => key === run.step.key).length, 1, "one schedule under the original key");
    assert.equal(runs.reduce((sum, count) => sum + count, 0), 2, "the refused run's own schedule and the release's");
    assert.deepEqual([run.keys.length, run.keys[1] === run.keys[2], run.keys[0] === run.keys[1]], [3, true, false]);
    const at = (found: (event: RunHistory["events"][number]) => boolean): number => owner.events.findIndex(found);
    const answered = at((event) => event.workflowExecutionUpdateCompletedEventAttributes != null);
    const completed = at((event) => event.activityTaskCompletedEventAttributes != null);
    const rolled = at((event) => event.workflowExecutionContinuedAsNewEventAttributes != null);
    assert.ok(0 < answered && answered < completed && completed < rolled, JSON.stringify([answered, completed, rolled]));
    const tasks = owner.events.flatMap(({ workflowTaskCompletedEventAttributes: task }) => task?.identity ?? []);
    assert.deepEqual([tasks[0], tasks.at(-1)], ["engine-1", "engine-2"]);
    await replayClosedRuns(run.id, histories);
  } finally {
    gate.resolve(success);
    await run.stop();
  }
});

test("a deadline withdraws a released effect whose handler hangs, and the Run then continues as new", bounded, async () => {
  const gate = Promise.withResolvers<EffectResult>();
  const run = await held("PT20S", () => gate.promise);
  try {
    const resting = await run.runId();
    assert.equal((await run.release("release")).outcome, "committed");
    await until("the third call", () => run.keys.length, (calls) => calls === 3);
    await run.replaceEngine();
    assert.equal(await run.runId(), resting);
    await until("the next Run", run.runId, (runId) => runId !== resting);
    const { view, holds } = await run.snapshot();
    assert.deepEqual([view?.openWaits.some((wait) => wait.id.elementId === "Slow"), holds, run.keys.length], [false, [], 3]);
    const owner = (await chainHistories(environment.client, run.id)).find((history) => updateIds(history).includes("input-sha256:release"));
    assert.ok(owner !== undefined);
    assert.ok(owner.events.some((event) => event.activityTaskCancelRequestedEventAttributes != null), "the Activity was withdrawn");
    assert.equal(scheduled(owner).filter((key) => key === run.step.key).length, 1);
    await replayClosedRuns(run.id, [owner]);
  } finally {
    gate.resolve(success);
    await run.stop();
  }
});
