/**
 * A held step on the pinned server. The Run that holds a step continues as new at once, so every release here reaches a
 * later Run than the one that held it. A release is an Update, answered while the one more
 * attempt it permits is under way; the Run is told to continue as new and its Worker is replaced, and the Activity still answers
 * the Run that scheduled it before the next one begins.
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { fileURLToPath } from "node:url";
import { after, before, test, type TestContext } from "node:test";

import { Context } from "@temporalio/activity";
import type { TestWorkflowEnvironment } from "@temporalio/testing";
import { Worker } from "@temporalio/worker";

import { ProcessClient, ResultKind, Scheduling, type HostSnapshot } from "@bpmn-lean/temporal-host/client";
import { chainHistories, createCachedLocalEnvironment, replayClosedRuns, type RunHistory } from "@bpmn-lean/temporal-host/testing";
import { EffectResultKind, createHostActivities, createHostWorker, type EffectResult } from "@bpmn-lean/temporal-host/worker";

import type { HeldStep } from "../src/host-contract.ts";
import type { JsonValue } from "../src/port.ts";
import type { ReleaseAnswer } from "../src/process-port.ts";
import { completeTask, instanceId } from "./fixtures/capacity-journey.ts";
import { flows, model, retried, retryBeside, user } from "./fixtures/service-tasks.ts";

const { handlerQueue } = await import(new URL("../dist/handler-queue.js", import.meta.url).href) as typeof import("../src/handler-queue.ts");

const probe = { protocol: "urn:bpmn-lean:effect-protocol:activity-v1", operation: "urn:bpmn-lean:effect-operation:probe-v1" };
const deadlineMs = 25_000;
const bounded = { timeout: 80_000 };
const success: EffectResult = { kind: EffectResultKind.Success, outputs: [] };
const unreadable = { kind: EffectResultKind.Success, outputs: "no list" } as unknown as EffectResult;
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

/**
 * An instance of `program` whose step `Slow` failed, was tried again and is held under number 1 for an answer nobody can
 * read, in a Run that took nothing yet. `later` answers the calls that releases make.
 */
async function held(program: JsonValue, ...later: readonly (() => Promise<EffectResult>)[]) {
  const queue = `held-step-${randomUUID()}`;
  const id = `held-step-${randomUUID()}`;
  const keys: string[] = [];
  const answers: readonly (() => Promise<EffectResult>)[] = [
    async () => ({ kind: EffectResultKind.TechnicalFailure }) as EffectResult,
    async () => unreadable,
    ...later,
  ];
  const handlers = await Worker.create({ connection: environment.nativeConnection, taskQueue: handlerQueue(queue, probe), identity: "handlers",
    activities: { ...createHostActivities({ scriptTimeoutMs: 1_000, handlerTimeoutMs: 60_000, effects: async ({ occurrence }, { idempotencyKey }) => {
      if (occurrence.elementId !== "Slow") return success;
      keys.push(idempotencyKey);
      return (answers[keys.length - 1] ?? (() => assert.fail("the handler is called once more than permitted")))();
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
  const started = await client.start({ workflowId: id, program,
    config: { scheduling: Scheduling.Durable, historyEventBudget: 1 }, start: { kind: "start", commandId: "start", instanceId, variables: [] } });
  assert.equal(started.outcome, "committed");
  const handle = environment.client.workflow.getHandle(id);
  const snapshot = (): Promise<HostSnapshot> => client.hostView(id);
  const { holds: [step], firstRunId: life, halt } = await until("the hold", snapshot, ({ holds }) => holds.length === 1);
  assert.ok(step !== undefined);
  assert.deepEqual([step.number, step.reason, step.received, step.occurrence.elementId, halt, keys.length], [1, "answerUnreadable", "answer", "Slow", null, 2]);
  const release = (commandId: string, { number, occurrence }: HeldStep = step): Promise<ReleaseAnswer> =>
    client.release(id, { life, number, occurrence, commandId }, Infinity);
  return {
    id, keys, client, snapshot, release, runId: async (): Promise<string> => (await handle.describe()).runId,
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
/** The place among a Run's events at which it accepted the release `commandId`, -1 when it did not. */
const released = ({ events }: RunHistory, commandId: string): number => events.findIndex(({ workflowExecutionUpdateAcceptedEventAttributes: accepted }) => {
  const input = accepted?.acceptedRequest?.input;
  const data = input?.name === "releaseHold" ? input.args?.payloads?.[0]?.data : null;
  return data != null && (JSON.parse(Buffer.from(data).toString("utf8")) as { readonly commandId: string }).commandId === commandId;
});
/** The Run that accepted the release first, `histories` beginning with the first Run, and the key of the attempt it scheduled for it. */
function ownerOf(histories: readonly RunHistory[], commandId = "release"): { readonly owner: RunHistory; readonly key: string } {
  const owner = histories.find((history) => released(history, commandId) >= 0);
  assert.ok(owner !== undefined, "a Run accepted the release");
  const [key] = scheduled({ ...owner, events: owner.events.slice(released(owner, commandId)) });
  assert.ok(key !== undefined, "that Run scheduled the attempt");
  return { owner, key };
}

test("a delayed effect released by an Update outlives the Update, a drain and its Worker, and answers the Run that scheduled it", bounded, async (t: TestContext) => {
  const gate = Promise.withResolvers<EffectResult>();
  const run = await held(await retryBeside("PT1S"), () => gate.promise);
  try {
    const resting = await run.runId();
    const answer = await run.release("release");
    assert.equal(answer.kind, "released");
    await until("the third call", () => run.keys.length, (calls) => calls === 3);
    assert.deepEqual(await run.release("release"), answer, "the Run answers a repeat the same");
    assert.deepEqual([await run.release("another"), (await run.snapshot()).holds], [{ kind: "over", commandId: "another" }, []]);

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
    const { owner, key } = ownerOf(histories);
    const runs = histories.map((history) => scheduled(history).filter((one) => one === key).length);
    t.diagnostic(`Runs and their schedules of the held key: ${JSON.stringify(runs)}; the next Run was ${next}`);
    assert.equal(scheduled(owner).filter((one) => one === key).length, 1, "one schedule under the original key");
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

test("a deadline withdraws a released effect whose handler hangs, what waited for it is told until then, and the Run then continues as new", bounded, async () => {
  const gate = Promise.withResolvers<EffectResult>();
  const run = await held(await retryBeside("PT1S", "PT20S"), () => gate.promise);
  try {
    const resting = await run.runId();
    assert.equal((await run.release("release")).kind, "released");
    await until("the third call", () => run.keys.length, (calls) => calls === 3);
    assert.equal((await run.client.command(run.id, completeTask("complete-U", "U", 1))).outcome, "committed");
    // The Run has to continue as new and waits for `Slow`, so it leaves `Quick` to the next one.
    const { waitingSteps } = await run.snapshot();
    assert.deepEqual([waitingSteps?.steps.map(({ occurrence: { elementId }, cause }) => [elementId, cause]), waitingSteps?.awaitedCalls.map(({ elementId }) => elementId)],
      [[["Quick", "calls"]], ["Slow"]]);
    await run.replaceEngine();
    assert.deepEqual((await run.snapshot()).waitingSteps, waitingSteps, "the next Worker tells the same, the date included");
    assert.equal(await run.runId(), resting);
    await until("the next Run", run.runId, (runId) => runId !== resting);
    const { view, holds } = await run.snapshot();
    assert.deepEqual([view?.openWaits.some((wait) => wait.id.elementId === "Slow"), holds, run.keys.length], [false, [], 3]);
    const { owner, key } = ownerOf((await chainHistories(environment.client, run.id)).toReversed());
    assert.ok(owner.events.some((event) => event.activityTaskCancelRequestedEventAttributes != null), "the Activity was withdrawn");
    assert.equal(scheduled(owner).filter((one) => one === key).length, 1);
    await replayClosedRuns(run.id, [owner]);
  } finally {
    gate.resolve(success);
    await run.stop();
  }
});

test("a step whose handler answers badly again is held under the next number, in every Run it is carried to, until a release brings a good answer", bounded, async () => {
  // The second bad answer comes from outside, past the check in the Activity, whose own answer is then too late.
  const outside = async (): Promise<EffectResult> => {
    await environment.client.activity.complete(Context.current().info.taskToken, unreadable);
    return success;
  };
  const run = await held(await retryBeside("PT1S"), outside, async () => success);
  try {
    assert.equal((await run.release("first")).kind, "released");
    const { holds: [second] } = await until("the second hold", run.snapshot, ({ holds }) => holds.some(({ number }) => number === 2));
    assert.ok(second !== undefined);
    assert.deepEqual([second.reason, second.received], ["answerUnreadable", "answer"]);
    assert.deepEqual([run.keys.length, await run.release("late")], [3, { kind: "over", commandId: "late" }]);

    const holding = await run.runId();
    assert.equal((await run.client.command(run.id, completeTask("complete-U", "U", 1))).outcome, "committed");
    await until("Quick", run.snapshot, ({ view }) => view?.openWaits.some((wait) => wait.id.elementId === "V") ?? false);
    assert.notEqual(await until("the next Run", run.runId, (runId) => runId !== holding), holding);
    assert.deepEqual([(await run.snapshot()).holds, run.keys.length], [[second], 3], "the other path went on and the hold with it");

    assert.equal((await run.release("second", second)).kind, "released");
    await until("the good answer", run.snapshot, ({ view }) => view?.openWaits.every((wait) => wait.id.elementId === "V") ?? false);
    assert.equal((await run.client.command(run.id, completeTask("complete-V", "V", 1))).outcome, "committed");
    assert.deepEqual([(await run.client.result(run.id)).kind, run.keys.length], [ResultKind.Ended, 4]);

    const histories = (await chainHistories(environment.client, run.id)).toReversed();
    const [first, last] = [ownerOf(histories, "first"), ownerOf(histories, "second")];
    assert.ok(histories.indexOf(first.owner) < histories.indexOf(last.owner));
    assert.equal(first.key, last.key);
    assert.equal(new Set(run.keys.slice(1)).size, 1, "every attempt after a release has the key of the one that was held");
    const holder = histories.findIndex((history) => scheduled(history).includes(first.key));
    assert.ok(holder >= 0 && holder < histories.indexOf(first.owner), "another Run than the one released had scheduled the refused attempt");
    await replayClosedRuns(run.id, histories);
  } finally {
    await run.stop();
  }
});

test("an instance ends beside a held step, and a release after its end is told so and calls no handler", bounded, async () => {
  const run = await held(await model(`<bpmn:parallelGateway id="Split"/><bpmn:endEvent id="Stop"><bpmn:terminateEventDefinition/></bpmn:endEvent>`,
    user("U"), retried("Slow", "PT1S"), flows(["Start", "Split"], ["Split", "U"], ["Split", "Slow"], ["Slow", "End"], ["U", "Stop"])));
  try {
    assert.equal((await run.client.command(run.id, completeTask("complete-U", "U", 1))).outcome, "committed");
    const result = await run.client.result(run.id);
    assert.deepEqual([result.kind, "status" in result && result.status], [ResultKind.Ended, "completed"]);
    assert.deepEqual([(await run.snapshot()).holds, await run.release("release"), run.keys.length],
      [[], { kind: "refused", code: "workflow-closed" }, 2]);
    await replayClosedRuns(run.id, await chainHistories(environment.client, run.id));
  } finally {
    await run.stop();
  }
});
