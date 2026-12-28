/**
 * More open service steps than an instance has slots for, in the Workflow (`effect-slots.ts`): they commit and wait, one
 * that no Worker takes gives its slot back, and neither a hold, a release nor the next Run leaves a step waiting for ever.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { HandlerRequest } from "../src/handler-contract.ts";
import type { CommandResult, HeldStep, HoldRelease, HostConfig, HostSnapshot } from "../src/host-contract.ts";
import type { EffectResult } from "../src/port.ts";
import { flows, model, user } from "./fixtures/service-tasks.ts";
import { TemporalStandIn, inOrder } from "./temporal-stand-in.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { createRunProcess } = await load("workflow-host") as typeof import("../src/workflow-host.ts");
const { createHostActivities } = await load("activities") as typeof import("../src/activities.ts");
const { kernelPort } = await load("kernel-port") as typeof import("../src/kernel-port.ts");
const { populationPort } = await load("population-port") as typeof import("../src/population-port.ts");
const { handlerQueue } = await load("handler-queue") as typeof import("../src/handler-queue.ts");
const { ProcessClient } = await load("client") as typeof import("../src/client.ts");

const minute = 60_000;
const hour = 60 * minute;
const success = { kind: "success", outputs: [] } as unknown as EffectResult;
const unreadable = { kind: "success", outputs: "no list" } as unknown as EffectResult;
const named = (prefix: string, count: number): readonly string[] => Array.from({ length: count }, (_, index) => `${prefix}${String(index + 1)}`);
const queueOf = (topic: string): string => handlerQueue("q", { protocol: "urn:bpmn-lean:effect-protocol:camunda-external-task-v1", operation: topic });

/** An instance with the User Task `U` and `steps` External Tasks open, each of a topic of its own kind, and `Late` after `U`. */
async function crowd(steps: Readonly<Record<string, string>>, answer: (elementId: string) => EffectResult | Promise<EffectResult> = () => success, unserved: readonly string[] = ["away"]) {
  const task = ([id, topic]: readonly [string, string]): string => `<bpmn:serviceTask id="${id}" camunda:type="external" camunda:topic="${topic}"/>`;
  const program = await model('<bpmn:parallelGateway id="Fork"/>', user("U"), task(["Late", "here"]), ...Object.entries(steps).map(task),
    flows(["Start", "Fork"], ["Fork", "U"], ["U", "Late"], ["Late", "End"], ...Object.keys(steps).flatMap((id) => [["Fork", id], [id, "End"]] as const)));
  const state = { rolls: false };
  const calls: { readonly elementId: string; readonly key: string; readonly at: number }[] = [];
  const temporal: TemporalStandIn = new TemporalStandIn({
    workflows: { runProcess: createRunProcess(kernelPort, populationPort) },
    activities: createHostActivities({ scriptTimeoutMs: 1_000, effects: ({ occurrence: { elementId } }: HandlerRequest, { idempotencyKey }) => {
      calls.push({ elementId, key: idempotencyKey, at: temporal.now });
      return Promise.resolve(answer(elementId));
    } }),
    scheduler: { ...inOrder, suggests: () => state.rolls },
  });
  for (const topic of unserved) temporal.stopPolling(queueOf(topic));
  const client = new ProcessClient(temporal.client(), "q");
  const quiet = (): Promise<boolean> => temporal.settle(undefined, { patient: false });
  const send = async <A>(call: () => Promise<A>): Promise<A> => {
    let answered: { readonly value: A } | { readonly error: unknown } | null = null;
    void temporal.as("a client", call).then((value) => { answered = { value }; }, (error: unknown) => { answered = { error }; });
    await quiet();
    const settled = answered as { readonly value: A } | { readonly error: unknown } | null;
    assert.ok(settled !== null, "the call is answered without time passing");
    if ("error" in settled) throw settled.error;
    return settled.value;
  };
  const config: HostConfig = { scheduling: "durable" as HostConfig["scheduling"], effectStartToCloseMs: minute, historyEventBudget: null };
  const started = await send(() => client.start({ workflowId: "W", program, config, start: { kind: "start", commandId: "start", instanceId: "W", variables: [] } }));
  assert.deepEqual([started.outcome, started.code], ["committed", null]);
  return {
    temporal, state, calls,
    called: (): readonly string[] => calls.map(({ elementId }) => elementId),
    snapshot: (): HostSnapshot => {
      assert.equal(temporal.run("W")!.taskFailure, null, "no Workflow Task fails");
      return JSON.parse((temporal.peek("W", "hostView", 0) as { readonly text: string }).text) as HostSnapshot;
    },
    /** The steps whose Activity stands or runs now. */
    under: (): number => temporal.run("W")!.pending.size,
    complete: (): Promise<CommandResult> => send(() => client.command("W", { kind: "command", commandId: "complete U",
      occurrence: { processInstanceId: "W", elementId: "U", activation: 1 }, action: { kind: "completeUserTask", values: [] } })),
    release: (step: HeldStep) => send(() => {
      const release: HoldRelease = { life: temporal.run("W")!.info.firstExecutionRunId, number: step.number, occurrence: step.occurrence, commandId: "release" };
      return client.release("W", release, Infinity);
    }),
    pass: async (ms: number): Promise<void> => {
      let over = false;
      temporal.after(ms, "the test", "the test waited", () => { over = true; });
      assert.ok(await temporal.settle(() => over));
      await quiet();
    },
  };
}

const all = (topic: string, ids: readonly string[]): Record<string, string> => Object.fromEntries(ids.map((id) => [id, topic]));

test("forty steps opened in one commit all run, never more than thirty-two at a time", async () => {
  let running = 0;
  let most = 0;
  const waiting: (() => void)[] = [];
  const run = await crowd(all("here", named("S", 40)), () => new Promise((resolve) => {
    running += 1;
    most = Math.max(most, running);
    waiting.push(() => { running -= 1; resolve(success); });
  }));
  assert.deepEqual([run.calls.length, run.under(), run.snapshot().slots.waiting], [32, 32, 8]);
  while (waiting.length > 0) {
    waiting.shift()!();
    await run.pass(1);
  }
  assert.deepEqual([new Set(run.called()).size, run.calls.length, most, run.snapshot().slots.waiting], [40, 40, 32, 0]);
});

test("a step whose answer commits nothing leaves its slot to one that waits, and its release waits for a slot like any other", async () => {
  const done: (() => void)[] = [];
  const run = await crowd(all("here", named("S", 33)), (elementId) => elementId === "S1" && done.length === 0 ? unreadable
    : new Promise((resolve) => { done.push(() => { resolve(success); }); }));
  const [held] = run.snapshot().holds;
  assert.equal(held?.occurrence.elementId, "S1");
  assert.deepEqual([run.calls.length, run.under(), run.snapshot().slots.waiting], [33, 32, 0], "nothing committed, and the last step started");
  assert.equal((await run.release(held!)).kind, "released");
  assert.deepEqual([run.calls.length, run.under(), run.snapshot().slots.waiting, run.snapshot().holds], [33, 32, 1, []]);
  done[0]!();
  await run.pass(1);
  assert.deepEqual(run.called().filter((id) => id === "S1").length, 2, "the released step has the slot that came free");
});

test("a step whose Worker runs starts after ten minutes though thirty-two that nobody serves had every slot, and they get their turn once a Worker comes", async () => {
  const away = named("A", 40);
  const run = await crowd(all("away", away));
  assert.deepEqual([run.under(), run.snapshot().slots], [32, { waiting: 8, givenBack: [] }]);
  assert.equal((await run.complete()).outcome, "committed");
  await run.pass(10 * minute - 1);
  assert.deepEqual([run.called(), run.under(), run.snapshot().slots.waiting], [[], 32, 9]);
  await run.pass(1);
  await run.pass(10 * minute);
  assert.deepEqual(run.called(), ["Late"], "the eight before it in the line had ten minutes, too");
  run.temporal.startPolling(queueOf("away"));
  await run.pass(1);
  assert.deepEqual([new Set(run.called()).size, run.calls.length, run.snapshot().slots], [41, 41, { waiting: 0, givenBack: [] }], "each once");
});

test("twenty-four slots are lent for an hour, so few unserved steps rarely wake their instance, and the snapshot says since when each is untaken", async () => {
  const run = await crowd(all("away", named("A", 25)));
  const from = run.temporal.now;
  await run.pass(10 * minute);
  const [short, ...others] = run.snapshot().slots.givenBack;
  assert.deepEqual([others, short?.sinceMs, run.under()], [[], from, 25], "the one beyond them stands again at once");
  await run.pass(50 * minute);
  assert.equal(run.snapshot().slots.givenBack.length, 25);
  assert.ok(run.snapshot().slots.givenBack.every(({ sinceMs }) => sinceMs === from), "since its first turn, however many it had");
  run.temporal.startPolling(queueOf("away"));
  await run.pass(1);
  assert.equal(new Set(run.calls.map(({ key }) => key)).size, 25);
  assert.equal(run.calls.length, 25);
});

test("a Run that must continue as new waits an hour at most for a step nobody serves, and the next one knows who had a turn", async () => {
  const run = await crowd(all("away", named("A", 33)));
  const from = run.temporal.now;
  await run.pass(10 * minute);
  assert.equal(run.temporal.run("W")!.ordinal, 1);
  run.state.rolls = true;
  assert.equal((await run.complete()).outcome, "committed");
  await run.pass(50 * minute - 1);
  assert.deepEqual([run.temporal.run("W")!.ordinal, run.called()], [1, []], "it starts nothing more meanwhile");
  run.state.rolls = false;
  await run.pass(1);
  assert.equal(run.temporal.run("W")!.ordinal, 2);
  assert.deepEqual(run.called(), ["Late"], "which had no turn yet and so goes first");
  assert.ok(run.snapshot().slots.givenBack.length >= 32 && run.snapshot().slots.givenBack.every(({ sinceMs }) => sinceMs >= from && sinceMs <= from + 10 * minute));
});

test("an instance with unserved steps alone still continues as new, since each slot that comes back counts as progress", async () => {
  const run = await crowd(all("away", ["A1"]));
  run.state.rolls = true;
  await run.pass(3 * hour);
  assert.ok(run.temporal.run("W")!.ordinal >= 3, "the second Run took nothing but its own slot back");
});
