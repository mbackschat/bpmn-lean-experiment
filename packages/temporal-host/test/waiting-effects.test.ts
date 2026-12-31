/**
 * More open service steps than an instance has slots for, in the Workflow (`effect-slots.ts`): they commit and wait, one
 * that no Worker takes gives its slot back, and neither a hold, a release nor the next Run leaves a step waiting for ever.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { ActivityFailure, ApplicationFailure, TimeoutFailure, type ProtoFailure } from "@temporalio/client";

import type { CommandResult, HeldStep, HoldRelease, HostConfig, HostSnapshot } from "../src/host-contract.ts";
import type { EffectResult } from "../src/port.ts";
import { wireProgram } from "./fixtures/boundary-sequence.ts";
import { chainOf, hosted, resolutionOf, waitsAt } from "./fixtures/hosted-population.ts";
import { flows, timer, user } from "./fixtures/service-tasks.ts";
import { TemporalStandIn, inOrder } from "./temporal-stand-in.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { createRunProcess, unanswered, untaken } = await load("workflow-host") as typeof import("../src/workflow-host.ts");
const { unansweredFailure } = await load("handler-errors") as typeof import("../src/handler-errors.ts");
const { createEffectActivities } = await load("effect-activities") as typeof import("../src/effect-activities.ts");
const { kernelPort } = await load("kernel-port") as typeof import("../src/kernel-port.ts");
const { populationPort } = await load("population-port") as typeof import("../src/population-port.ts");
const { handlerQueue } = await load("handler-queue") as typeof import("../src/handler-queue.ts");
const { ProcessClient } = await load("client") as typeof import("../src/client.ts");

const minute = 60_000;
const hour = 60 * minute;
const success = { kind: "success", outputs: [] } as unknown as EffectResult;
const unreadable = { kind: "success", outputs: "no list" } as unknown as EffectResult;
const durable: HostConfig = { scheduling: "durable" as HostConfig["scheduling"], historyEventBudget: null };
const named = (prefix: string, count: number): readonly string[] => Array.from({ length: count }, (_, index) => `${prefix}${String(index + 1)}`);
const queueOf = (topic: string): string => handlerQueue("q", { protocol: "urn:bpmn-lean:effect-protocol:camunda-external-task-v1", operation: topic });

/** Where the steps of a `crowd` are, beside its User Task `U`: in its own Process, in a Subprocess that a Timer of five minutes interrupts, or in a Process it calls. */
type Place = "own" | "bounded" | "called";

/** An instance with the User Task `U` and `steps` External Tasks open, each of a topic of its own kind, and `Late` after `U` and after `steps` that are not its own. */
async function crowd(steps: Readonly<Record<string, string>>, answer: (elementId: string) => EffectResult | Promise<EffectResult> = () => success,
  unserved: readonly string[] = ["away"], place: Place = "own") {
  const task = ([id, topic]: readonly [string, string]): string => `<bpmn:serviceTask id="${id}" camunda:type="external" camunda:topic="${topic}"/>`;
  const tasks = Object.entries(steps).map(task).join("");
  const within = `<bpmn:startEvent id="Begin"/><bpmn:parallelGateway id="Each"/><bpmn:endEvent id="Left"/>${tasks}${
    flows(["Begin", "Each"], ...Object.keys(steps).flatMap((id) => [["Each", id], [id, "Left"]] as const)).replaceAll('id="F', 'id="G')}`;
  const own = '<bpmn:parallelGateway id="Fork"/>' + user("U") + task(["Late", "here"]);
  const always = [["Start", "Fork"], ["Fork", "U"], ["U", "Late"], ["Late", "End"]] as const;
  const programs: Readonly<Record<Place, () => ReturnType<typeof wireProgram>>> = {
    own: () => wireProgram("message", [], own + tasks + flows(...always, ...Object.keys(steps).flatMap((id) => [["Fork", id], [id, "End"]] as const))),
    bounded: () => wireProgram("message", [], `${own}<bpmn:subProcess id="Trip">${within}</bpmn:subProcess>
      <bpmn:boundaryEvent id="Deadline" attachedToRef="Trip">${timer("PT5M")}</bpmn:boundaryEvent>${flows(...always, ["Fork", "Trip"], ["Trip", "End"], ["Deadline", "Late"])}`),
    called: () => wireProgram("message", [], `${own}<bpmn:callActivity id="Call" calledElement="Child"/>${flows(...always, ["Fork", "Call"], ["Call", "Late"])}`, null,
      { beside: `<bpmn:process id="Child" isExecutable="true" camunda:historyTimeToLive="P1D">${within}</bpmn:process>` }),
  };
  const program = await programs[place]();
  /** `rolls`: the server suggests to continue as new; `late`: no Worker takes a Workflow Task. */
  const state = { rolls: false, late: false };
  const calls: { readonly elementId: string; readonly key: string; readonly at: number }[] = [];
  const temporal: TemporalStandIn = new TemporalStandIn({
    workflows: { runProcess: createRunProcess(kernelPort, populationPort) },
    // Each Activity counts as old enough to give its step back, since the Worker's clock is not the stand-in's.
    activities: createEffectActivities({ timeoutMs: 24 * hour, handler: ({ occurrence: { elementId } }, { idempotencyKey }) => {
      calls.push({ elementId, key: idempotencyKey, at: temporal.now });
      return Promise.resolve(answer(elementId));
    } }, 0),
    scheduler: { ...inOrder, suggests: () => state.rolls, pick: (open) => state.late ? Math.max(0, open.findIndex(({ timer: waits }) => waits)) : inOrder.pick(open) },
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
  const started = await send(() => client.start({ workflowId: "W", program, config: durable, start: { kind: "start", commandId: "start", instanceId: "W", variables: [] } }));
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
    cancel: (): Promise<CommandResult> => send(() => client.command("W", { kind: "cancelInstance", commandId: "cancel", processInstanceId: "W", externallyTerminated: true })),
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
  assert.ok(run.snapshot().slots.givenBack.length >= 32 && run.snapshot().slots.givenBack.every(({ sinceMs }) => sinceMs !== null && sinceMs >= from && sinceMs <= from + 10 * minute));
});

test("an instance with unserved steps alone still continues as new, since each slot that comes back counts as progress", async () => {
  const run = await crowd(all("away", ["A1"]));
  run.state.rolls = true;
  await run.pass(3 * hour);
  assert.ok(run.temporal.run("W")!.ordinal >= 3, "the second Run took nothing but its own slot back");
});

test("a handler that always throws ends its run after five errors though its slot came back after each, also in the next Run", async () => {
  const run = await crowd({ S: "here" }, () => {
    run.temporal.stopPolling(queueOf("here"));
    throw new Error("always");
  });
  for (let hours = 0; hours < 14; hours += 1) {
    run.state.rolls = hours === 1;
    await run.pass(hour + minute);
    run.temporal.startPolling(queueOf("here"));
    await run.pass(1);
  }
  const perKey = new Map<string, number>();
  for (const { key } of run.calls) perKey.set(key, (perKey.get(key) ?? 0) + 1);
  assert.deepEqual([...perKey.values()], [5, 5, 5], "the three runs an External Task has, as with a Worker that is always there");
  assert.ok(run.temporal.run("W")!.ordinal > 1);
  await run.pass(2 * hour);
  assert.deepEqual([run.calls.length, run.under(), run.snapshot().slots], [15, 0, { waiting: 0, givenBack: [] }], "its incident is open");
});

test("a step nobody took reads as untaken since its first turn though the engine's Worker was away when its slot came back, and one that was taken says so", async () => {
  const run = await crowd({ A1: "away", S1: "here" }, () => {
    run.temporal.stopPolling(queueOf("here"));
    throw new Error("once");
  });
  const from = run.temporal.now;
  await run.pass(hour - 1);
  run.state.late = true;
  await run.pass(3_000);
  run.state.late = false;
  await run.pass(hour + minute);
  const [never, once] = run.snapshot().slots.givenBack;
  assert.deepEqual([never?.occurrence.elementId, never?.sinceMs, never?.taken], ["A1", from, false]);
  assert.deepEqual([once?.occurrence.elementId, once?.taken], ["S1", true]);
  assert.ok(once?.sinceMs != null && once.sinceMs >= from + 1_000 && once.sinceMs < from + 4_000, "since the attempt after the one a Worker had");
});

/** Ends the call of a handler as one whose time was over, which its Worker judges alike (`handler-errors.test.ts`). */
const noAnswer = (): Promise<never> => Promise.reject(unansweredFailure(30_000, 0));

test("a step whose handler never answers goes back to the line under the same key and is no untaken step, and its handler's errors stay counted", async () => {
  let calls = 0;
  const run = await crowd({ S: "here" }, () => {
    calls += 1;
    if (calls === 3) return noAnswer();
    throw new Error("always");
  });
  await run.pass(minute);
  const perKey = [...Map.groupBy(run.calls, ({ key }) => key).values()].map(({ length }) => length);
  assert.deepEqual(perKey, [3 + 3, 5, 5], "two errors were counted before, so the third after it ends the run");
  assert.deepEqual([run.snapshot().holds, run.under()], [[], 0], "its incident is open, and nothing is held");
});

test("a Run that must continue as new does so once a handler that never answers gave its step back, and the next one calls it again", async () => {
  const waiting: ((answer: EffectResult | Promise<never>) => void)[] = [];
  const run = await crowd({ S: "here" }, () => new Promise((resolve) => { waiting.push(resolve); }));
  run.state.rolls = true;
  await run.pass(2 * hour);
  assert.deepEqual([run.temporal.run("W")!.ordinal, run.calls.length], [1, 1], "a call that has its time is never ended or repeated");
  waiting[0]!(Promise.reject(new Error("own")));
  await run.pass(minute);
  waiting[1]!(noAnswer());
  await run.pass(0);
  run.state.rolls = false;
  await run.pass(1);
  assert.equal(run.temporal.run("W")!.ordinal, 2);
  assert.deepEqual([new Set(run.calls.map(({ key }) => key)).size, run.calls.length, run.under()], [1, 3, 1]);
  assert.deepEqual(run.snapshot().slots.givenBack.map(({ sinceMs, taken }) => [sinceMs, taken]), [[null, true]]);
  assert.deepEqual(run.temporal.run("W")!.scheduled.filter(([name]) => name === "executeEffect").map(([, args]) => (args as readonly unknown[])[1]), [1], "with the count");
  waiting[2]!(success);
  await run.pass(1);
  assert.deepEqual([run.under(), run.snapshot().slots], [0, { waiting: 0, givenBack: [] }]);
});

test("thirty-two steps whose handler never answers let a new step go first once they gave their slots back", async () => {
  const waiting: (() => void)[] = [];
  const run = await crowd(all("here", named("S", 32)), (elementId) => elementId === "Late" ? success
    : new Promise((resolve) => { waiting.push(() => { resolve(noAnswer()); }); }));
  assert.equal((await run.complete()).outcome, "committed");
  assert.deepEqual([run.under(), run.snapshot().slots.waiting], [32, 1]);
  waiting[0]!();
  await run.pass(1);
  assert.deepEqual([run.called().slice(32), run.under()], [["Late", "S1"], 32]);
});

test("steps that an interrupting boundary event ends give their slots back at once, and those in the line leave it", async () => {
  const run = await crowd(all("away", named("A", 40)), () => success, ["away"], "bounded");
  assert.deepEqual([run.under(), run.snapshot().slots.waiting], [32, 8]);
  await run.pass(5 * minute);
  assert.deepEqual([run.called(), run.under(), run.snapshot().slots], [["Late"], 0, { waiting: 0, givenBack: [] }]);
});

test("an instance with more open steps than slots can be cancelled, and none of them starts after that", async () => {
  const run = await crowd(all("away", named("A", 40)));
  assert.equal((await run.cancel()).outcome, "committed");
  assert.deepEqual([run.temporal.run("W")!.status, run.under(), run.called()], ["COMPLETED", 0, []]);
});

test("forty steps of a called Process share the slots of the instance that called it", async () => {
  const waiting: (() => void)[] = [];
  const run = await crowd(all("here", named("S", 40)), (elementId) => elementId === "Late" ? success
    : new Promise((resolve) => { waiting.push(() => { resolve(success); }); }), [], "called");
  assert.deepEqual([run.calls.length, run.snapshot().slots.waiting], [32, 8]);
  while (waiting.length > 0) {
    waiting.shift()!();
    await run.pass(1);
  }
  assert.deepEqual([new Set(run.called()).size, run.calls.length, run.called().at(-1)], [41, 41, "Late"], "each once, and then what comes after the call");
});

test("a released step goes to the end of the line", async () => {
  const done: (() => void)[] = [];
  const run = await crowd(all("here", named("S", 40)), (elementId) => elementId === "S1" && done.length === 0 ? unreadable
    : new Promise((resolve) => { done.push(() => { resolve(success); }); }));
  assert.deepEqual([run.calls.length, run.snapshot().slots.waiting], [33, 7]);
  await run.pass(1);
  assert.equal((await run.release(run.snapshot().holds[0]!)).kind, "released");
  for (let next = 0; next < 8; next += 1) {
    done[next]!();
    await run.pass(1);
  }
  assert.deepEqual(run.called().slice(33), [...named("S", 40).slice(33), "S1"]);
});

test("a new step whose Worker runs waits ten minutes at most beside a hundred and fifty that nobody serves and that had their turn, after a Run change too", async () => {
  const run = await crowd(all("away", named("A", 150)));
  await run.pass(8 * hour);
  run.state.rolls = true;
  const from = run.temporal.run("W")!.ordinal;
  await run.pass(2 * hour);
  run.state.rolls = false;
  await run.pass(2 * hour);
  assert.ok(run.temporal.run("W")!.ordinal > from);
  assert.equal(run.snapshot().slots.givenBack.length, 150, "each had its turn");
  assert.equal((await run.complete()).outcome, "committed");
  await run.pass(10 * minute);
  assert.deepEqual(run.called(), ["Late"]);
});

test("a released step starts at once in a Run that must continue as new and waits for another, though no other step does", async () => {
  const done = new Map<string, () => void>();
  const run = await crowd(all("here", ["S1", "S2"]), (elementId) => elementId === "S1" && !done.has("S2") ? unreadable
    : new Promise((resolve) => { done.set(elementId, () => { resolve(success); }); }));
  assert.deepEqual([run.called(), run.snapshot().holds.length], [["S1", "S2"], 1]);
  run.state.rolls = true;
  assert.equal((await run.complete()).outcome, "committed");
  assert.equal((await run.release(run.snapshot().holds[0]!)).kind, "released");
  assert.deepEqual([run.called(), run.temporal.run("W")!.ordinal], [["S1", "S2", "S1"], 1], "Late waits for the next Run");
  done.get("S2")!();
  await run.pass(minute / 2);
  assert.equal(run.temporal.run("W")!.ordinal, 1, "the Run hears the answer of the attempt it scheduled");
  run.state.rolls = false;
  done.get("S1")!();
  await run.pass(1);
  assert.deepEqual([run.called(), run.temporal.run("W")!.ordinal], [["S1", "S2", "S1", "Late"], 2]);
});

test("in a Run that must continue as new a released step has the next slot that comes free, and each release starts one attempt", async () => {
  const done: (() => void)[] = [];
  const run = await crowd(all("here", named("S", 40)), (elementId) => elementId === "S1" && done.length < 33 ? unreadable
    : new Promise((resolve) => { done.push(() => { resolve(success); }); }));
  assert.deepEqual([run.calls.length, run.under(), run.snapshot().slots.waiting], [33, 32, 7]);
  const [held] = run.snapshot().holds;
  run.state.rolls = true;
  assert.equal((await run.complete()).outcome, "committed");
  assert.equal((await run.release(held!)).kind, "released");
  assert.equal(run.calls.length, 33, "no slot is free");
  for (const end of done.slice(0, 3)) {
    end();
    await run.pass(1);
  }
  assert.deepEqual(run.called().slice(33), ["S1"], "the two other slots stay empty");
  const [again] = run.snapshot().holds;
  assert.deepEqual([again?.number, run.temporal.run("W")!.ordinal], [2, 1]);
});

test("a released step that no Worker takes keeps a Run that must continue as new for one loan and no longer", async () => {
  const run = await crowd({ S1: "here" }, () => unreadable);
  run.temporal.stopPolling(queueOf("here"));
  run.state.rolls = true;
  assert.equal((await run.release(run.snapshot().holds[0]!)).kind, "released");
  await run.pass(hour - 1);
  assert.deepEqual([run.temporal.run("W")!.ordinal, run.under()], [1, 1]);
  run.state.rolls = false;
  await run.pass(1);
  assert.deepEqual([run.temporal.run("W")!.ordinal, run.under(), run.snapshot().slots.givenBack.length], [2, 1, 1]);
});

test("an untaken Activity had an attempt before if the server names its end or if it left a count, so no count is lost with a server that names none", () => {
  const ended = (details: unknown, failure?: ProtoFailure, timeout: "SCHEDULE_TO_START" | "START_TO_CLOSE" = "SCHEDULE_TO_START"): ActivityFailure => {
    const cause = new TimeoutFailure("activity timeout", details, timeout);
    if (failure !== undefined) cause.failure = failure;
    return new ActivityFailure("Activity task failed", "executeEffect", "1", "TIMEOUT", undefined, cause);
  };
  const named: ProtoFailure = { cause: { message: "the attempt before" } };
  const cases = [ended({ handlerErrors: 3 }, named), ended({ handlerErrors: 3 }), ended({ handlerErrors: 3 }, {}), ended(undefined, named), ended(undefined, {}), ended({ handlerErrors: 3 }, named, "START_TO_CLOSE")];
  assert.deepEqual(cases.map(untaken), [{ handlerErrors: 3 }, { handlerErrors: 3 }, { handlerErrors: 3 }, { handlerErrors: 0 }, { handlerErrors: null }, null]);
});

test("an Activity ends for lack of an answer only by the Worker's own word, whatever else its failure is", () => {
  const ended = (cause: Error): ActivityFailure => new ActivityFailure("Activity task failed", "executeEffect", "1", "NON_RETRYABLE_FAILURE", undefined, cause);
  const cases = [unansweredFailure(30_000, 3), ApplicationFailure.nonRetryable("another", "HostRefusal", { handlerErrors: 3 }), new TimeoutFailure("activity timeout", { handlerErrors: 3 }, "START_TO_CLOSE")];
  assert.deepEqual(cases.map((cause) => unanswered(ended(cause))), [{ handlerErrors: 3 }, null, null]);
  assert.deepEqual(unanswered(ended(ApplicationFailure.nonRetryable("without a count", unansweredFailure(1, 0).type))), { handlerErrors: 0 });
});

test("an instance with more open steps than slots that owes a Signal takes the next one after it, and the steps that brings wait in the line", async () => {
  const task = (id: string): string => `<bpmn:serviceTask id="${id}" camunda:type="external" camunda:topic="away"/>`;
  const event = (element: string, id: string, definition: string): string => `<bpmn:${element} id="${id}"><bpmn:${definition}/></bpmn:${element}>`;
  const [before, after] = [named("S", 33), named("T", 3)];
  const world = await hosted(await wireProgram("message", ["N"], [`<bpmn:parallelGateway id="Fork"/><bpmn:parallelGateway id="Then"/>`,
    ...[...before, ...after].map(task), event("intermediateCatchEvent", "First", `messageEventDefinition id="FirstD" messageRef="N"`),
    event("intermediateCatchEvent", "Go", `signalEventDefinition id="GoD" signalRef="G"`),
    ...["Throw", "Again"].map((id) => event("intermediateThrowEvent", id, `signalEventDefinition id="${id}D" signalRef="S"`)),
    flows(["Start", "Fork"], ...before.flatMap((id) => [["Fork", id], [id, "End"]] as const), ["Fork", "First"], ["First", "Throw"], ["Throw", "End"],
      ["Fork", "Go"], ["Go", "Again"], ["Again", "Then"], ...after.flatMap((id) => [["Then", id], [id, "End"]] as const))].join(""), "S",
  { key: "Wide", beside: `<bpmn:signal id="G" name="G"/>` }), { config: durable, unserved: [queueOf("away")] });
  const { temporal, broadcast, deliver, answer, holds } = world;
  const waiting = (): readonly number[] => {
    const { slots } = JSON.parse((temporal.peek(chainOf("R"), "hostView", 0) as { readonly text: string }).text) as HostSnapshot;
    return [temporal.run(chainOf("R"))!.pending.size, slots.waiting];
  };
  const deliveries = (): number => temporal.history.filter((event) => event.startsWith(`populationDeliver ${chainOf("R")}`)).length;
  assert.deepEqual(waiting(), [32, 1]);
  let on = false;
  holds(({ label }) => !on && label.startsWith(`populationDeliver ${chainOf("R")}`));
  const sent = broadcast("go", "G");
  const own = deliver("R", "First", "N");
  assert.ok(await temporal.settle(() => own.answer !== undefined, { limit: 2_000 }));
  on = true;
  // The Signal thrown first is what `L` waited for; that of the delivery finds nobody.
  assert.deepEqual((resolutionOf(await answer(sent)) as { readonly entries: readonly { readonly target: { readonly processInstanceId: string } }[] })
    .entries.map(({ target }) => target.processInstanceId), ["R"]);
  assert.ok(waitsAt(temporal, "L", "Last"));
  assert.deepEqual([deliveries(), waiting(), temporal.run(chainOf("R"))!.taskFailure], [2, [32, 4], null]);
});
