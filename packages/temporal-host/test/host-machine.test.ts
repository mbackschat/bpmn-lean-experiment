/**
 * The host's decisions over kernel host views: what to arm, start, evaluate and withdraw, the order in which host
 * arrivals reach the kernel, and how one input is applied. The views are `Kernel.Run.hostViewJson` output; the
 * kernel itself is replaced by a port whose states are those views, since the decisions read nothing else.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { HostView, KernelPort, ScriptSource, StepResult, WaitView } from "../src/port.ts";
import * as views from "./fixtures/host-views.ts";

const machine = await import(new URL("../dist/host-machine.js", import.meta.url).href) as
  typeof import("../src/host-machine.ts");
const { EffectResultKind, Route } = await import(new URL("../dist/port.js", import.meta.url).href) as
  typeof import("../src/port.ts");

const nothingLive = { timers: new Set<string>(), effects: new Set<string>() };
const noScripts = (): ScriptSource | null => null;
const now = 1_000;

test("a start that opens an effect wait starts one Activity keyed by the effect occurrence, its failures and its retries", () => {
  const plan = machine.planHost(views.effectOpen, nothingLive, noScripts, true, now);
  const wait = views.effectOpen.openWaits[0]!;
  assert.deepEqual(plan.startEffects, [{
    key: machine.effectKey(wait.id, 0, null),
    occurrence: wait.id,
    protocol: views.effectOf(wait)!.protocol,
    operation: views.effectOf(wait)!.operation,
    arguments: views.effectOf(wait)!.arguments,
    failures: 0,
  }]);
  assert.deepEqual([plan.armTimers, plan.cancelTimers, plan.evaluateScripts, plan.cancelEffects], [[], [], [], []]);
});

test("a live effect is not started twice", () => {
  const key = machine.effectKey(views.effectOpen.openWaits[0]!.id, 0, null);
  const plan = machine.planHost(views.effectOpen, { timers: new Set(), effects: new Set([key]) }, noScripts, true, now);
  assert.deepEqual(plan.startEffects, []);
});

test("a draining host starts no effect but still withdraws one", () => {
  const live = { timers: new Set<string>(), effects: new Set(["effect:stale"]) };
  const plan = machine.planHost(views.effectOpen, live, noScripts, false, now);
  assert.deepEqual(plan.startEffects, []);
  assert.deepEqual(plan.cancelEffects, ["effect:stale"]);
});

test("an incident wait starts nothing, and the retried effect is a new Activity", () => {
  const first = machine.effectKey(views.effectOpen.openWaits[0]!.id, 0, null);
  const incident = machine.planHost(views.incidentOpen, { timers: new Set(), effects: new Set([first]) }, noScripts, true, now);
  assert.deepEqual(incident.startEffects, []);
  assert.deepEqual(incident.cancelEffects, [first]);
  const retried = machine.planHost(views.effectRetried, nothingLive, noScripts, true, now);
  assert.equal(retried.startEffects.length, 1);
  assert.notEqual(retried.startEffects[0]!.key, first);
  assert.equal(retried.startEffects[0]!.failures, 1);
});

test("a failed run of an effect's job leaves its next run as a new Activity", () => {
  const first = machine.effectKey(views.effectOpen.openWaits[0]!.id, 0, null);
  const next = machine.planHost(views.effectFailedRun, nothingLive, noScripts, true, now);
  assert.equal(next.startEffects.length, 1);
  assert.notEqual(next.startEffects[0]!.key, first);
  assert.equal(next.startEffects[0]!.key, machine.effectKey(views.effectOpen.openWaits[0]!.id, 0, 2));
});

test("an effect's run that a retry cycle moved is a timer until its due time and an Activity from then on", () => {
  const key = machine.effectKey(views.effectOpen.openWaits[0]!.id, 0, 1);
  const waiting = machine.planHost(views.effectFailedRunDue, nothingLive, noScripts, true, 60_999);
  assert.deepEqual([waiting.awaitDue, waiting.startEffects], [[{ key, dueMs: 61_000 }], []]);
  const due = machine.planHost(views.effectFailedRunDue, nothingLive, noScripts, true, 61_000);
  assert.deepEqual([due.awaitDue, due.startEffects.map((request) => request.key)], [[], [key]]);
  const live = { timers: new Set([key]), effects: new Set<string>() };
  const kept = machine.planHost(views.effectFailedRunDue, live, noScripts, true, 60_999);
  assert.deepEqual([kept.awaitDue, kept.cancelTimers], [[], []], "a live one is neither armed again nor withdrawn");
  assert.deepEqual(machine.planHost(views.completed, live, noScripts, true, 60_999).cancelTimers, [key], "it goes with its wait");
});

test("a run under way or answered stays the host's when the clock reads less than its due time again, until its wait is gone", () => {
  const key = machine.effectKey(views.effectOpen.openWaits[0]!.id, 0, 1);
  const live = { timers: new Set<string>(), effects: new Set([key]) };
  for (const starts of [true, false]) {
    const kept = machine.planHost(views.effectFailedRunDue, live, noScripts, starts, 60_999);
    assert.deepEqual([kept.cancelEffects, kept.awaitDue, kept.startEffects], [[], [], []], starts ? "not draining" : "draining");
  }
  assert.deepEqual(machine.planHost(views.completed, live, noScripts, true, 60_999).cancelEffects, [key]);
});

test("a draining host arms no timer for a due time and keeps the one it has", () => {
  const key = machine.effectKey(views.effectOpen.openWaits[0]!.id, 0, 1);
  assert.deepEqual(machine.planHost(views.effectFailedRunDue, nothingLive, noScripts, false, now).awaitDue, []);
  assert.deepEqual(machine.planHost(views.effectFailedRunDue, { timers: new Set([key]), effects: new Set() }, noScripts, false, now).cancelTimers, []);
});

test("a timer wait arms one durable timer keyed by occurrence and deadline; command and user waits arm nothing", () => {
  const plan = machine.planHost(views.boundedTask, nothingLive, noScripts, true, now);
  const deadline = views.boundedTask.openWaits[1]!;
  assert.deepEqual(plan.armTimers, [{ key: machine.timerKey(deadline.id, 1000), timer: deadline.id, deadlineMs: 1000 }]);
  assert.deepEqual(plan.startEffects, []);
});

test("a cancelled occurrence withdraws its boundary timer", () => {
  const armed = machine.timerKey(views.boundedTask.openWaits[1]!.id, 1000);
  const plan = machine.planHost(views.boundedTaskCompleted, { timers: new Set([armed]), effects: new Set() }, noScripts, true, now);
  assert.deepEqual(plan.cancelTimers, [armed]);
  assert.deepEqual(plan.armTimers, []);
});

test("a deadline that cancels an effect occurrence withdraws its Activity and its own fired timer", () => {
  const before = machine.planHost(views.effectUnderDeadline, nothingLive, noScripts, true, now);
  const live = {
    timers: new Set(before.armTimers.map((timer) => timer.key)),
    effects: new Set(before.startEffects.map((effect) => effect.key)),
  };
  const after = machine.planHost(views.deadlineWon, live, noScripts, true, now);
  assert.deepEqual(after.cancelEffects, [...live.effects]);
  assert.deepEqual(after.cancelTimers, [...live.timers]);
});

test("only a wait the host ends is work of its own, whose key names the attempt and whose due time says when", () => {
  const work = (view: HostView) => view.openWaits.map((wait) => machine.hostWork(wait));
  const [, deadline] = views.boundedTask.openWaits;
  assert.deepEqual(work(views.boundedTask), [null, { kind: machine.WorkKind.Timer, key: machine.timerKey(deadline!.id, 1000), dueMs: 1000 }]);
  assert.deepEqual([work(views.incidentOpen), work(views.messageOpen)], [[null], [null]]);
  const due = views.effectFailedRunDue.openWaits[0]!;
  assert.deepEqual(work(views.effectFailedRunDue),
    [{ kind: machine.WorkKind.Effect, key: machine.effectKey(due.id, 0, 1), dueMs: 61_000, effect: views.effectOf(due) }]);
  assert.equal(machine.hostWork({ ...due, ends: { by: "write" } }), null);
});

test("a delivery wait needs no host work", () => {
  const plan = machine.planHost(views.messageOpen, nothingLive, noScripts, true, now);
  assert.deepEqual(plan, { armTimers: [], awaitDue: [], cancelTimers: [], startEffects: [], evaluateScripts: [], cancelEffects: [] });
});

test("a Script Task's effect is evaluated, with the effect's arguments as its read-only context", () => {
  const script: ScriptSource = { format: "javascript", source: "price * 2", resultVariable: "total", resultBounds: { textBytes: 8_192, canonicalBytes: 16_384 } };
  const scriptOf = (wait: WaitView): ScriptSource | null => wait.id.elementId === "Script_Total" ? script : null;
  const plan = machine.planHost(views.scriptOpen, nothingLive, scriptOf, true, now);
  const wait = views.scriptOpen.openWaits[0]!;
  assert.deepEqual(plan.startEffects, []);
  assert.deepEqual(plan.evaluateScripts, [{
    key: machine.effectKey(wait.id, 0, null),
    occurrence: wait.id,
    script,
    context: views.effectOf(wait)!.arguments,
  }]);
});

test("a completed instance withdraws everything still live", () => {
  const live = { timers: new Set(["timer:a"]), effects: new Set(["effect:b"]) };
  const plan = machine.planHost(views.completed, live, noScripts, true, now);
  assert.deepEqual([plan.cancelTimers, plan.cancelEffects], [["timer:a"], ["effect:b"]]);
});

test("a due timer waits for the logical time between its deadline and now, never less than zero", () => {
  assert.equal(machine.timerDelayMs(1000, 250), 750);
  assert.equal(machine.timerDelayMs(1000, 4000), 0);
});

test("queued host arrivals reach the kernel in arrival order, timers among themselves by deadline", () => {
  const timer = (deadlineMs: number) => ({
    kind: machine.ArrivalKind.Timer,
    key: `t${String(deadlineMs)}`,
    timer: views.occurrence("T"),
    deadlineMs,
  } as const);
  const effect = {
    kind: machine.ArrivalKind.Effect,
    key: "e",
    effect: views.occurrence("E"),
    result: { kind: EffectResultKind.Success, outputs: [] },
  } as const;
  assert.equal(machine.nextArrival([timer(500), effect, timer(200)]), 2);
  assert.equal(machine.nextArrival([effect, timer(500), timer(200)]), 0);
  assert.equal(machine.nextArrival([timer(200), timer(200)]), 0);
});

test("the history budget leaves room for the waits a program can have open", () => {
  const none = { timers: false, messages: false, effects: false, userTasks: false, calls: false, requests: false, maxConcurrentWaits: 0 };
  const everything = { timers: true, messages: true, effects: true, userTasks: true, calls: true, requests: false, maxConcurrentWaits: null };
  const humanOnly = { ...none, userTasks: true, maxConcurrentWaits: null };
  assert.ok(machine.historyBudget(everything) < machine.historyBudget(humanOnly));
  assert.ok(machine.historyBudget(humanOnly) < machine.historyBudget(none));
  assert.ok(machine.historyBudget(everything) > 0);
});

test("a wait no requirement flag names, a Signal or Conditional one, is charged the Update that ends it", () => {
  const unnamed = { timers: false, messages: false, effects: false, userTasks: false, calls: false, requests: false, maxConcurrentWaits: null };
  assert.equal(machine.historyBudget(unnamed), machine.historyBudget({ ...unnamed, messages: true }));
});

type FakeState = Readonly<{ view: HostView }>;
type FakeInput = Readonly<{ route: import("../src/port.ts").Route; result: StepResult<FakeState> }>;

/** A kernel whose every state is a host view and whose every input carries its own verdict. */
const fakePort: KernelPort<null, FakeState, FakeInput> = {
  decodeProgram: () => null,
  requirements: () => ({ timers: true, messages: true, effects: true, userTasks: true, calls: false, requests: false, maxConcurrentWaits: null }),
  capabilities: () => null,
  decodeStimulus: () => {
    throw new TypeError("the fake kernel decodes no stimulus");
  },
  route: (input) => input.route,
  timerInput: (timer, deadlineMs, atMs) => ({
    route: Route.TimerFire,
    result: { committed: false, rejected: true, outcome: "rejected", code: `${timer.elementId}@${String(deadlineMs)}/${String(atMs)}`, capacity: false },
  }),
  readEffectResult: () => {
    throw new TypeError("the fake kernel reads no answer");
  },
  effectInput: (effect, result, atMs) => ({
    route: Route.EffectResult,
    result: { committed: false, rejected: true, outcome: "rejected", code: `${effect.elementId}:${result.kind}/${String(atMs)}`, capacity: false },
  }),
  step: (_program, _before, input) => input.result,
  hostView: (_program, state) => state.view,
  logicalTimeMs: () => 2_000,
  observation: () => null,
  taskValues: () => null,
  encodeState: () => null,
  decodeState: () => ({ view: views.completed }),
  scriptOf: () => null,
};

test("a committed input yields the new state and its host view", () => {
  const applied = machine.applyInput(fakePort, null, null, {
    route: Route.Start,
    result: { committed: true, state: { view: views.effectOpen } },
  });
  assert.deepEqual(applied, { committed: true, state: { view: views.effectOpen }, view: views.effectOpen });
});

test("a refused input carries the kernel's outcome and code and no state", () => {
  const applied = machine.applyInput(fakePort, null, { view: views.effectOpen }, {
    route: Route.Command,
    result: { committed: false, rejected: false, outcome: "rolledBack", code: "no-outgoing", capacity: false },
  });
  assert.deepEqual(applied, { committed: false, rejected: false, outcome: "rolledBack", code: "no-outgoing", capacity: false });
});

test("a host arrival becomes the timer firing at its deadline or the effect's business result, at the host's time", () => {
  const timer = machine.arrivalInput(fakePort, {
    kind: machine.ArrivalKind.Timer,
    key: "t",
    timer: views.occurrence("Deadline"),
    deadlineMs: 1000,
  }, views.boundedTask.openWaits[1]!, 1004);
  assert.equal(timer.route, Route.TimerFire);
  assert.equal(timer.result.committed ? null : timer.result.code, "Deadline@1000/1004");
  const effect = machine.arrivalInput(fakePort, {
    kind: machine.ArrivalKind.Effect,
    key: "e",
    effect: views.occurrence("Task_Probe"),
    result: { kind: EffectResultKind.TechnicalFailure },
  }, views.effectOpen.openWaits[0]!, 1500);
  assert.equal(effect.result.committed ? null : effect.result.code, "Task_Probe:technicalFailure/1500");
});

test("an input's instant is the clock's, but a state's own logical time when the clock lags it, and at least the time the work was due", () => {
  const state = { view: views.effectOpen };
  assert.deepEqual([machine.hostInstant(fakePort, null, 5), machine.hostInstant(fakePort, state, 1_999), machine.hostInstant(fakePort, state, 2_001)], [5, 2_000, 2_001]);
  const early = machine.arrivalInput(fakePort, { kind: machine.ArrivalKind.Timer, key: "t", timer: views.occurrence("Deadline"), deadlineMs: 1000 }, views.boundedTask.openWaits[1]!, 995);
  assert.equal(early.result.committed ? null : early.result.code, "Deadline@1000/1000");
  const open = views.effectOpen.openWaits[0]!;
  const due = { ...open, ends: views.byEffect({ ...views.effectOf(open)!, dueMs: 1000 }) };
  assert.deepEqual([995, 1004].map((atMs) => {
    const input = machine.arrivalInput(fakePort, { kind: machine.ArrivalKind.Effect, key: "e", effect: views.occurrence("Task_Probe"), result: { kind: EffectResultKind.TechnicalFailure } }, due, atMs);
    return input.result.committed ? null : input.result.code;
  }), ["Task_Probe:technicalFailure/1000", "Task_Probe:technicalFailure/1004"]);
});

test("an arrival's wait is the Timer at that deadline or that run of the effect, and gone otherwise", () => {
  const timer = views.boundedTask.openWaits[1]!.id;
  assert.deepEqual([1000, 1001].map((deadlineMs) => machine.awaited(views.boundedTask,
    { key: machine.timerKey(timer, deadlineMs) })), [views.boundedTask.openWaits[1], null]);
  const effect = views.effectOpen.openWaits[0]!.id;
  const first = { kind: machine.ArrivalKind.Effect, key: machine.effectKey(effect, 0, null), effect, result: { kind: EffectResultKind.TechnicalFailure } } as const;
  assert.deepEqual([views.effectOpen, views.effectFailedRun, views.incidentOpen, views.effectRetried].map((view) => machine.awaited(view, first)), [views.effectOpen.openWaits[0], null, null, null]);
});

test("a host-clocked stimulus gets the host's time, and one stating its own time is refused, never overridden", () => {
  assert.deepEqual(machine.clockStimulus({ kind: "deliver", commandId: "d" }, 1_700_000_000_000),
    { kind: "deliver", commandId: "d", at: 1_700_000_000_000 });
  assert.equal(machine.clockStimulus({ kind: "deliver", commandId: "d", at: 5 }, 1_700_000_000_000), null);
  assert.equal(machine.clockStimulus({ kind: "deliver", commandId: "d", at: null }, 1_700_000_000_000), null);
  assert.equal(machine.clockStimulus("not an object", 1), "not an object");
});

test("host-generated command identifiers are derived from the arrival key", () => {
  assert.equal(machine.arrivalCommandId({ key: "timer:k" }), "host:timer:k");
});
