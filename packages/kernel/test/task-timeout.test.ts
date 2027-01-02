/**
 * R-N4: a User Task's `timeout` listeners each stand a Timer beside the task, in a job of the task's own activity
 * (`TimerTaskListenerJobHandler.java:38-54`): firing one leaves the task waiting, and the task's end takes the rest with
 * it. The listener's body is R-18's, so admission refuses the field (`work.user.timeoutListener`) and every run here is
 * past it; each goes through lean-paired.ts, so the Lean kernel answers it too.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, definitionCapabilities, hostViewJson, step, stimulusFromJson, valuesOf } from "./lean-paired.ts";
import type { Outcome, Program, State } from "@bpmn-lean/kernel";

import {
  activity, append, base, boundary, computed, cycle, duration, end, flow, juel, replace, userWork, variable, withFlows, withOptions, wired,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const str = (value: string): Json => ({ kind: "string", value });

/** The timeout listener `id` on the Timer `trigger`, whose body the kernel never runs. */
const timeout = (id: string, trigger: Json): Json =>
  ({ event: "timeout", id, implementation: null, timer: (trigger.timer as Json).payload });

/** `S -> T -> E`, `T` a User Task with `timeouts`. */
function tasked(timeouts: Json[], env: Json = {}, options: Json = {}, more: Json[] = [], ...flows: Json[]): Program {
  const json = withFlows(append(replace(base(), "T", activity("T", userWork({ taskListeners: timeouts }), env)), ...more), ...flows);
  const decoded = decodeProgram(wired(withOptions(json, options)));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  return decoded.value;
}

function run(program: Program, ...raws: readonly Json[]): Outcome {
  let state: State | null = null;
  let outcome: Outcome | null = null;
  for (const [index, raw] of raws.entries()) {
    const input = stimulusFromJson({ commandId: `c${index}`, ...raw });
    assert.ok(input.ok, input.ok ? "" : input.refusal);
    outcome = step(program, state, input.value[1]);
    if (!outcome.ok) return outcome;
    state = outcome.value;
  }
  assert.ok(outcome !== null);
  return outcome;
}

function committed(outcome: Outcome): State {
  assert.ok(outcome.ok, JSON.stringify(outcome));
  return outcome.value;
}

function refused(outcome: Outcome): unknown {
  assert.ok(!outcome.ok);
  return outcome.failure;
}

const begin = (variables: Json[] = []): Json => ({ kind: "start", instanceId: "I", variables });
const at = (elementId: string, over: Json = {}): Json => ({ processInstanceId: "I", elementId, activation: 1, ...over });
const fire = (logicalTimeMs: number, activation = 1, over: Json = {}): Json =>
  ({ kind: "timerFire", logicalTimeMs, occurrence: at("T", { role: "job", activation }), ...over });
const complete: Json = { kind: "command", occurrence: at("T"), action: { kind: "completeUserTask", values: [] } };

/** The open items, a Timer with its deadline and the listener its site names. */
const waits = (state: State): string[] => valuesOf(state.openItems).map((item) =>
  `${item.element}:${item.kind.tag}` +
  (item.kind.tag === "timer" ? `@${item.kind.detail.deadlineMs}` : "") +
  (item.site.tag === "timeout" ? `/${item.site.listener}` : "")).sort();

test("a User Task's timeout listeners each stand a Timer beside it, on its job counter in declaration order", () => {
  const stood = committed(run(tasked([timeout("late", duration("PT20S")), timeout("soon", duration("PT10S"))]), begin()));
  assert.deepEqual(waits(stood), ["T:timer@10000/soon", "T:timer@20000/late", "T:userTask"]);
  const numbered = committed(run(tasked([timeout("late", duration("PT20S")), timeout("soon", duration("PT10S"))]), begin(), fire(20000)));
  assert.deepEqual(waits(numbered), ["T:timer@10000/soon", "T:userTask"]);
});

test("only a timeout listener declaring an identifier and a Timer stands one; every other task listener stands none", () => {
  // CIB refuses deploying a timeout listener without either (`BpmnParse.java:3098-3104`); admission refuses every task listener.
  const create: Json = { event: "create", id: null, implementation: null, timer: null };
  const unnamed: Json = { ...timeout("x", duration("PT5S")), id: null };
  const untimed: Json = { ...timeout("y", duration("PT5S")), timer: null };
  const stood = committed(run(tasked([create, unnamed, timeout("L", duration("PT10S")), untimed]), begin()));
  assert.deepEqual(waits(stood), ["T:timer@10000/L", "T:userTask"]);
});

test("a fired timeout closes its Timer and leaves the task waiting, and the task completes as any other", () => {
  const program = tasked([timeout("L", duration("PT10S"))]);
  const fired = committed(run(program, begin(), fire(10000)));
  assert.deepEqual(waits(fired), ["T:userTask"]);
  assert.equal(fired.status, "running");
  assert.equal(committed(run(program, begin(), fire(10000), { ...complete, at: 10000 })).status, "completed");
});

test("the task's completion takes its open timeouts with it", () => {
  const program = tasked([timeout("L", duration("PT10S")), timeout("M", cycle("R/PT5S"))]);
  const done = committed(run(program, begin(), complete));
  assert.deepEqual(waits(done), []);
  assert.equal(done.status, "completed");
  assert.equal(run(program, begin(), complete, fire(10000)).ok, false);
});

test("an interrupting boundary takes the task's timeouts with it, and a timeout's firing leaves the boundary armed", () => {
  const program = tasked([timeout("L", duration("PT10S"))], { boundaries: [boundary("B", duration("PT30S"), { outgoing: ["b1"] })] }, {},
    [activity("BT", userWork()), end("BE")], flow("b1", "B", "BT"), flow("b2", "BT", "BE"));
  assert.deepEqual(waits(committed(run(program, begin()))), ["B:timer@30000", "T:timer@10000/L", "T:userTask"]);
  assert.deepEqual(waits(committed(run(program, begin(), fire(10000)))), ["B:timer@30000", "T:userTask"]);
  const interrupted: Json = { kind: "timerFire", logicalTimeMs: 30000, occurrence: at("B") };
  assert.deepEqual(waits(committed(run(program, begin(), interrupted))), ["BT:userTask"]);
});

test("a cycle's timeout opens its next occurrence at the same site until its count is spent", () => {
  const program = tasked([timeout("L", cycle("R2/PT10S"))]);
  assert.deepEqual(waits(committed(run(program, begin(), fire(10000)))), ["T:timer@20000/L", "T:userTask"]);
  assert.deepEqual(waits(committed(run(program, begin(), fire(10000), fire(20000, 2)))), ["T:userTask"]);
});

test("a timeout fires at its deadline only", () => {
  const program = tasked([timeout("L", duration("PT10S"))]);
  assert.deepEqual(refused(run(program, begin(), fire(9999))), { tag: "rejected", code: "timer-not-due" });
});

test("a timeout's duration is read from the instance's variables when the task opens", () => {
  const program = tasked([timeout("L", { timer: { payload: { schedule: { duration: { value: computed(variable("wait")) } }, exclusive: null } } })]);
  const value = (text: string): Json[] => [{ name: "wait", value: str(text) }];
  assert.deepEqual(waits(committed(run(program, begin(value("PT7S"))))), ["T:timer@7000/L", "T:userTask"]);
  assert.equal(run(program, begin(value("nonsense"))).ok, false);
});

test("a timeout takes its number on the task's job counter between its asyncBefore and its asyncAfter job", () => {
  const program = tasked([timeout("L", duration("PT10S"))], { asyncBefore: true, asyncAfter: true });
  assert.deepEqual(waits(committed(run(program, begin(), fire(0)))), ["T:timer@10000/L", "T:userTask"]);
  const after = committed(run(program, begin(), fire(0), complete));
  assert.deepEqual(waits(after), ["T:job"]);
  assert.equal(committed(run(program, begin(), fire(0), complete, fire(0, 3))).status, "completed");
});

/** `T` with `timeouts` and the interrupting Conditional boundary `Hit` (`${hit}`), whose route `BT` leads back into `T`. */
const interruptible = (timeouts: Json[], user: Json = {}): Program => {
  const hit = boundary("Hit", { condition: { payload: { condition: juel({ identifier: { name: "hit" } }), variableName: null, variableEvents: [] } } },
    { outgoing: ["b1"] });
  const json = withFlows(append(replace(base(), "T", activity("T", userWork({ taskListeners: timeouts, ...user }), { boundaries: [hit] })),
    activity("BT", userWork())), flow("b1", "Hit", "BT"), flow("b2", "BT", "T"));
  const decoded = decodeProgram(wired(withOptions(json, { evaluator: "juel", conditionalRetrigger: "eachWrite", submission: "installsVariables" })));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  return decoded.value;
};
const hitting = (value: boolean): Json[] => [{ name: "hit", value: { kind: "boolean", value } }];

test("a task its first Conditional evaluation interrupts had created its timeouts: none stays open and their numbers are spent", () => {
  // CIB creates the timeout jobs with the boundaries' (`ExecutionEntity.java:417-425`), then evaluates the Conditionals
  // and skips the interrupted task's behaviour (`PvmAtomicOperationActivityExecute.java:42-61`).
  const program = interruptible([timeout("L", duration("PT10S"))]);
  assert.deepEqual(waits(committed(run(program, begin(hitting(true))))), ["BT:userTask"]);
  const back: Json = { kind: "command", occurrence: at("BT"), action: { kind: "completeUserTask", values: hitting(false) } };
  assert.deepEqual(waits(committed(run(program, begin(hitting(true)), back))), ["Hit:conditional", "T:timer@10000/L", "T:userTask"]);
  assert.equal(run(program, begin(hitting(true)), back, fire(10000, 1)).ok, false);
  assert.deepEqual(waits(committed(run(program, begin(hitting(true)), back, fire(10000, 2)))), ["Hit:conditional", "T:userTask"]);
});

test("a timeout's malformed Timer refuses the begin before its Conditionals are evaluated and before the task's details are read", () => {
  const broken = [timeout("L", duration("soon"))];
  const outside = { tag: "unsupported", code: "timer-duration" };
  assert.deepEqual(refused(run(interruptible(broken), begin(hitting(true)))), outside);
  const unassigned = { assignee: computed(juel({ identifier: { name: "missing" } })) };
  assert.deepEqual(refused(run(interruptible(broken, unassigned), begin(hitting(false)))), outside);
  assert.notDeepEqual(refused(run(interruptible([], unassigned), begin(hitting(false)))), outside);
});

test("the published wait and the job definitions do not name a timeout's listener", () => {
  const program = tasked([timeout("L", duration("PT10S"))]);
  const published = JSON.stringify(hostViewJson(program, committed(run(program, begin()))));
  assert.equal(published.includes("\"L\""), false);
  assert.deepEqual((definitionCapabilities(program) as unknown as Json)["jobDefinitions"], []);
});
