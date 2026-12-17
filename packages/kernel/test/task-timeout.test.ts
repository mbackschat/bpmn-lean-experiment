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
  activity, append, base, boundary, computed, cycle, duration, end, flow, replace, userWork, variable, withFlows, withOptions, wired,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const str = (value: string): Json => ({ kind: "string", value });

/** The timeout listener `id` on the Timer `trigger`. */
const timeout = (id: string, trigger: Json): Json => ({ id, trigger: (trigger.timer as Json).payload });

/** `S -> T -> E`, `T` a User Task with `timeouts`. */
function tasked(timeouts: Json[], env: Json = {}, options: Json = {}, more: Json[] = [], ...flows: Json[]): Program {
  const json = withFlows(append(replace(base(), "T", activity("T", userWork({ timeouts }), env)), ...more), ...flows);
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

test("the published wait and the job definitions do not name a timeout's listener", () => {
  const program = tasked([timeout("L", duration("PT10S"))]);
  const published = JSON.stringify(hostViewJson(program, committed(run(program, begin()))));
  assert.equal(published.includes("\"L\""), false);
  assert.deepEqual((definitionCapabilities(program) as unknown as Json)["jobDefinitions"], []);
});
