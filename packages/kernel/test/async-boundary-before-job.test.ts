/**
 * R-37: a boundary's `asyncBefore` stands a job in its host's scope occurrence, on the boundary's job counter, once its
 * firing wrote the trigger's values and cancelled an interrupting boundary's host (`standBoundary`); the job's run begins
 * the boundary afresh, leaving by its flows. Admission refuses the mark (`job.asynchronous.boundary`), so every run here is
 * past it; each goes through lean-paired.ts, so the Lean kernel answers it too.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, step, stimulusFromJson, valuesOf, variablesOf } from "./lean-paired.ts";
import type { Outcome, Program, State } from "@bpmn-lean/kernel";

import {
  activity, append, base, boundary, cycle, duration, end, eventEnvelope, flow, message, replace, text, userWork, withFlows,
  withOptions, wired,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const options = { deliveryVariables: "installs", undeclaredWrite: "atInstanceRoot", signalPayload: "variables", abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed" };
const order = message({ messageRef: "M", name: text("M") });

/** `S -> T -> E`, `T` a User Task with the boundary `B` on `trigger`: `B -> BT -> BE`. */
function program(trigger: Json, interrupting: boolean, marked = true): Program {
  const hung = boundary("B", trigger, { interrupting, envelope: eventEnvelope({ asyncBefore: marked }) });
  const json = withFlows(append(replace(base(), "T", activity("T", userWork(), { boundaries: [hung] })),
    activity("BT", userWork()), end("BE", "none")), flow("b1", "B", "BT"), flow("b2", "BT", "BE"));
  const decoded = decodeProgram(wired({ ...withOptions(json, options), variables: ["received"] }));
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

const waits = (state: State): string[] => valuesOf(state.openItems).map((item) => `${item.element}:${item.kind.tag}`).sort();
const reservations = (state: State): string[] =>
  valuesOf(state.occurrences).filter((occurrence) => !occurrence.begun).map((occurrence) => `${occurrence.element}:${occurrence.role}`).sort();
const received = (state: State): unknown =>
  variablesOf(state.variables).flatMap(([, entries]) => entries.filter(([key]) => key === "received").map(([, value]) => value));

const begin: Json = { kind: "start", instanceId: "I", variables: [] };
const at = (elementId: string, over: Json = {}): Json => ({ processInstanceId: "I", elementId, activation: 1, ...over });
const deliver: Json = {
  kind: "deliver", occurrence: at("B"), trigger: { kind: "message", channel: { kind: "directMessage", messageId: "M" } },
  variables: [{ name: "received", value: { kind: "string", value: "p" } }],
};
const runJob = (over: Json = {}): Json => ({ kind: "timerFire", logicalTimeMs: 0, occurrence: at("B", { role: "job" }), ...over });
const complete = (element: string): Json =>
  ({ kind: "command", occurrence: at(element), action: { kind: "completeUserTask", values: [] } });
const timerFired: Json = { kind: "timerFire", logicalTimeMs: 5000, occurrence: at("B") };

test("an interrupting boundary marked asyncBefore cancels its host and writes at the firing, and its job's run leaves it", () => {
  const marked = program(order, true);
  const stood = committed(run(marked, begin, deliver));
  assert.deepEqual(waits(stood), ["B:job"]);
  assert.deepEqual(received(stood), [{ tag: "string", value: "p" }]);
  const ran = committed(run(marked, begin, deliver, runJob()));
  assert.deepEqual(waits(ran), ["BT:userTask"]);
  assert.equal(committed(run(marked, begin, deliver, runJob(), complete("BT"))).status, "completed");
});

test("an unmarked interrupting boundary leaves at the firing, as before", () => {
  assert.deepEqual(waits(committed(run(program(order, true, false), begin, deliver))), ["BT:userTask"]);
});

test("a non-interrupting boundary marked asyncBefore stands one job per firing beside its live host", () => {
  const marked = program(order, false);
  assert.deepEqual(waits(committed(run(marked, begin, deliver))), ["B:job", "B:message", "T:userTask"]);
  assert.deepEqual(waits(committed(run(marked, begin, deliver, runJob()))), ["B:message", "BT:userTask", "T:userTask"]);
  assert.deepEqual(waits(committed(run(marked, begin, deliver, deliver))), ["B:job", "B:job", "B:message", "T:userTask"]);
});

test("the job of a non-interrupting boundary outlives its host's completion", () => {
  const marked = program(order, false);
  assert.deepEqual(waits(committed(run(marked, begin, deliver, complete("T")))), ["B:job"]);
  assert.deepEqual(waits(committed(run(marked, begin, deliver, complete("T"), runJob()))), ["BT:userTask"]);
});

test("an interrupting Timer boundary marked asyncBefore stands its job, whose run leaves the boundary", () => {
  const marked = program(duration("PT5S"), true);
  assert.deepEqual(waits(committed(run(marked, begin, timerFired))), ["B:job"]);
  assert.deepEqual(waits(committed(run(marked, begin, timerFired, runJob({ logicalTimeMs: 5000 })))), ["BT:userTask"]);
});

test("a non-interrupting Timer boundary marked asyncBefore stands its job and drops the closed Timer's reservation", () => {
  const marked = program(duration("PT5S"), false);
  const stood = committed(run(marked, begin, timerFired));
  assert.deepEqual(waits(stood), ["B:job", "T:userTask"]);
  assert.deepEqual(reservations(stood), ["B:job"]);
  assert.deepEqual(waits(committed(run(marked, begin, timerFired, runJob({ logicalTimeMs: 5000 })))), ["BT:userTask", "T:userTask"]);
});

test("a non-interrupting cycle Timer boundary marked asyncBefore stands its job beside its next Timer", () => {
  const marked = program(cycle("R2/PT5S"), false);
  const stood = committed(run(marked, begin, timerFired));
  assert.deepEqual(waits(stood), ["B:job", "B:timer", "T:userTask"]);
  assert.deepEqual(reservations(stood), ["B:element", "B:job"]);
});
