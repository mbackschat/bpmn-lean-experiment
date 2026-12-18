/**
 * R-37: an Event Sub-Process start's `asyncBefore` stands a job inside the scope occurrence its firing entered
 * (`programStandingEventStart`), in place of the start's begin; the firing's writes and interruption happen at the
 * firing, and the job's run begins the start afresh. Admission refuses the mark (`job.asynchronous.start`), so every run
 * here is past it; each goes through lean-paired.ts, so the Lean kernel answers it too.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, step, stimulusFromJson, valuesOf, variablesOf } from "./lean-paired.ts";
import type { Outcome, Program, State } from "@bpmn-lean/kernel";

import {
  activity, append, base, duration, end, eventSubProcess, flow, message, replace, scope, start, text, userWork,
  withEventEnvelope, withFlows, withOptions, wired,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const options = { deliveryVariables: "installs", undeclaredWrite: "atInstanceRoot", signalPayload: "variables", abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed" };
const order = message({ messageRef: "M", name: text("M") });

/** `S -> T -> E`, `T` a User Task, beside the process-level Event Sub-Process `H` on `trigger`: `HS -> HT -> HE`. */
function program(trigger: Json, interrupting: boolean, marked = true): Program {
  const starts = withEventEnvelope(start("HS", trigger, [], "H"), { asyncBefore: marked });
  const json = withFlows(append(replace(base(), "T", activity("T", userWork())),
    scope("H", eventSubProcess(trigger, interrupting)), starts, activity("HT", userWork(), {}, "H"), end("HE", "none", "H")),
    flow("h1", "HS", "HT"), flow("h2", "HT", "HE"));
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
  kind: "deliver", occurrence: at("HS"), trigger: { kind: "message", channel: { kind: "directMessage", messageId: "M" } },
  variables: [{ name: "received", value: { kind: "string", value: "p" } }],
};
const runJob = (over: Json = {}): Json => ({ kind: "timerFire", logicalTimeMs: 0, occurrence: at("HS", { role: "job" }), ...over });
const complete = (element: string): Json =>
  ({ kind: "command", occurrence: at(element), action: { kind: "completeUserTask", values: [] } });

test("an interrupting start marked asyncBefore interrupts and writes at the firing, and its job's run begins it", () => {
  const marked = program(order, true);
  const stood = committed(run(marked, begin, deliver));
  assert.deepEqual(waits(stood), ["HS:job"]);
  assert.deepEqual(received(stood), [{ tag: "string", value: "p" }]);
  const ran = committed(run(marked, begin, deliver, runJob()));
  assert.deepEqual(waits(ran), ["HT:userTask"]);
  assert.deepEqual(ran.writes, []);
  assert.equal(committed(run(marked, begin, deliver, runJob(), complete("HT"))).status, "completed");
});

test("an unmarked interrupting start begins at the firing, as before", () => {
  assert.deepEqual(waits(committed(run(program(order, true, false), begin, deliver))), ["HT:userTask"]);
});

test("a non-interrupting start marked asyncBefore stands one job per firing beside its parent's work", () => {
  const marked = program(order, false);
  assert.deepEqual(waits(committed(run(marked, begin, deliver))), ["HS:job", "HS:message", "T:userTask"]);
  assert.deepEqual(waits(committed(run(marked, begin, deliver, runJob()))), ["HS:message", "HT:userTask", "T:userTask"]);
  assert.deepEqual(waits(committed(run(marked, begin, deliver, deliver))), ["HS:job", "HS:job", "HS:message", "T:userTask"]);
});

test("an interrupting Timer start marked asyncBefore stands its job, whose run begins the start", () => {
  const marked = program(duration("PT5S"), true);
  const fired: Json = { kind: "timerFire", logicalTimeMs: 5000, occurrence: at("HS") };
  assert.deepEqual(waits(committed(run(marked, begin, fired))), ["HS:job"]);
  assert.deepEqual(waits(committed(run(marked, begin, fired, runJob({ logicalTimeMs: 5000 })))), ["HT:userTask"]);
});

test("a non-interrupting Timer start marked asyncBefore stands its job and drops the closed Timer's reservation", () => {
  const marked = program(duration("PT5S"), false);
  const fired: Json = { kind: "timerFire", logicalTimeMs: 5000, occurrence: at("HS") };
  const stood = committed(run(marked, begin, fired));
  assert.deepEqual(waits(stood), ["HS:job", "T:userTask"]);
  assert.deepEqual(reservations(stood), ["HS:job"]);
  assert.deepEqual(waits(committed(run(marked, begin, fired, runJob({ logicalTimeMs: 5000 })))), ["HT:userTask", "T:userTask"]);
});
