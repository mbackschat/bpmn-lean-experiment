/**
 * How a Sub-Process leaves once its interrupting Event Sub-Process ends, the profile's `InterruptedScopeEnd`
 * (docs/kernel/semantics/SCOPES-SEMANTICS-SPEC.md, CIB-INT-0007). Under the standards reading the Activity is Failing or
 * Terminating from the interruption on and never completes (BPMN 2.0.2 §13.3.2, §13.5.4): outside a loop its normal flow
 * resumes (§10.5.6) without its output mappings and without a compensation record, and as one instance of a loop it ends
 * terminated (§13.3.7). CIB completes it. Admission refuses the standards reading (`profile.interruptedScopeEnd.terminated`),
 * so these programs are decoded and stepped without it.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { Program, State } from "@bpmn-lean/kernel";

import { admit, decodeProgram, entriesOf, rootScope, step, stimulusFromJson, valuesOf, variablesOf } from "./lean-paired.ts";
import {
  activity, append, base, end, errorTrigger, eventSubProcess, flow, literalValue, loop, mapping, message, replace, scope, serviceWork,
  start, text, throwing, userWork, withFlows, withOptions, wired,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const terminated = { abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "terminated" };
const completed = { abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed" };
const instance = "I";

const string = (value: string): Json => ({ kind: "string", value });
const occurrence = (elementId: string, activation = 1) => ({ processInstanceId: instance, elementId, activation });
const begin: Json = { kind: "start", instanceId: instance, variables: [
  { name: "items", value: { kind: "stringList", value: ["a", "b", "c"] } }, { name: "result", value: string("before") }] };
const complete = (element: string, activation = 1): Json =>
  ({ kind: "command", occurrence: occurrence(element, activation), action: { kind: "completeUserTask", values: [] } });
/** The Message that starts the Event Sub-Process `id`. */
const interrupt = (id: string, activation = 1): Json => ({ kind: "deliver",
  trigger: { kind: "message", channel: { kind: "directMessage", messageId: `M${id}` } }, occurrence: occurrence(`${id}S`, activation) });

/** The committed states of `inputs`, in order. */
function run(json: Json, options: Json, ...inputs: Json[]): State[] {
  const program = decodeProgram(wired(withOptions(json, options)));
  assert.ok(program.ok, program.ok ? "" : program.refusal);
  if (options["interruptedScopeEnd"] === "terminated") assert.equal(admit(program.value), "profile.interruptedScopeEnd.terminated");
  return committed(program.value, inputs);
}

function committed(program: Program, inputs: Json[]): State[] {
  const states: State[] = [];
  for (const [index, raw] of inputs.entries()) {
    const input = stimulusFromJson({ commandId: `c${index}`, ...raw });
    assert.ok(input.ok, input.ok ? "" : input.refusal);
    const outcome = step(program, states.at(-1) ?? null, input.value[1]);
    assert.ok(outcome.ok, JSON.stringify(outcome));
    states.push(outcome.value);
  }
  return states;
}

const waits = (state: State): string[] => valuesOf(state.openItems)
  .flatMap((item) => valuesOf(state.occurrences).filter((held) => held.id === item.id.occurrence).map((held) => held.element)).sort();
/** How the occurrences of `element` ended in the input that committed `state`, in journal order. */
const ends = (state: State, element: string): string[] => state.journal
  .flatMap((transition) => transition.ended).filter(([key]) => key.element === element && key.role === "element").map(([, terminal]) => terminal);
const result = (state: State): unknown => {
  const value = new Map(new Map(variablesOf(state.variables)).get(rootScope)).get("result");
  return value !== undefined && "value" in value ? value.value : value;
};

/** The interrupting Event Sub-Process `id` of `parent`: its start `idS`, its User Task `idU` and its end `idE`. */
const handler = (id: string, parent: string | null, trigger: Json = message({ messageRef: `M${id}`, name: text(`M${id}`) })): [Json[], Json[]] => [
  [scope(id, eventSubProcess(trigger, true), {}, {}, parent), start(`${id}S`, trigger, [], id), activity(`${id}U`, userWork(), {}, id), end(`${id}E`, "none", id)],
  [flow(`${id}a`, `${id}S`, `${id}U`), flow(`${id}b`, `${id}U`, `${id}E`)]];
const nested = (): [Json[], Json[]][] => [handler("H", "T"), handler("G", "H")];

/** `T` becomes a Sub-Process with the envelope `env`, whose task `W` does `work`, beside `handlers`. */
const hosting = (env: Json, handlers: [Json[], Json[]][], work: Json = userWork()) => (program: Json): Json =>
  withFlows(append(replace(program, "T", scope("T", "embedded", {}, env)),
    start("TS", null, [], "T"), activity("W", work, {}, "T"), end("TE", "none", "T"), ...handlers.flatMap(([elements]) => elements)),
  flow("ta", "TS", "W"), flow("tb", "W", "TE"), ...handlers.flatMap(([, flows]) => flows));

/** `T`, compensable by `K` and with an output mapping, before the User Task `N` and an End Event that compensates `T`. */
const compensated = (handlers: [Json[], Json[]][], work?: Json): Json => {
  const hosted = hosting({ compensationHandlers: ["K"], outputs: [mapping("result", literalValue(string("from outputs")))] }, handlers, work)(base());
  const compensate = throwing("C", { compensation: { payload: { activity: "T", waitForCompletion: true } } });
  return withFlows(append({ ...hosted, flows: (hosted.flows as Json[]).filter((entry) => entry.id !== "f2") },
    activity("N", userWork()), compensate, activity("K", userWork(), { forCompensation: true })),
  flow("f2", "T", "N"), flow("n1", "N", "C"), flow("n2", "C", "E"));
};

const failed: Json = { kind: "effectResult", occurrence: occurrence("W"), outcome: { kind: "businessFailure", code: "BOOM", outputs: [] } };
const shapes: readonly (readonly [string, Json, Json[]])[] = [
  ["a Message", compensated([handler("H", "T")]), [interrupt("H"), complete("HU")]],
  ["an Error", compensated([handler("H", "T", errorTrigger({ code: "BOOM" }))], serviceWork()), [failed, complete("HU")]],
  ["a Message whose handler a second handler interrupted", compensated(nested()), [interrupt("H"), interrupt("G"), complete("GU")]],
];

for (const [cause, json, interruption] of shapes) {
  test(`a Sub-Process interrupted by ${cause} resumes its flow without outputs or a compensation record`, () => {
    const states = run(json, terminated, begin, ...interruption, complete("N"));
    const left = states.at(-2)!;
    assert.deepEqual(waits(left), ["N"]);
    assert.deepEqual(ends(left, "T"), ["cancelled"]);
    assert.equal(result(left), "before");
    const last = states.at(-1)!;
    assert.deepEqual(waits(last), []);
    assert.equal(last.status, "completed");
  });

  test(`CIB completes a Sub-Process interrupted by ${cause}, with its outputs and its compensation record`, () => {
    const states = run(json, completed, begin, ...interruption, complete("N"));
    const left = states.at(-2)!;
    assert.deepEqual(waits(left), ["N"]);
    assert.deepEqual(ends(left, "T"), ["completed"]);
    assert.equal(result(left), "from outputs");
    assert.deepEqual(waits(states.at(-1)!), ["K"]);
  });
}

test("a Sub-Process stays interrupted until it leaves, and one whose interruption CIB completes is never marked", () => {
  const marks = (options: Json): number[] => run(compensated(nested()), options, begin, interrupt("H"), interrupt("G"), complete("GU"))
    .map((state) => entriesOf(state.interrupted).length);
  assert.deepEqual(marks(terminated), [0, 1, 2, 0]);
  assert.deepEqual(marks(completed), [0, 0, 0, 0]);
});

test("an uninterrupted Sub-Process completes with its outputs and its compensation record under the standards reading", () => {
  const states = run(compensated([handler("H", "T")]), terminated, begin, complete("W"), complete("N"));
  assert.deepEqual(ends(states[1]!, "T"), ["completed"]);
  assert.equal(result(states[1]!), "from outputs");
  assert.deepEqual(waits(states[2]!), ["K"]);
});

/** `T` loops over three items, with the completion condition `condition`. */
const looping = (mode: string, condition: Json | null): Json => hosting({ multiInstance: loop({ mode, outputDataItem: null, completionCondition: condition }) },
  [handler("H", "T")])(base());
const always: Json = { simpleBoolean: { body: { literal: { value: true } } } };
/** The one run's counts of begun, completed and terminated instances. */
const counts = (state: State): number[][] => valuesOf(state.slots.multiInstances).map((held) => [held.begun, held.completed, held.terminated]);

test("an interrupted instance of a parallel loop ends terminated, and the loop goes on without evaluating its condition", () => {
  const states = run(looping("parallel", always), terminated, begin, interrupt("H", 2), complete("HU"), complete("W", 1));
  assert.deepEqual(counts(states[2]!), [[3, 0, 1]]);
  assert.deepEqual(ends(states[2]!, "T"), ["cancelled"]);
  assert.deepEqual(waits(states[2]!).filter((element) => element === "W"), ["W", "W"]);
  assert.equal(states[3]!.status, "completed");
});

test("an interrupted instance of a sequential loop ends terminated, and the next one begins", () => {
  const states = run(looping("sequential", null), terminated, begin, interrupt("H"), complete("HU"), complete("W", 2), interrupt("H", 3), complete("HU", 2));
  assert.deepEqual(states.map(counts), [[[1, 0, 0]], [[1, 0, 0]], [[2, 0, 1]], [[3, 1, 1]], [[3, 1, 1]], []]);
  assert.equal(states.at(-1)!.status, "completed");
});

test("CIB counts an interrupted instance completed and evaluates the condition at its end", () => {
  for (const mode of ["parallel", "sequential"]) {
    assert.deepEqual(counts(run(looping(mode, null), completed, begin, interrupt("H"), complete("HU"))[2]!), [[mode === "parallel" ? 3 : 2, 1, 0]]);
    assert.equal(run(looping(mode, always), completed, begin, interrupt("H"), complete("HU"))[2]!.status, "completed");
  }
});

test("a compensation handler that is an interrupted Sub-Process ends its compensation as a completed one does", () => {
  const [elements, flows] = handler("H", "K");
  const json = withFlows(append(replace(base(), "T", activity("T", userWork(), { compensationHandlers: ["K"] })),
    throwing("C", { compensation: { payload: { activity: "T", waitForCompletion: true } } }), activity("N", userWork()),
    scope("K", "embedded", {}, { forCompensation: true }), start("KS", null, [], "K"), activity("W", userWork(), {}, "K"), end("KE", "none", "K"), ...elements),
  flow("ka", "KS", "W"), flow("kb", "W", "KE"), flow("n1", "C", "N"), flow("n2", "N", "E"), ...flows);
  const wiredThrow = { ...json, flows: (json.flows as Json[]).map((entry) => entry.id === "f2" ? { ...entry, target: "C" } : entry) };
  for (const [options, terminal] of [[terminated, "cancelled"], [completed, "completed"]] as const) {
    const states = run(wiredThrow, options, begin, complete("T"), interrupt("H"), complete("HU"), complete("N"));
    assert.deepEqual(ends(states[3]!, "K"), [terminal]);
    assert.deepEqual(waits(states[3]!), ["N"]);
    assert.equal(states[4]!.status, "completed");
  }
});

test("the root's handler that a second handler interrupted ends the instance as its own end does", () => {
  const handlers = [handler("H", null), handler("G", "H")];
  const json = withFlows(append(replace(base(), "T", activity("T", userWork())), ...handlers.flatMap(([elements]) => elements)),
    ...handlers.flatMap(([, flows]) => flows));
  for (const [options, status] of [[terminated, "terminated"], [completed, "completed"]] as const) {
    assert.equal(run(json, options, begin, interrupt("H"), interrupt("G"), complete("GU")).at(-1)!.status, status);
  }
});
