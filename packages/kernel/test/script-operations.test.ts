/**
 * A Script Task's variable operations (R-48): what its script did through CIB's `execution` arrives with its result
 * (`EffectOutcome.success`'s `operations`) and applies at once, in order, before the result variable, as CIB's behaviour
 * runs the script, sets the result variable and leaves (`ScriptTaskActivityBehavior.java:54-60`); what they wrote is
 * offered to the open Conditional items before the Task leaves. A result with operations off a Script Task is rejected.
 *
 * `S -> T -> N -> E`, `T` a Script Task with the result variable `r` and `N` a User Task.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, rootScope, step, stimulusFromJson, valuesOf, variablesOf } from "./lean-paired.ts";
import type { Program, State } from "@bpmn-lean/kernel";

import {
  activity, base, catchEvent, end, flow, gateway, juel, literalValue, mapping, model, scriptWork, serviceWork, start, userWork, wired, withOptions,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const integer = (value: number): Json => ({ kind: "integer", value });
const kernelInt = (value: number): Json => ({ tag: "int", value });
const setOp = (name: string, value: Json): Json => ({ kind: "set", name, value });

const scriptOptions = { evaluator: "juel", scriptTask: "javascript", undeclaredWrite: "atInstanceRoot" };

/** `elements` and `flows` decoded under CIB's JavaScript reading. */
function decoded(elements: Json[], flows: Json[]): Program {
  const read = decodeProgram(wired(withOptions(model(elements, flows)(base()), scriptOptions)));
  assert.ok(read.ok, read.ok ? "" : read.refusal);
  return read.value;
}

/** `S -> T -> N -> E` with `T`'s work `work`. */
function program(work: Json): Program {
  return decoded([start("S"), activity("T", work), activity("N", userWork()), end("E")],
    [flow("f1", "S", "T"), flow("f2", "T", "N"), flow("f3", "N", "E")]);
}

const stimulus = (raw: Json) => {
  const decoded = stimulusFromJson(raw);
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  return decoded.value[1];
};

function started(keyed: Program): State {
  const outcome = step(keyed, null, stimulus({ commandId: "c", kind: "start", instanceId: "I", variables: [{ name: "a", value: integer(1) }] }));
  assert.ok(outcome.ok, JSON.stringify(outcome));
  return outcome.value;
}

/** `T`'s effect result: a success with `outputs` and `operations`. */
const result = (outputs: Json[], operations: Json[]) => stimulus({
  kind: "effectResult", commandId: "d", occurrence: { processInstanceId: "I", elementId: "T", activation: 1 },
  outcome: { kind: "success", outputs, operations },
});

const script = scriptWork({ resultVariable: "r" });
const rootVariables = (state: State): Map<string, unknown> => new Map(new Map(variablesOf(state.variables)).get(rootScope) ?? []);

test("a Script Task's operations apply in order and its result is set after them", () => {
  const keyed = program(script);
  const outcome = step(keyed, started(keyed), result([{ name: "r", value: integer(5) }],
    [setOp("x", integer(1)), setOp("x", integer(2)), setOp("r", integer(9)), { kind: "remove", name: "a" }]));
  assert.ok(outcome.ok, JSON.stringify(outcome));
  const root = rootVariables(outcome.value);
  assert.deepEqual([root.get("x"), root.get("r"), root.has("a")], [kernelInt(2), kernelInt(5), false]);
});

test("a Script Task's local operation acts on the scope occurrence its last path runs in", () => {
  const keyed = program(script);
  const outcome = step(keyed, started(keyed), result([], [{ kind: "setLocal", name: "z", value: integer(4) }]));
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.deepEqual(rootVariables(outcome.value).get("z"), kernelInt(4));
});

test("a Script Task's operation writes are offered before it leaves, so its output mappings come after the evaluation", () => {
  // Audit F1: CIB dispatches the script's variable events before `ACTIVITY_LEAVE` (`FlowNodeActivityBehavior.java:52`),
  // so the Conditional catch `C` (`${hit}`) on the fork's other branch sees `hit` true, before `T`'s output mapping
  // sets it false. A result without a value queues no write, so the completion would otherwise run in the same
  // micro-step and the evaluation would read the output.
  const condition = { condition: { payload: { condition: juel({ identifier: { name: "hit" } }), variableName: null, variableEvents: [] } } };
  const resetting = activity("T", script, { outputs: [mapping("hit", literalValue({ kind: "boolean", value: false }))] });
  const forked = decoded([start("S"), gateway("G", "parallel"), resetting, activity("N", userWork()), end("E"),
    catchEvent("C", condition), end("CE")], [flow("f0", "S", "G"), flow("f1", "G", "T"), flow("g1", "G", "C"), flow("f2", "T", "N"),
    flow("f3", "N", "E"), flow("c1", "C", "CE")]);
  const before = started(forked);
  assert.deepEqual(valuesOf(before.openItems).map((item) => item.element).sort(), ["C", "T"]);
  const outcome = step(forked, before, result([], [setOp("hit", { kind: "boolean", value: true })]));
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.deepEqual(valuesOf(outcome.value.openItems).map((item) => item.element).sort(), ["N"]);
});

test("a Script Task's write through another activity's execution ends unsupported", () => {
  const keyed = program(script);
  assert.deepEqual(step(keyed, started(keyed), result([], [{ kind: "setIn", name: "x", value: integer(1), activity: "N" }])),
    { ok: false, failure: { tag: "unsupported", code: "script-write-target-activity" } });
});

test("a result with operations off a Script Task is rejected", () => {
  const keyed = program(serviceWork());
  assert.deepEqual(step(keyed, started(keyed), result([], [setOp("x", integer(1))])),
    { ok: false, failure: { tag: "rejected", code: "effect-operations-not-script" } });
});
