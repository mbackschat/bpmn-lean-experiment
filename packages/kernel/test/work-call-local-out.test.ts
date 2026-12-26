/**
 * R-50: a Call's `camunda:out` copy marked `local="true"` lands in the Call's own frame (R-49 clause 5), which its
 * outgoing conditions read and which ends with the Call. CIB sets the non-local copies on the Call's execution first and
 * the local ones after (`CallableElementActivityBehavior.java:138-139`), so where the frame already holds a name, an
 * outward copy of it lands there and the local copy replaces it. Admission refuses the mark (`mapping.local`), so the
 * kernel is driven past it. `T` calls `Called` (`CS` to `CE`), which holds `verdict = "yes"` from `T`'s `in` copy, and
 * leaves to `A` when `done` is "yes", to `D` otherwise.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, rootScope, step, stimulusFromJson, valuesOf, variablesOf } from "./lean-paired.ts";

import {
  activity, base, callWork, definitionRef, end, flow, literalValue, mapping, model, start, userWork, variable, wired, withOptions,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const said = (value: string): Json => literalValue({ kind: "string", value });
const local = (target: string, source: Json): Json => mapping(target, source, "ioParameter", [], true);

/** The User Tasks open once `T` left and the root's variables, or the start's failure. */
function returned(outputs: Json[], env: Json = {}): unknown {
  const condition = { simpleBoolean: { body: { stringEquals: { name: "done", value: "yes" } } } };
  const program = model([
    start("S"), activity("T", callWork({ inputs: [mapping("verdict", said("yes"))], outputs }), { defaultFlow: "d", ...env }),
    activity("A", userWork()), activity("D", userWork()), end("E"), start("CS"), end("CE"),
  ], [
    flow("s", "S", "T"), { ...flow("a", "T", "A"), condition }, flow("d", "T", "D"), flow("ae", "A", "E"), flow("de", "D", "E"), flow("c", "CS", "CE"),
  ])(base());
  const decoded = decodeProgram(wired(withOptions({ ...program, processes: [{ definition: definitionRef("Called"), children: ["CS", "CE"],
    variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }] },
  { localValues: "activityLocals", conditionOrder: "beforeOutputs", undeclaredWrite: "atInstanceRoot" })));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  const stimulus = stimulusFromJson({ commandId: "c", kind: "start", instanceId: "I", variables: [] });
  assert.ok(stimulus.ok, stimulus.ok ? "" : stimulus.refusal);
  const outcome = step(decoded.value, null, stimulus.value[1]);
  if (!outcome.ok) return outcome.failure;
  return [valuesOf(outcome.value.openItems).map((item) => item.element), new Map(variablesOf(outcome.value.variables)).get(rootScope) ?? []];
}

test("a Call's local out copy is read by its outgoing condition and ends with the Call", () => {
  assert.deepEqual(returned([local("done", variable("verdict"))]), [["A"], []]);
});

test("a Call's local out copy shadows its outward copy of the same name in the frame, which the root keeps", () => {
  assert.deepEqual(returned([mapping("done", variable("verdict")), local("done", said("no"))]),
    [["D"], [["done", { tag: "string", value: "yes" }]]]);
});

test("a Call's outward out copy of a name its frame holds lands there, and its local copy replaces it", () => {
  const held = { inputs: [mapping("done", said("before"))] };
  assert.deepEqual(returned([local("done", said("no")), mapping("done", variable("verdict"))], held), [["D"], []]);
});
