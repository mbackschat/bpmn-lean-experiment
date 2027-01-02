/**
 * What a Call Activity's outgoing conditions read. The Call's end passes its output copies to the caller first and leaves
 * after (`PvmAtomicOperationProcessEnd.java:61,90`, `CallableElementActivityBehavior.java:132-159`), so a condition reads
 * the caller's variables, the copied outputs included, and never the called instance's, under either condition order:
 * `ConditionOrder.beforeOutputs` (CIB-INT-0011) orders output parameters, which run as the Activity ends. `T` calls
 * `Called` (`CS` to `CE`) and leaves to the User Task `A` on its condition, to `D` by default.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, step, stimulusFromJson, valuesOf } from "./lean-paired.ts";

import {
  activity, base, callWork, definitionRef, end, flow, mapping, model, start, userWork, variable, wired, literalValue, withOptions,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

type Case = Readonly<{ inputs?: Json[]; outputs?: Json[]; reads: string; order: "afterOutputs" | "beforeOutputs" }>;

const said = (value: string): Json => literalValue({ kind: "string", value });

/** The User Tasks open once `T` left, the caller holding `go` = "yes" from its start, or the start's failure. */
function taken({ inputs = [], outputs = [], reads, order }: Case): unknown {
  const condition = { simpleBoolean: { body: { stringEquals: { name: reads, value: "yes" } } } };
  const program = model([
    start("S"), activity("T", callWork({ inputs, outputs }), { defaultFlow: "d" }), activity("A", userWork()), activity("D", userWork()),
    end("E"), start("CS"), end("CE"),
  ], [
    flow("s", "S", "T"), { ...flow("a", "T", "A"), condition }, flow("d", "T", "D"), flow("ae", "A", "E"), flow("de", "D", "E"), flow("c", "CS", "CE"),
  ])(base());
  const decoded = decodeProgram(wired(withOptions({ ...program, processes: [{ definition: definitionRef("Called"), children: ["CS", "CE"],
    variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }] }, { conditionOrder: order, undeclaredWrite: "atInstanceRoot" })));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  const stimulus = stimulusFromJson({ commandId: "c", kind: "start", instanceId: "I", variables: [{ name: "go", value: { kind: "string", value: "yes" } }] });
  assert.ok(stimulus.ok, stimulus.ok ? "" : stimulus.refusal);
  const outcome = step(decoded.value, null, stimulus.value[1]);
  return outcome.ok ? valuesOf(outcome.value.openItems).map((item) => item.element) : outcome.failure;
}

for (const order of ["afterOutputs", "beforeOutputs"] as const) {
  test(`a Call's outgoing condition reads a caller's variable no mapping names (${order})`, () => {
    assert.deepEqual(taken({ reads: "go", order }), ["A"]);
  });

  test(`a Call's outgoing condition reads the caller's value of a name the called instance holds too (${order})`, () => {
    assert.deepEqual(taken({ inputs: [mapping("go", said("no"))], reads: "go", order }), ["A"]);
  });

  test(`a Call's outgoing condition reads what its output copy wrote (${order})`, () => {
    assert.deepEqual(taken({ inputs: [mapping("verdict", said("yes"))], outputs: [mapping("done", variable("verdict"))], reads: "done", order }), ["A"]);
  });
}
