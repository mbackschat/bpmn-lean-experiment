/**
 * R-51: a User Task's properties, each an `ioParameter` mapping from its `camunda:src` or `srcExpr` to its `dst`, are
 * written once as its entry proceeds, in document order and before its inputs, as CIB's `VariableDeclaration.initialize`
 * sets each with a non-local `setVariable` while the task's scope is created (`VariableDeclaration.java:44-75`,
 * `ExecutionEntity.java:394-398`). Admission refuses a property (`work.user.property`), so the kernel is driven past it.
 * `U` waits after `S`; the instance starts with `source = "given"`.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, step, stimulusFromJson, valuesOf, variablesOf } from "./lean-paired.ts";

import { activity, base, end, flow, literalValue, mapping, model, start, userWork, variable, wired, withOptions } from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const said = (value: string): Json => literalValue({ kind: "string", value });

/** The open items' elements and every scope occurrence's variables once `S` reached `U`, or the start's failure. */
function entered(properties: Json[], env: Json = {}): unknown {
  const program = model([start("S"), activity("U", userWork({ properties }), env), end("E")],
    [flow("s", "S", "U"), flow("u", "U", "E")])(base());
  const decoded = decodeProgram(wired(withOptions(program, { undeclaredWrite: "atInstanceRoot", localValues: "activityLocals" })));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  const stimulus = stimulusFromJson({
    commandId: "c", kind: "start", instanceId: "I", variables: [{ name: "source", value: { kind: "string", value: "given" } }],
  });
  assert.ok(stimulus.ok, stimulus.ok ? "" : stimulus.refusal);
  const outcome = step(decoded.value, null, stimulus.value[1]);
  if (!outcome.ok) return outcome.failure;
  return [valuesOf(outcome.value.openItems).map((item) => item.element), variablesOf(outcome.value.variables).map(([, held]) => held)];
}

const given = { tag: "string", value: "given" };

test("a property copies its source outward as the task begins, to the root that holds no variable of its name", () => {
  assert.deepEqual(entered([mapping("copy", variable("source"))]), [["U"], [[["copy", given], ["source", given]], []]]);
});

test("a later property reads an earlier one's write, and the task's inputs read both", () => {
  assert.deepEqual(entered([mapping("first", variable("source")), mapping("second", variable("first"))],
    { inputs: [mapping("seen", variable("second"))] }),
  [["U"], [[["first", given], ["second", given], ["source", given]], [["seen", given]]]]);
});

test("a property whose source is absent rolls the start back", () => {
  assert.deepEqual(entered([mapping("copy", variable("missing"))]), { tag: "rolledBack", code: "unknown-variable" });
});

test("a property writes a literal source's value", () => {
  assert.deepEqual(entered([mapping("copy", said("fixed"))]), [["U"], [[["copy", { tag: "string", value: "fixed" }], ["source", given]], []]]);
});

test("an entry held on an unavailable Data Input Association writes no property", () => {
  const held = entered([mapping("copy", variable("source"))], { inputs: [mapping("x", variable("missing"), "dataAssociation")] });
  assert.deepEqual(held, [[], [[["source", given]]]]);
});
