/**
 * R-51: a User Task's properties, each an `ioParameter` mapping from its `camunda:src` or `srcExpr` to its `dst`, are
 * written once as its entry proceeds, in document order and before its inputs, as CIB's `VariableDeclaration.initialize`
 * sets each with a non-local `setVariable` while the task's scope is created (`VariableDeclaration.java:44-75`,
 * `ExecutionEntity.java:394-398`). Admission refuses a property that writes (`work.user.property`), so the kernel is driven
 * past it. `U` waits after `S`; the instance starts with `source = "given"`. A property without a write is admitted: it
 * makes the task a scope (`BpmnParse.java:4247`) and does nothing else.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, elementReads, runScenario, step, stimulusFromJson, valuesOf, variablesOf } from "./lean-paired.ts";

import {
  activity, base, end, flow, gateway, literalValue, loop, mapping, model, refusalOf, start, taskProperty, userWork, variable, wired, withOptions,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const said = (value: string): Json => literalValue({ kind: "string", value });

/**
 * The open items' elements and every scope occurrence's variables once `S` reached `U`, whose properties write `writes`,
 * or the start's failure.
 */
function entered(writes: Array<Json | null>, env: Json = {}): unknown {
  const properties = writes.map((write, index) => taskProperty(`P${String(index)}`, write));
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

test("a property without a write writes nothing, reads nothing and lets the ones beside it write", () => {
  assert.deepEqual(entered([null]), [["U"], [[["source", given]], []]]);
  assert.deepEqual(entered([null, mapping("copy", variable("source")), null]), [["U"], [[["copy", given], ["source", given]], []]]);
});

/** `S → U → E`, `U` looping over `items` with the input `halt := stopNow`, left once `halt` is true. */
const looping = (mode: string, properties: Json[]): Json => wired(withOptions(model([start("S"), activity("U", userWork({ properties }), {
  inputs: [mapping("halt", variable("stopNow"))],
  multiInstance: loop({ mode, elementVariable: "item", inputDataItem: null, outputDataItem: null, completionCondition: variable("halt") }),
}), end("E")], [flow("s", "S", "U"), flow("u", "U", "E")])(base()), {
  evaluator: "juel", multiInstanceBinding: "loopReferences", localValues: "activityLocals", multiInstanceCounters: "cibLocals",
  submission: "installsVariables", undeclaredWrite: "atInstanceRoot", branchSchedule: "declarationDepthFirst", multiInstanceInputFailure: "rollback", multiInstanceCount: "javaInt",
}));

/** Each command's outcome and the activations of `U` it leaves open, as `halt` is false at the root and `stopNow` true. */
function completedOnce(mode: string, properties: Json[]): unknown[] {
  const item = (value: string): Json => ({ kind: "string", value });
  const { trace } = runScenario(looping(mode, properties), { kind: "scenario", id: "property-loop", profile: "p", stimuli: [
    { kind: "start", commandId: "start", instanceId: "I", variables: [
      { name: "halt", value: { kind: "boolean", value: false } },
      { name: "items", value: { kind: "list", value: [item("first"), item("second")] } },
      { name: "stopNow", value: { kind: "boolean", value: true } },
    ] },
    { kind: "command", commandId: "first", occurrence: { processInstanceId: "I", elementId: "U", activation: 1 }, action: { kind: "completeUserTask", values: [] } },
  ] }) as { trace: Json[] };
  return trace.flatMap((entry, index) => {
    if (entry.kind === "deployment" && entry.outcome !== "committed") return [entry];
    if (entry.kind !== "command") return [];
    const state = trace[index + 1] as { openWaits: Array<{ id: { activation: number } }> };
    return [[entry.outcome, state.openWaits.map((wait) => wait.id.activation)]];
  });
}

for (const [mode, opened] of [["sequential", [1]], ["parallel", [1, 2]]] as const) {
  test(`a property hides a ${mode} loop's input from its completion condition, which without one ends the loop`, () => {
    assert.deepEqual(completedOnce(mode, []), [["committed", opened], ["committed", []]]);
    for (const property of [taskProperty("P"), taskProperty("P", null, "__targetRef_placeholder")]) {
      assert.deepEqual(completedOnce(mode, [property]), [["committed", opened], ["committed", [2]]]);
    }
  });
}

/** `U` with `properties`, named as a variable its sibling `V` writes, on two branches of one fork. */
const forked = (properties: Json[]): Json => wired(model([
  start("S"), gateway("F", "parallel"), activity("U", userWork({ properties })),
  activity("V", userWork(), { outputs: [mapping("x", literalValue({ kind: "string", value: "v" }))] }), gateway("J", "parallel"), end("E"),
], [flow("s", "S", "F"), flow("fu", "F", "U"), flow("fv", "F", "V"), flow("uj", "U", "J"), flow("vj", "V", "J"), flow("e", "J", "E")])(base()));

test("a property without a write adds no read and no write that another branch could meet", () => {
  const bare = elementReads(forked([taskProperty("x", null, "x")]));
  assert.deepEqual(bare, elementReads(forked([])));
  assert.notDeepEqual(bare, elementReads(forked([taskProperty("x", mapping("y", variable("x")))])));
  assert.deepEqual([refusalOf(forked([taskProperty("x", null, "x")])), refusalOf(forked([]))], [null, null]);
});
