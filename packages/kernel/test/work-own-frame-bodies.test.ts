/**
 * R-56: the bodies of a Manual, Script and Call Activity read and write as every other work kind's do, through the
 * occurrence's own frame (R-49), so admitting a trait on them later (`activity.inputMappings`,
 * `activity.outputMappings`) is an admission change only. CIB runs a Manual Task as any task, its output parameters at
 * its end (`BpmnParse.java:4828-4831`); a script reads its own execution (`ScriptTaskActivityBehavior`), and a Call
 * evaluates `camunda:in` and its business key on the Call's execution (`CallableElementActivityBehavior.java:116`,
 * `:128`). Admission refuses each model here, so the kernel is driven past it.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, hostView, rootScope, step, stimulusFromJson, valuesOf, variablesOf } from "./lean-paired.ts";
import type { Outcome, Program, State } from "@bpmn-lean/kernel";

import {
  activity, append, base, boundary, callWork, definitionRef, end, escalationTrigger, literalValue, mapping, receiveWork, scriptWork,
  start, task, text, userWork, variable, wired, withFlows, withOptions, flow,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const str = (value: string): Json => ({ kind: "string", value });
const own: Json = { inputs: [mapping("k", literalValue(str("own")))] };

function decoded(json: Json): Program {
  const result = decodeProgram(wired(json));
  assert.ok(result.ok, result.ok ? "" : result.refusal);
  return result.value;
}

function apply(program: Program, state: State | null, raw: Json): Outcome {
  const stimulus = stimulusFromJson({ commandId: "c", ...raw });
  assert.ok(stimulus.ok, stimulus.ok ? "" : stimulus.refusal);
  return step(program, state, stimulus.value[1]);
}

function started(program: Program): State {
  const outcome = apply(program, null, { kind: "start", instanceId: "I", variables: [] });
  assert.ok(outcome.ok, JSON.stringify(outcome));
  return outcome.value;
}

test("a Manual Task writes its output parameters as it leaves, as a plain Task does", () => {
  const leaving = (work: Json | string) => started(decoded(withOptions(
    task(activity("T", work, { outputs: [mapping("done", literalValue(str("yes")))] }))(base()), { undeclaredWrite: "atInstanceRoot" })));
  for (const work of ["none", "manual"]) {
    const root = new Map(variablesOf(leaving(work).variables)).get(rootScope);
    assert.deepEqual(root, [["done", { tag: "string", value: "yes" }]], work);
  }
});

test("a Script Task's snapshot reads its own frame, its input mappings included", () => {
  const program = decoded(withOptions(task(activity("T", scriptWork({ format: "javascript", source: "k" }), own))(base()),
    { scriptTask: "javascript", evaluator: "juel" }));
  const effect = hostView(program, started(program)).openWaits[0]?.view.effect ?? null;
  assert.deepEqual(effect?.arguments, [["k", { tag: "string", value: "own" }]]);
});

test("a Call evaluates its camunda:in copies and business key in its own frame", () => {
  const called = withFlows(
    append(task(activity("T", callWork({ inputs: [mapping("ck", variable("k"))], businessKeys: [variable("k")] }), own))(base()),
      start("CS"), activity("CT", receiveWork({ messageRef: "M", name: text("M") }), { incoming: [], outgoing: [] }), end("CE")),
    flow("CS_out", "CS", "CT"), flow("CE_in", "CT", "CE"));
  const program = decoded(withOptions({
    ...called,
    processes: [{ definition: definitionRef("Called"), children: ["CS", "CT", "CE"], variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }],
  }, { messageCorrelation: "apiCriteria", calledBusinessKey: "evaluated" }));
  const state = started(program);
  const root = valuesOf(state.scopes).find((entry) => entry.calledInstance !== null);
  assert.ok(root !== undefined);
  assert.deepEqual(new Map(variablesOf(state.variables)).get(root.id), [["ck", { tag: "string", value: "own" }]]);
  const delivered = apply(program, state, {
    kind: "deliver", occurrence: { processInstanceId: "call:1:I:1:T:1", elementId: "CT", activation: 1 },
    trigger: { kind: "message", channel: { kind: "directMessage", messageId: "M" } },
    correlation: [{ target: { kind: "businessKey" }, expected: { kind: "string", value: "own" } }], variables: [],
  });
  assert.ok(delivered.ok, JSON.stringify(delivered));
});

test("a Call decides whether its copied Data Input is available in its own frame, where it copies it", () => {
  const called = withFlows(
    append(task(activity("T", callWork({ inputs: [mapping("ck", variable("k"), "dataAssociation")] }), own))(base()),
      start("CS"), activity("CT", userWork(), { incoming: [], outgoing: [] }), end("CE")),
    flow("CS_out", "CS", "CT"), flow("CE_in", "CT", "CE"));
  const state = started(decoded({
    ...called,
    processes: [{ definition: definitionRef("Called"), children: ["CS", "CT", "CE"], variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }],
  }));
  const root = valuesOf(state.scopes).find((entry) => entry.calledInstance !== null);
  assert.ok(root !== undefined, "the Call is held although its frame holds the copy's source");
  assert.deepEqual(new Map(variablesOf(state.variables)).get(root.id), [["ck", { tag: "string", value: "own" }]]);
});

/**
 * R-56 (c): `T` copies `c = "copied"` out of `Called` and maps the output parameter `p` from it, which CIB runs as the
 * Call's execution ends, after the copies (`ExecutionEntity.java:518-525`); with `raising`, `Called` ends in the
 * Escalation `X`, which `T`'s interrupting boundary `B` catches into the User Task `W`, and the cancel that destroys
 * the Call's execution runs `p` as well (`PvmAtomicOperationCancelActivity.java:60`).
 */
function returning(raising: boolean): State {
  const env = { outputs: [mapping("p", variable("c"))], boundaries: raising ? [boundary("B", escalationTrigger({ code: "X" }))] : [] };
  const called = withFlows(
    append(task(activity("T", callWork({ outputs: [mapping("c", literalValue(str("copied")))] }), env))(base()),
      start("CS"), end("CE", raising ? { escalation: { payload: { code: "X" } } } : "none"), activity("W", userWork())),
    flow("CS_out", "CS", "CE"), ...(raising ? [flow("fb", "B", "W")] : []));
  return started(decoded(withOptions({
    ...called,
    processes: [{ definition: definitionRef("Called"), children: ["CS", "CE"], variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }],
  }, { undeclaredWrite: "atInstanceRoot", outputContext: "activityScope", raisedCallOutputs: "atCalledRoot", errorPathOutputs: "mapped" })));
}

for (const raising of [false, true]) {
  test(`a Call runs its output parameters ${raising ? "when its own interrupting boundary catches" : "as it returns"}, after its out copies`, () => {
    const root = new Map(variablesOf(returning(raising).variables)).get(rootScope);
    assert.deepEqual(root, [["c", { tag: "string", value: "copied" }], ["p", { tag: "string", value: "copied" }]]);
  });
}
