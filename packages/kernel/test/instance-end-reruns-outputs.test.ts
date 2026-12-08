/**
 * An instance end that reruns output parameters (`RootOutputsRerun`, CIB-LIM-0006): a flow node with output
 * parameters that leaves by no flow directly in its instance's root, as the last path there, ends the instance by a
 * command CIB rolls back, since it runs the parameters again as it destroys the process-instance execution, which has
 * no parent scope (probes P1, P1b). The standards reading knows no output parameters: the path ends and the instance
 * completes. Every program here is `S -> ...` with the leaving node `T`, a User Task with the output parameter
 * `decision`, unless the test says otherwise.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, step, stimulusFromJson, valuesOf } from "./lean-paired.ts";
import type { Program, State } from "@bpmn-lean/kernel";

import {
  activity, base, callWork, definitionRef, append, end, flow, gateway, literalValue, loop, mapping, scope, start, terminateThrow, userWork,
  withFlows, withOptions, wired,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const cib = {
  unhandledError: "endsThrowingPath", rootOutputsRerun: "rollsBack", branchSchedule: "declarationDepthFirst",
  errorPathOutputs: "mapped", undeclaredWrite: "atInstanceRoot", levelEnd: "implicit", abnormalScopeEnd: "completesNormally",
  conditionOrder: "beforeOutputs",
};
const kept = { ...cib, rootOutputsRerun: "none" };
const decision = [mapping("decision", literalValue({ kind: "string", value: "approved" }))];
const rolledBack = { ok: false, failure: { tag: "rolledBack", code: "instance-end-reruns-outputs" } };

const stimulus = (json: Json) => {
  const decoded = stimulusFromJson({ commandId: "c", ...json });
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  return decoded.value[1];
};

function program(json: Json): Program {
  const decoded = decodeProgram(wired(json));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  return decoded.value;
}

function started(decoded: Program): State {
  const outcome = step(decoded, null, stimulus({ kind: "start", instanceId: "I", variables: [] }));
  assert.ok(outcome.ok, JSON.stringify(outcome));
  return outcome.value;
}

const complete = (decoded: Program, state: State, element: string, instance = "I") =>
  step(decoded, state, stimulus({
    kind: "command", occurrence: { processInstanceId: instance, elementId: element, activation: 1 },
    action: { kind: "completeUserTask", values: [] },
  }));

/** `S -> T`, where `T` is `element` and leaves by no flow. */
const alone = (element: Json): Json => ({ ...base(), elements: [start("S"), element], flows: [flow("f1", "S", "T")] });

/** `S -> G`, a Parallel fork to `T`, which leaves by no flow, and to `E`, an End the start reaches first. */
const besideEnded = (): Json => ({
  ...base(),
  elements: [start("S"), gateway("G", "parallel"), activity("T", userWork(), { outputs: decision }), end("E")],
  flows: [flow("f1", "S", "G"), flow("fe", "G", "E"), flow("ft", "G", "T")],
});

test("a root User Task with output parameters that ends the last path by no flow rolls back under CIB's reading", () => {
  const decoded = program(withOptions(alone(activity("T", userWork(), { outputs: decision })), cib));
  assert.deepEqual(complete(decoded, started(decoded), "T"), rolledBack);
});

// `ConditionOrder.beforeOutputs`, which the CIB profiles select, resolves the leave to no flows before the writes;
// the other order leaves it for the outflow to resolve.
test("the same leave rolls back when the outflow resolves it after the writes", () => {
  const decoded = program(withOptions(alone(activity("T", userWork(), { outputs: decision })), { ...cib, conditionOrder: "afterOutputs" }));
  assert.deepEqual(complete(decoded, started(decoded), "T"), rolledBack);
});

test("without the rerun the same leave completes the instance", () => {
  const decoded = program(withOptions(alone(activity("T", userWork(), { outputs: decision })), kept));
  const outcome = complete(decoded, started(decoded), "T");
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.equal(outcome.value.status, "completed");
});

test("a root User Task without output parameters ends the last path and completes the instance", () => {
  const decoded = program(withOptions(alone(activity("T", userWork())), cib));
  const outcome = complete(decoded, started(decoded), "T");
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.equal(outcome.value.status, "completed");
});

// The parameters CIB reruns are its own `camunda:outputParameter`s; a Data Output Association it never reads is none.
test("a root User Task whose only outputs are Data Associations completes the instance", () => {
  const associated = [mapping("decision", literalValue({ kind: "string", value: "approved" }), "dataAssociation")];
  const decoded = program(withOptions(alone(activity("T", userWork(), { outputs: associated })), cib));
  const outcome = complete(decoded, started(decoded), "T");
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.equal(outcome.value.status, "completed");
});

test("a root Sub-Process with output parameters that completes by no flow as the last path rolls back", () => {
  const json = {
    ...base(),
    elements: [start("S"), scope("T", "embedded", {}, { outputs: decision }), start("PS", null, [], "T"),
      activity("U", userWork(), {}, "T"), end("PE", "none", "T")],
    flows: [flow("f1", "S", "T"), flow("p1", "PS", "U"), flow("p2", "U", "PE")],
  };
  const decoded = program(withOptions(json, cib));
  assert.deepEqual(complete(decoded, started(decoded), "U"), rolledBack);
});

// CIB-INT-0007 completes a Sub-Process a Terminate End inside ends, so its leave by no flow reruns its parameters too.
test("a Terminate End inside a root Sub-Process with output parameters and no outflow rolls back", () => {
  const json = {
    ...base(),
    elements: [start("S"), scope("T", "embedded", {}, { outputs: decision }), start("PS", null, [], "T"),
      gateway("PG", "parallel", {}, "T"), activity("U", userWork(), {}, "T"), activity("V", userWork(), {}, "T"),
      end("PT", terminateThrow, "T"), end("PE", "none", "T")],
    flows: [flow("f1", "S", "T"), flow("p1", "PS", "PG"), flow("p2", "PG", "U"), flow("p3", "PG", "V"), flow("p4", "U", "PT"),
      flow("p5", "V", "PE")],
  };
  const decoded = program(withOptions(json, cib));
  const state = started(decoded);
  assert.deepEqual(valuesOf(state.openItems).map((item) => item.element).sort(), ["U", "V"]);
  assert.deepEqual(complete(decoded, state, "U"), rolledBack);
});

// A called instance's root has no parent scope either: the command of the caller rolls back with it.
test("a called root's User Task with output parameters that ends its last path by no flow rolls back", () => {
  const caller = withFlows(append({ ...base(), elements: [start("S"), activity("T", callWork()), end("E")] },
    start("CS"), activity("CT", userWork(), { outputs: decision })), flow("cf1", "CS", "CT"));
  const json = { ...caller, processes: [{ definition: definitionRef("Called"), children: ["CS", "CT"], variables: [], executable: true, declarations: [] }] };
  const decoded = program(withOptions(json, cib));
  assert.deepEqual(complete(decoded, started(decoded), "CT", "call:1:I:1:T:1"), rolledBack);
});

// CIB prunes the ended branch's execution, so the remaining one is the root's last path again.
test("the root's last path after a concurrent branch ended rolls back as the only one does", () => {
  const decoded = program(withOptions(besideEnded(), cib));
  const state = started(decoded);
  assert.deepEqual(valuesOf(state.openItems).map((item) => item.element), ["T"]);
  assert.deepEqual(complete(decoded, state, "T"), rolledBack);
});

test("under the standards reading the root's last path ending by no flow completes the instance", () => {
  const decoded = program(withOptions(besideEnded(), { undeclaredWrite: "atInstanceRoot" }));
  const outcome = complete(decoded, started(decoded), "T");
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.equal(outcome.value.status, "completed");
});

test("a leave by no flow beside another open path commits, and the instance completes with that path", () => {
  const json = {
    ...base(),
    elements: [start("S"), gateway("G", "parallel"), activity("T", userWork(), { outputs: decision }), activity("W", userWork()), end("E")],
    flows: [flow("f1", "S", "G"), flow("ft", "G", "T"), flow("fw", "G", "W"), flow("fe", "W", "E")],
  };
  const decoded = program(withOptions(json, cib));
  const left = complete(decoded, started(decoded), "T");
  assert.ok(left.ok, JSON.stringify(left));
  assert.equal(left.value.status, "running");
  const done = complete(decoded, left.value, "W");
  assert.ok(done.ok, JSON.stringify(done));
  assert.equal(done.value.status, "completed");
});

// CIB refuses output parameters on a Multi-Instance Activity at deployment (`BpmnParse.java:4854-4856`), so no run of
// one has a rerun to transcribe; the kernel, which admits it, ends the instance.
test("a Multi-Instance Activity with output parameters ending the last path by no flow completes the instance", () => {
  const json = withOptions(alone(activity("T", "manual", { outputs: decision, multiInstance: loop({ outputDataItem: null }) })), cib);
  const items = { name: "items", value: { kind: "stringList", value: ["a"] } };
  const outcome = step(program(json), null, stimulus({ kind: "start", instanceId: "I", variables: [items] }));
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.equal(outcome.value.status, "completed");
});
