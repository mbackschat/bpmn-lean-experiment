/**
 * A raise that reaches a called root under `RaisedCallOutputs.atCalledRoot` (CIB-EXT-0034): the Call's outputs pass
 * there before the catch, except when a thrower that CIB makes no scope runs directly at that root beside another path
 * and the root's own Event Sub-Process catches. CIB's walk then visits the root first with the thrower's concurrent
 * execution and stops at that catch before its propagator sees the instance execution
 * (`tree/ActivityExecutionHierarchyWalker.java:52-54`), so nothing passes (scopes semantics PC-SCOPE-06 item 4). A
 * thrower CIB makes a scope, one with `camunda:inputOutput` parameters or a boundary other than a compensation one,
 * starts the walk at its own execution, which reaches the instance execution, as does a catcher further out, the Call's
 * own boundary included; there the outputs pass. `T` calls `Called` and has an interrupting Escalation boundary `B` on
 * `X` leading to the User Task `W`, or the called root holds the interrupting Escalation Event Sub-Process `CH` instead;
 * the called process forks into the Intermediate throw `CX` and, when busy, the User Task `CW`.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, rootScope, step, stimulusFromJson, valuesOf, variablesOf } from "./lean-paired.ts";
import type { State } from "@bpmn-lean/kernel";

import {
  activity, append, base, boundary, callWork, compensationTrigger, definitionRef, end, errorTrigger, escalationTrigger, eventSubProcess, externalWork, flow,
  gateway, literalValue, loop, mapping, scope, serviceWork, start, task, userWork, withFlows, withOptions, wired,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const cib = { raisedCallOutputs: "atCalledRoot", branchSchedule: "declarationDepthFirst", undeclaredWrite: "atInstanceRoot" };
const slot = [mapping("slot", literalValue({ kind: "string", value: "x" }))];

/** An Intermediate throw Event `id` raising the Escalation `X`. */
const throwing = (id: string): Json => ({
  event: {
    header: { id, origin: { definition: null, sourceId: id }, sourceType: "intermediateThrowEvent", parent: null },
    payload: { role: { throw: { record: { escalation: { payload: { code: "X" } } } } }, placement: "intermediate", incoming: [],
      outgoing: [], alternativeThrows: [], definitionRefs: [], envelope: { asyncBefore: false, asyncAfter: false, exclusive: null, retryCycles: [], inputs: [], outputs: [], priorities: { job: null, task: null }, listeners: [] } },
  },
});

function calling(outputs: Json[], busy: boolean, catcher: "callBoundary" | "rootEventSubProcess" = "callBoundary",
  inputs: Json[] = [], trigger: Json = escalationTrigger({ code: "X" })): Json {
  const boundaries = catcher === "callBoundary" ? [boundary("B", trigger)] : [];
  const callerTask = task(activity("T", callWork({ outputs }), { boundaries, inputs }))(base());
  const caller = catcher === "callBoundary" ? append(callerTask, activity("W", userWork())) : callerTask;
  const handler = catcher === "rootEventSubProcess"
    ? [scope("CH", eventSubProcess(escalationTrigger({ code: "X" }), true)), start("CHS", escalationTrigger({ code: "X" }), [], "CH"),
      activity("CHU", userWork(), {}, "CH"), end("CHE", "none", "CH")]
    : [];
  const children = [...(busy ? ["CS", "CG", "CX", "CE", "CW", "CE2"] : ["CS", "CX", "CE"]), ...(handler.length > 0 ? ["CH"] : [])];
  const called = append(caller, start("CS"), throwing("CX"), end("CE"),
    ...(busy ? [gateway("CG", "parallel"), activity("CW", userWork()), end("CE2")] : []), ...handler);
  const flows = busy
    ? [flow("cf1", "CS", "CG"), flow("cf2", "CG", "CX"), flow("cf3", "CG", "CW"), flow("cf4", "CX", "CE"), flow("cf5", "CW", "CE2")]
    : [flow("cf1", "CS", "CX"), flow("cf2", "CX", "CE")];
  const caught = catcher === "callBoundary" ? [flow("fb", "B", "W"), flow("fw", "W", "E")] : [flow("ch1", "CHS", "CHU"), flow("ch2", "CHU", "CHE")];
  const program = withFlows({ ...called, processes: [{ definition: definitionRef("Called"), children, variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }] },
    ...caught, ...flows);
  return withOptions(program, catcher === "rootEventSubProcess" ? { ...cib, abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed" } : cib);
}

function started(json: Json) {
  const decoded = decodeProgram(wired(json));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  const stimulus = stimulusFromJson({ commandId: "c", kind: "start", instanceId: "I", variables: [] });
  assert.ok(stimulus.ok, stimulus.ok ? "" : stimulus.refusal);
  return step(decoded.value, null, stimulus.value[1]);
}

/** The variables of the caller's root, where the Call's outputs land. */
const callerVariables = (state: State) => variablesOf(state.variables).filter(([scope]) => scope === rootScope).flatMap(([, entries]) => entries);

// CIB passes the outputs and sets the catch variables on the Call's execution (`OutputVariablesPropagator.java:42`,
// `BpmnExceptionHandler.java:146-149`), so a name the Call's own frame holds takes them there and ends with the Call;
// admission refuses the Call's input parameter (`activity.inputMappings`), so the kernel is driven past it.
const held = (name: string) => [mapping(name, literalValue({ kind: "string", value: "before" }))];

test("a raise caught at the Call's boundary passes an output its frame holds into the frame, which ends with the Call", () => {
  const outcome = started(calling(slot, false, "callBoundary", held("slot")));
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.deepEqual(callerVariables(outcome.value), []);
});

test("the Call's interrupting boundary writes a catch variable its frame holds into the frame, which ends with the Call", () => {
  const outcome = started(calling([], false, "callBoundary", held("code"), escalationTrigger({ code: "X", codeVariable: "code" })));
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.deepEqual(callerVariables(outcome.value), []);
});

// Retained CIB answer `call-raised-outputs/error-caught-at-busy-root`: the caller holds no variable after the catch.
test("a throw that is no scope, caught by the busy called root's own Event Sub-Process, passes nothing", () => {
  const outcome = started(calling(slot, true, "rootEventSubProcess"));
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.deepEqual(callerVariables(outcome.value), []);
});

test("the same throw caught at an idle called root's own Event Sub-Process passes the Call's outputs", () => {
  const outcome = started(calling(slot, false, "rootEventSubProcess"));
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.deepEqual(callerVariables(outcome.value), [["slot", { tag: "string", value: "x" }]]);
});

/**
 * The called process forks into the User Task `CW` and the Service Task `CT`, whose IL facts are `env` and `work`; `CT` fails with
 * `PART_FAILED`, which the root's interrupting Error Event Sub-Process `CH` catches. `T` maps `slot` out.
 */
function failingAtBusyRoot(env: Json, extra: Json[] = [], work: Json = serviceWork()): Json {
  const caller = task(activity("T", callWork({ outputs: slot })))(base());
  const called = append(caller, start("CS"), gateway("CG", "parallel"), activity("CT", work, env), activity("CW", userWork()),
    end("CE"), end("CE2"), scope("CH", eventSubProcess(errorTrigger({ code: "PART_FAILED" }), true)),
    start("CHS", errorTrigger({ code: "PART_FAILED" }), [], "CH"), activity("CHU", userWork(), {}, "CH"), end("CHE", "none", "CH"), ...extra);
  const children = ["CS", "CG", "CT", "CW", "CE", "CE2", "CH", ...extra.map((element) => ((Object.values(element)[0] as Json).header as Json).id as string)];
  const program = withFlows({ ...called, processes: [{ definition: definitionRef("Called"), children, variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }] },
    flow("cf1", "CS", "CG"), flow("cf2", "CG", "CT"), flow("cf3", "CG", "CW"), flow("cf4", "CT", "CE"), flow("cf5", "CW", "CE2"), flow("ch1", "CHS", "CHU"),
    flow("ch2", "CHU", "CHE"));
  return withOptions(program, { ...cib, abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed", errorPathOutputs: "mapped" });
}

function failCT(json: Json) {
  const decoded = decodeProgram(wired(json));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  const begun = started(json);
  assert.ok(begun.ok, JSON.stringify(begun));
  const stimulus = stimulusFromJson({
    commandId: "c", kind: "effectResult", occurrence: { processInstanceId: "call:1:I:1:T:1", elementId: "CT", activation: 1 },
    outcome: { kind: "businessFailure", code: "PART_FAILED", message: "failed", outputs: [] },
  });
  assert.ok(stimulus.ok, stimulus.ok ? "" : stimulus.refusal);
  const outcome = step(decoded.value, begun.value, stimulus.value[1]);
  assert.ok(outcome.ok, JSON.stringify(outcome));
  return outcome.value;
}

// Probe P5 `busy-root-scope-thrower`: CIB passes the Call's outputs for a raising Service Task with an output parameter.
test("a raising Service Task with parameters at a busy called root passes the Call's outputs before the root's catch", () => {
  const wiring = [mapping("wiring", literalValue({ kind: "string", value: "w" }))];
  assert.deepEqual(callerVariables(failCT(failingAtBusyRoot({ outputs: wiring }))), [["slot", { tag: "string", value: "x" }]]);
});

test("a raising Service Task with an Error boundary at a busy called root passes the Call's outputs", () => {
  const boundaries = [boundary("CB", errorTrigger({ code: "OTHER" }))];
  const json = failingAtBusyRoot({ boundaries }, [end("CBE")]);
  assert.deepEqual(callerVariables(failCT(withFlows(json, flow("cb1", "CB", "CBE")))), [["slot", { tag: "string", value: "x" }]]);
});

// `BpmnParse.java:3290-3301`: a compensation boundary takes the Activity as its event scope without making it one.
test("a raising Service Task whose only boundary is a compensation one passes nothing at a busy called root", () => {
  const boundaries = [boundary("CC", compensationTrigger, { interrupting: false })];
  const handler = activity("CU", "manual", { forCompensation: true, incoming: [], outgoing: [] });
  assert.deepEqual(callerVariables(failCT(failingAtBusyRoot({ compensationHandlers: ["CU"], boundaries }, [handler]))), []);
});

// A Multi-Instance thrower raises in its instance's scope inside the body, which CIB always makes a scope, so the walk
// reaches the instance execution (`BpmnParse.java:4799-4814`).
test("a raising Multi-Instance Service Task at a busy called root passes the Call's outputs", () => {
  const one = loop({ count: { cardinality: { count: literalValue({ kind: "integer", value: 1 }) } }, inputDataItem: null, outputDataItem: null });
  assert.deepEqual(callerVariables(failCT(failingAtBusyRoot({ multiInstance: one }))), [["slot", { tag: "string", value: "x" }]]);
});

// CIB parses an external task as a scope for its work alone (`BpmnParse.java:2556`).
test("a raising external Service Task without parameters or boundaries passes the Call's outputs at a busy called root", () => {
  assert.deepEqual(callerVariables(failCT(failingAtBusyRoot({}, [], externalWork()))), [["slot", { tag: "string", value: "x" }]]);
});

test("a raising Service Task without parameters or boundaries passes nothing at a busy called root", () => {
  assert.deepEqual(callerVariables(failCT(failingAtBusyRoot({}))), []);
});

// CIB keeps an inactive concurrent execution for an arrival waiting at a join (`Ctx.lastPath`), so the throw runs on a
// concurrent execution of its own.
test("an arrival parked at a called root's join makes the root busy, and a throw that is no scope passes nothing", () => {
  const caller = task(activity("T", callWork({ outputs: slot })))(base());
  const called = append(caller, start("CS"), gateway("CG", "parallel"), gateway("CJ", "parallel"), throwing("CX"), end("CE"),
    scope("CH", eventSubProcess(escalationTrigger({ code: "X" }), true)), start("CHS", escalationTrigger({ code: "X" }), [], "CH"),
    activity("CHU", userWork(), {}, "CH"), end("CHE", "none", "CH"));
  const program = withFlows({ ...called, processes: [{ definition: definitionRef("Called"),
    children: ["CS", "CG", "CJ", "CX", "CE", "CH"], variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }] },
  flow("cf1", "CS", "CG"), flow("cf2", "CG", "CJ"), flow("cf3", "CG", "CX"), flow("cf4", "CX", "CJ"), flow("cf5", "CJ", "CE"),
  flow("ch1", "CHS", "CHU"), flow("ch2", "CHU", "CHE"));
  const outcome = started(withOptions(program, { ...cib, abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed" }));
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.deepEqual(callerVariables(outcome.value), []);
});

// Retained CIB answer `escalation-busy-called-root/caught-at-busy-called-root`: the Call's boundary catches at a busy
// root and CIB commits with the Call's output written.
test("a raise from a busy called root caught by the Call's boundary passes the Call's outputs before the catch", () => {
  const outcome = started(calling(slot, true));
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.deepEqual(valuesOf(outcome.value.openItems).map((item) => item.element), ["W"]);
  assert.deepEqual(variablesOf(outcome.value.variables).flatMap(([, entries]) => entries), [["slot", { tag: "string", value: "x" }]]);
});

test("a raise caught at an idle called root passes the Call's outputs before the catch", () => {
  const outcome = started(calling(slot, false));
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.deepEqual(valuesOf(outcome.value.openItems).map((item) => item.element), ["W"]);
  assert.deepEqual(variablesOf(outcome.value.variables).flatMap(([, entries]) => entries), [["slot", { tag: "string", value: "x" }]]);
});

// CIB-EXT-0034 passes the `camunda:out` mappings only: CIB reads no Call Data Association (CIB-LIM-0013), and BPMN maps
// no output of a Call that ends abnormally, so a raised return writes none of them.
test("a raise caught at an idle called root passes none of the Call's Data Output Associations", () => {
  const associated = [mapping("slot", literalValue({ kind: "string", value: "x" }), "dataAssociation")];
  const outcome = started(calling(associated, false));
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.deepEqual(valuesOf(outcome.value.openItems).map((item) => item.element), ["W"]);
  assert.deepEqual(variablesOf(outcome.value.variables).flatMap(([, entries]) => entries), []);
});

test("a raise caught at a busy called root whose Call maps nothing commits", () => {
  const outcome = started(calling([], true));
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.deepEqual(valuesOf(outcome.value.openItems).map((item) => item.element), ["W"]);
});

// CIB sets a catch variable on the execution of the catcher's event scope (`BpmnExceptionHandler.java:146-153`), which
// for a boundary on a Call is the Call's execution in the caller, not the called instance (CIB-EXT-0028).
test("a Call boundary's catch variables are written in the caller, not in the called instance", () => {
  const caller = append(task(activity("T", callWork(), {
    boundaries: [boundary("B", errorTrigger({ code: "FAIL", codeVariable: "code", messageVariable: "message" }))],
  }))(base()), activity("W", userWork()));
  const called = append(caller, start("CS"), end("CE", { error: { payload: { code: "FAIL", message: { literal: { value: "boom" } } } } }));
  const program = withFlows({ ...called, processes: [{ definition: definitionRef("Called"), children: ["CS", "CE"], variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }] },
    flow("fb", "B", "W"), flow("fw", "W", "E"), flow("cf1", "CS", "CE"));
  const outcome = started(withOptions(program, { errorCatchVariables: "eventScope", undeclaredWrite: "atInstanceRoot" }));
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.deepEqual(valuesOf(outcome.value.openItems).map((item) => item.element), ["W"]);
  assert.deepEqual(variablesOf(outcome.value.variables).flatMap(([, entries]) => entries),
    [["code", { tag: "string", value: "FAIL" }], ["message", { tag: "string", value: "boom" }]]);
});
