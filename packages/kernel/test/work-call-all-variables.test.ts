/**
 * R-34, the in direction: a Call's `camunda:in variables="all"` entry copies every variable visible from the Call's own
 * frame, the nearest holder of each name, or with `local="true"` the frame's own variables
 * (`CallableElementParameter.java:54-60`, `AbstractVariableScope.java:77-127`), into one map with the value copies in
 * document order, a later entry replacing an earlier one of the same name (`CallableElement.java:127-135`), set after
 * the called initiator (`PvmExecutionImpl.java:278-295`, R-61). Admission refuses the entry (`work.call.propagateAll`), so
 * the kernel is driven past it.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, hostView, rootScope, step, stimulusFromJson, valuesOf, variablesOf } from "./lean-paired.ts";
import type { Outcome, Program, State } from "@bpmn-lean/kernel";

import {
  activity, allVariables, append, base, boundary, callWork, definitionRef, end, escalationTrigger, flow, literalValue, loop, mapping,
  start, task, userWork, wired, withFlows, withOptions,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const str = (value: string): Json => ({ kind: "string", value });
const held = (value: string): unknown => ({ tag: "string", value });

/** `CS`, the called process's none start, naming `starter` when `named`. */
function calledStart(named: boolean): Json {
  const element = start("CS");
  const body = element.start as Json;
  return { start: { ...body, payload: { ...(body.payload as Json), initiator: named ? "starter" : null } } };
}

/**
 * `S -> T -> E`, `T` calling `Called` with `inputs` and its own input local `k = "own"`; `Called`'s start `CS` leads to
 * the User Task `CW`, so the called root stays.
 */
function program(inputs: Json[], named = false): Program {
  const calling = task(activity("T", callWork({ inputs }), { inputs: [mapping("k", literalValue(str("own")))] }))(base());
  const shaped = withFlows(append(calling, calledStart(named), activity("CW", userWork(), { incoming: [], outgoing: [] })),
    flow("CS_out", "CS", "CW"));
  const result = decodeProgram(wired(withOptions({
    ...shaped,
    processes: [{ definition: definitionRef("Called"), children: ["CS", "CW"], variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }],
  }, { initiator: named ? "installsActor" : "refused" })));
  assert.ok(result.ok, result.ok ? "" : result.refusal);
  return result.value;
}

/** The called root's variables once a start with `a = "root"` and `starter = "caller"` ran. */
function calledRoot(target: Program): unknown {
  const stimulus = stimulusFromJson({
    commandId: "c", kind: "start", instanceId: "I", issuer: { userId: "alice" },
    variables: [{ name: "a", value: str("root") }, { name: "starter", value: str("caller") }],
  });
  assert.ok(stimulus.ok, stimulus.ok ? "" : stimulus.refusal);
  const outcome: Outcome = step(target, null, stimulus.value[1]);
  assert.ok(outcome.ok, JSON.stringify(outcome));
  const state: State = outcome.value;
  const root = valuesOf(state.scopes).find((entry) => entry.calledInstance !== null);
  assert.ok(root !== undefined);
  return new Map(variablesOf(state.variables)).get(root.id);
}

test("an all entry copies every variable the Call's frame sees, its own input locals included", () => {
  assert.deepEqual(calledRoot(program([allVariables()])), [["a", held("root")], ["k", held("own")], ["starter", held("caller")]]);
});

test("a local all entry copies only the Call's own frame", () => {
  assert.deepEqual(calledRoot(program([allVariables(true)])), [["k", held("own")]]);
});

test("an all entry and a value copy of one name: the later in document order wins", () => {
  assert.deepEqual(calledRoot(program([mapping("a", literalValue(str("copied"))), allVariables(true)])), [["a", held("copied")], ["k", held("own")]]);
  assert.deepEqual(calledRoot(program([mapping("k", literalValue(str("copied"))), allVariables(true)])), [["k", held("own")]]);
  assert.deepEqual(calledRoot(program([allVariables(true), mapping("k", literalValue(str("copied")))])), [["k", held("copied")]]);
});

test("an all entry replaces the called initiator, as CIB sets the copies after it", () => {
  assert.deepEqual(calledRoot(program([allVariables(true)], true)), [["k", held("own")], ["starter", held("alice")]]);
  assert.deepEqual(calledRoot(program([allVariables()], true)), [["a", held("root")], ["k", held("own")], ["starter", held("caller")]]);
});

/**
 * R-34, the out direction: a `camunda:out variables="all"` entry copies every variable of the called root, which has no
 * parent variable scope, CIB dropping the body's three counters from the outward map
 * (`CallableElementActivityBehavior.java:48`, `:160-167`), at the return and, under `raisedCallOutputs`, when a raise
 * leaves the called instance (`OutputVariablesPropagator.java:36-42`). `T` copies `x` and two counters into `Called`,
 * which ends at once, by the Escalation `X` its boundary `B` catches when `raising`.
 */
function returning(outputs: Json[], raising = false, localValues = "outputSet"): State {
  const inputs = [mapping("x", literalValue(str("called"))), mapping("nrOfInstances", literalValue(str("5"))),
    mapping("loopCounter", literalValue(str("1")))];
  const env = { boundaries: raising ? [boundary("B", escalationTrigger({ code: "X" }))] : [] };
  const called = withFlows(
    append(task(activity("T", callWork({ inputs, outputs }), env))(base()), start("CS"),
      end("CE", raising ? { escalation: { payload: { code: "X" } } } : "none"), activity("W", userWork())),
    flow("CS_out", "CS", "CE"), ...(raising ? [flow("fb", "B", "W")] : []));
  const result = decodeProgram(wired(withOptions({
    ...called,
    processes: [{ definition: definitionRef("Called"), children: ["CS", "CE"], variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }],
  }, { undeclaredWrite: "atInstanceRoot", raisedCallOutputs: "atCalledRoot", errorPathOutputs: "mapped", localValues })));
  assert.ok(result.ok, result.ok ? "" : result.refusal);
  const stimulus = stimulusFromJson({ commandId: "c", kind: "start", instanceId: "I", variables: [] });
  assert.ok(stimulus.ok, stimulus.ok ? "" : stimulus.refusal);
  const outcome = step(result.value, null, stimulus.value[1]);
  assert.ok(outcome.ok, JSON.stringify(outcome));
  return outcome.value;
}

const rootHeld = (state: State): unknown => new Map(variablesOf(state.variables)).get(rootScope);

for (const raising of [false, true]) {
  test(`an out all entry copies the called root's variables but the body's counters ${raising ? "when a raise leaves the called instance" : "at the return"}`, () => {
    assert.deepEqual(rootHeld(returning([allVariables()], raising)), [["loopCounter", held("1")], ["x", held("called")]]);
  });
}

test("an out all entry and a value copy of one name: the later in document order wins", () => {
  assert.deepEqual(rootHeld(returning([mapping("x", literalValue(str("copied"))), allVariables()])),
    [["loopCounter", held("1")], ["x", held("called")]]);
  assert.deepEqual(rootHeld(returning([allVariables(), mapping("x", literalValue(str("copied")))])),
    [["loopCounter", held("1")], ["x", held("copied")]]);
});

test("a local out all entry keeps the counters, as CIB filters only the outward map, landing where the Call's locals live", () => {
  // Without `localValues: activityLocals` the Call has no frame, so its locals live in the enclosing root (R-50).
  assert.deepEqual(rootHeld(returning([allVariables(true)])), [["loopCounter", held("1")], ["nrOfInstances", held("5")], ["x", held("called")]]);
});

/**
 * A raise's pass sets the local map where the return sets it, on the Call's own execution
 * (`OutputVariablesPropagator.java:36-42`, `CallableElementActivityBehavior.java:139`): into the enclosing root when the
 * Call has no frame, and into its frame under `localValues: activityLocals`, which the catch removes with the Call, so
 * nothing reaches the caller's root.
 */
test("a raise's local out all entry lands where the Call's locals live, not outward", () => {
  assert.deepEqual(rootHeld(returning([allVariables(true)], true)),
    [["loopCounter", held("1")], ["nrOfInstances", held("5")], ["x", held("called")]]);
  assert.deepEqual(rootHeld(returning([allVariables(true)], true, "activityLocals")), []);
  assert.deepEqual(rootHeld(returning([allVariables(), allVariables(true)], true, "activityLocals")),
    [["loopCounter", held("1")], ["x", held("called")]]);
});

/**
 * A parallel Multi-Instance Call with both all entries under `MultiInstanceCounters.cibLocals`: each called root receives
 * the instance's `loopCounter` and the body's counters, and the outward map writes `loopCounter` back to the instance
 * that holds it, unchanged, so the instance's count check (CIB-LIM-0020, `countInstance`) passes and the body completes.
 */
test("a looping Call's all entries write its loopCounter back through the counter check", () => {
  const looping = activity("T", callWork({ inputs: [allVariables()], outputs: [allVariables()] }),
    { multiInstance: loop({ inputDataItem: null, outputDataItem: null }) });
  const called = withFlows(append(task(looping)(base()), start("CS"), end("CE", "none")), flow("CS_out", "CS", "CE"));
  const result = decodeProgram(wired(withOptions({
    ...called,
    processes: [{ definition: definitionRef("Called"), children: ["CS", "CE"], variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }],
  }, { undeclaredWrite: "atInstanceRoot", multiInstanceCounters: "cibLocals" })));
  assert.ok(result.ok, result.ok ? "" : result.refusal);
  const stimulus = stimulusFromJson({
    commandId: "c", kind: "start", instanceId: "I", variables: [{ name: "items", value: { kind: "stringList", value: ["a", "b"] } }],
  });
  assert.ok(stimulus.ok, stimulus.ok ? "" : stimulus.refusal);
  const outcome = step(result.value, null, stimulus.value[1]);
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.equal(outcome.value.status, "completed");
});

/**
 * CIB-LIM-0020's check fires for a looping Call's out copies: the called User Task `CW` sets `loopCounter`, which the
 * in-all copied into the called root, and the out-all writes the changed value back to the instance that holds it, so the
 * instance's count finds its counter replaced and the run is `unsupported`, in both loop modes.
 */
function counterWriteBack(mode: string): Outcome {
  const looping = activity("T", callWork({ inputs: [allVariables()], outputs: [allVariables()] }),
    { multiInstance: loop({ mode, inputDataItem: null, outputDataItem: null }) });
  const called = withFlows(append(task(looping)(base()), start("CS"), activity("CW", userWork(), { incoming: [], outgoing: [] }), end("CE", "none")),
    flow("CS_out", "CS", "CW"), flow("CW_out", "CW", "CE"));
  const result = decodeProgram(wired(withOptions({
    ...called,
    processes: [{ definition: definitionRef("Called"), children: ["CS", "CW", "CE"], variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }],
  }, { submission: "installsVariables", undeclaredWrite: "atInstanceRoot", multiInstanceCounters: "cibLocals" })));
  assert.ok(result.ok, result.ok ? "" : result.refusal);
  const apply = (state: State | null, raw: Json): Outcome => {
    const stimulus = stimulusFromJson({ commandId: "c", ...raw });
    assert.ok(stimulus.ok, stimulus.ok ? "" : stimulus.refusal);
    return step(result.value, state, stimulus.value[1]);
  };
  const started = apply(null, { kind: "start", instanceId: "I", variables: [{ name: "items", value: { kind: "stringList", value: ["a"] } }] });
  assert.ok(started.ok, JSON.stringify(started));
  const wait = hostView(result.value, started.value).openWaits.find((open) => open.id.element === "CW");
  assert.ok(wait !== undefined);
  return apply(started.value, {
    kind: "command", occurrence: { processInstanceId: wait.id.processInstanceId, elementId: wait.id.element, activation: wait.id.activation }, action: { kind: "completeUserTask", values: [{ name: "loopCounter", value: { kind: "integer", value: 7 } }] },
  });
}

for (const mode of ["parallel", "sequential"]) {
  test(`a ${mode} Call's out all entry writing back a changed loopCounter is unsupported, CIB-LIM-0020's check`, () => {
    assert.deepEqual(counterWriteBack(mode),
      { ok: false, failure: { tag: "unsupported", code: "multiInstance.resultShadowsInstance" } });
  });
}
