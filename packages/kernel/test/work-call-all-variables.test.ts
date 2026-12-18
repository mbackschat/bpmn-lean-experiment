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

import { decodeProgram, step, stimulusFromJson, valuesOf, variablesOf } from "./lean-paired.ts";
import type { Outcome, Program, State } from "@bpmn-lean/kernel";

import {
  activity, allVariables, append, base, callWork, definitionRef, flow, literalValue, mapping, start, task, userWork, wired,
  withFlows, withOptions,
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
