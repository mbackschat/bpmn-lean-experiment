/**
 * A called instance's start writes under `eachWrite` (CIB-LIM-0200): CIB starts a called instance with the Call's inputs
 * as it starts a root instance, so their variable events, and the called process's initiator's, are delayed and offered
 * at its start Event's activity start, and a non-interrupting Conditional Event Sub-Process start of the called root that
 * fired at its first evaluation fires again for each one its filters pass (CIB-INT-0100). The kernel installs them
 * without a write event, so exactly that run is `unsupported` (`call-start-conditional-writes`); a filter no input passes,
 * a condition false at the first evaluation, an interrupting start and `edge` stay committed.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { Outcome, Program, State } from "@bpmn-lean/kernel";

import { decodeProgram, step, stimulusFromJson } from "./lean-paired.ts";
import {
  activity, callWork, definitionRef, end, eventSubProcess, flow, juel, mapping, scope, start, userWork, variable,
} from "./admission-refusal-support.ts";
import { model, populator, type Json } from "./population-support.ts";

const populate = populator("called-start-writes");
const eachWrite = { evaluator: "juel", conditionalRetrigger: "eachWrite", abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed", submission: "installsVariables" };
const edge = { evaluator: "juel" };

const bool = (value: boolean): Json => ({ kind: "boolean", value });
/** `${x}` with CIB's filters. */
const onX = (variableName: string | null, variableEvents: string[] = []): Json =>
  ({ condition: { payload: { condition: juel({ identifier: { name: "x" } }), variableName, variableEvents } } });
/** The constant `${true}` with CIB's filters. */
const always = (variableName: string | null, variableEvents: string[] = []): Json =>
  ({ condition: { payload: { condition: juel({ bool: { value: true } }), variableName, variableEvents } } });

/**
 * `S -> T -> E`, `T` calling `Called` with the copies `inputs`; `Called` runs `CS -> CW -> CE` beside the Event
 * Sub-Process `H`, whose start `HS` holds on `trigger` and leads to the User Task `HU`. `CS` names the initiator `starter`
 * when `named`.
 */
const calling = (trigger: Json, options: Json, over: { inputs?: Json[]; interrupting?: boolean; named?: boolean } = {}): Json => {
  const program = model("Calling", [start("S"), activity("T", callWork({ inputs: over.inputs ?? [mapping("x", variable("x"), "callVariable")] })),
    end("E"), start("CS"), activity("CW", userWork()), end("CE"),
    scope("H", eventSubProcess(trigger, over.interrupting ?? false)), start("HS", trigger, [], "H"), activity("HU", userWork(), {}, "H"),
    end("HE", "none", "H")],
  [flow("s", "S", "T"), flow("t", "T", "E"), flow("c1", "CS", "CW"), flow("c2", "CW", "CE"), flow("h1", "HS", "HU"), flow("h2", "HU", "HE")],
  options);
  const elements = (program.elements as Json[]).map((element) => {
    const declared = element.start as Json | undefined;
    if (declared === undefined || ((declared.header as Json).id) !== "CS") return element;
    const payload = declared.payload as Json;
    return {
      start: {
        ...declared,
        payload: { ...payload, initiator: over.named === true ? "starter" : null },
      },
    };
  });
  return {
    ...program, elements, variables: ["x"],
    processes: [{
      definition: definitionRef("Called"), children: ["CS", "CW", "CE", "H"], variables: [], executable: true, declarations: [],
      priorities: { job: null, task: null }, listeners: [],
    }],
  };
};
const started = (x: boolean): Json => ({
  kind: "instance", definitionRef: "d1", instanceId: "I",
  stimulus: { kind: "start", commandId: "start", instanceId: "I", variables: [{ name: "x", value: bool(x) }] },
});

/** The open waits of the one instance, as element and activation, sorted. */
const waits = (result: Json): string[] => {
  const [state] = result.processStates as Json[];
  assert.ok(state !== undefined, JSON.stringify(result));
  return (state.openWaits as Json[]).map((wait) => `${String((wait.id as Json).elementId)}#${String((wait.id as Json).activation)}`).sort();
};
const refused = [{ commandId: "start", outcome: "unsupported", code: "call-start-conditional-writes" }];

test("under eachWrite a called root's non-interrupting Conditional start that fires at its first evaluation and whose filter an input passes is unsupported", () => {
  for (const trigger of [onX("x"), onX(null), onX(null, ["create"])]) {
    const result = populate([calling(trigger, eachWrite)], [started(true)]);
    assert.deepEqual(result.inputFailures, refused, JSON.stringify(trigger));
  }
});

test("a called root's Conditional start whose filter no input passes fires once at its first evaluation", () => {
  for (const trigger of [onX("other"), onX(null, ["update"])]) {
    const result = populate([calling(trigger, eachWrite)], [started(true)]);
    assert.deepEqual(waits(result), ["CW#1", "HS#1", "HU#1"], JSON.stringify(trigger));
  }
});

test("a called root's Conditional start false at its first evaluation fires nothing", () => {
  assert.deepEqual(waits(populate([calling(onX("x"), eachWrite)], [started(false)])), ["CW#1", "HS#1"]);
});

test("an interrupting called root Conditional start fires once and the called start Event never begins", () => {
  assert.deepEqual(waits(populate([calling(onX("x"), eachWrite, { interrupting: true })], [started(true)])), ["HU#1"]);
});

test("under edge a called root's Conditional start fires once whatever the inputs", () => {
  assert.deepEqual(waits(populate([calling(onX(null), edge)], [started(true)])), ["CW#1", "HS#1", "HU#1"]);
});

/** `calling`'s program with `inputs` under `installsActor`, its start `CS` naming `starter`, decoded past admission. */
function initiating(trigger: Json, inputs: Json[] = []): Program {
  const decoded = decodeProgram(calling(trigger, { ...eachWrite, initiator: "installsActor" }, { inputs, named: true }));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  return decoded.value;
}
function begin(program: Program): Outcome {
  const stimulus = stimulusFromJson({ commandId: "c", kind: "start", instanceId: "I", variables: [], issuer: { userId: "alice" } });
  assert.ok(stimulus.ok, stimulus.ok ? "" : stimulus.refusal);
  return step(program, null as State | null, stimulus.value[1]);
}

test("the called process's initiator is a start write the called root's Conditional start's filter can pass", () => {
  assert.deepEqual(begin(initiating(always("starter"))), { ok: false, failure: { tag: "unsupported", code: "call-start-conditional-writes" } });
  assert.equal(begin(initiating(always("other"))).ok, true);
});

test("an input of the initiator's name is read as its update, which an update filter passes", () => {
  const replacing = [mapping("starter", variable("x"), "callVariable")];
  assert.deepEqual(begin(initiating(always("starter", ["update"]), replacing)),
    { ok: false, failure: { tag: "unsupported", code: "call-start-conditional-writes" } });
  assert.equal(begin(initiating(always("other", ["update"]), replacing)).ok, true);
});
