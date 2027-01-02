/**
 * R-61: a called process's `camunda:initiator` under `Initiator.installsActor`. CIB sets it on the called instance's root
 * execution as it initializes, to the authenticated user of the command that begins the Call, `null` without one, and
 * only then the Call's input variables (`ExecutionEntity.java:400-406`, `PvmExecutionImpl.java:278-295`), so a copy of
 * that name replaces it. An effect result carries no user while CIB runs its continuation as one, so a Call it reaches
 * whose process names an initiator is `unsupported` (CIB-LIM-0187). Admission refuses the called form
 * (`start.initiator.called`), so the kernel is driven past it.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, step, stimulusFromJson, valuesOf, variablesOf } from "./lean-paired.ts";
import type { Outcome, Program, State } from "@bpmn-lean/kernel";

import {
  activity, append, base, callWork, definitionRef, flow, literalValue, mapping, replace, serviceWork, start, task, userWork,
  wired, withFlows, withOptions,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const str = (value: string): Json => ({ kind: "string", value });
const alice: Json = { userId: "alice" };

/** `CS`, the called process's none start, naming `starter` when `named`. */
function calledStart(named: boolean): Json {
  const element = start("CS");
  const body = element.start as Json;
  return { start: { ...body, payload: { ...(body.payload as Json), initiator: named ? "starter" : null } } };
}

/**
 * `S -> T -> E`, `T` calling `Called`, whose start `CS` leads to the User Task `CW`, so the called root stays; with
 * `effect`, the Service Task `ST` runs before `T`.
 */
function program(over: { inputs?: Json[]; named?: boolean; effect?: boolean; options?: Json } = {}): Program {
  const calling = task(activity("T", callWork({ inputs: over.inputs ?? [] })))(base());
  const shaped = withFlows(append(calling, calledStart(over.named ?? true), activity("CW", userWork(), { incoming: [], outgoing: [] })),
    flow("CS_out", "CS", "CW"));
  const routed = over.effect === true
    ? withFlows(append(shaped, activity("ST", serviceWork())), ...((shaped.flows as Json[]).filter((entry) => entry.id !== "f1")),
      flow("f0", "S", "ST"), flow("f1", "ST", "T"))
    : shaped;
  const result = decodeProgram(wired(withOptions({
    ...routed,
    processes: [{ definition: definitionRef("Called"), children: ["CS", "CW"], variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }],
  }, over.options ?? { initiator: "installsActor" })));
  assert.ok(result.ok, result.ok ? "" : result.refusal);
  return result.value;
}

function apply(target: Program, state: State | null, raw: Json): Outcome {
  const stimulus = stimulusFromJson({ commandId: "c", ...raw });
  assert.ok(stimulus.ok, stimulus.ok ? "" : stimulus.refusal);
  return step(target, state, stimulus.value[1]);
}

function committed(outcome: Outcome): State {
  assert.ok(outcome.ok, JSON.stringify(outcome));
  return outcome.value;
}

const startAs = (issuer: Json | null): Json => ({ kind: "start", instanceId: "I", variables: [], ...(issuer === null ? {} : { issuer }) });

/** The called root's variables. */
function calledRoot(state: State): unknown {
  const root = valuesOf(state.scopes).find((entry) => entry.calledInstance !== null);
  assert.ok(root !== undefined);
  return new Map(variablesOf(state.variables)).get(root.id);
}

test("a called root begins with its initiator bound to the user of the command that begins the Call", () => {
  assert.deepEqual(calledRoot(committed(apply(program(), null, startAs(alice)))), [["starter", { tag: "string", value: "alice" }]]);
});

test("a called root's initiator is null when the command that begins the Call has no user", () => {
  assert.deepEqual(calledRoot(committed(apply(program(), null, startAs(null)))), [["starter", { tag: "null" }]]);
});

test("a camunda:in copy of the initiator's name replaces it, as CIB sets the copies after the initiator", () => {
  const replacing = program({ inputs: [mapping("starter", literalValue(str("bob")))] });
  assert.deepEqual(calledRoot(committed(apply(replacing, null, startAs(alice)))), [["starter", { tag: "string", value: "bob" }]]);
});

test("a called process naming no initiator, or the refused option, installs none", () => {
  assert.deepEqual(calledRoot(committed(apply(program({ named: false }), null, startAs(alice)))), []);
  assert.deepEqual(calledRoot(committed(apply(program({ options: {} }), null, startAs(alice)))), []);
});

test("a Call an effect result reaches is unsupported when its process names an initiator, whose user the result does not carry", () => {
  const result: Json = { kind: "effectResult", occurrence: { processInstanceId: "I", elementId: "ST", activation: 1 }, outcome: { kind: "success", outputs: [] } };
  const named = program({ effect: true });
  assert.deepEqual(apply(named, committed(apply(named, null, startAs(alice))), result),
    { ok: false, failure: { tag: "unsupported", code: "call-initiator-after-effect" } });
  const unnamed = program({ effect: true, named: false });
  assert.deepEqual(calledRoot(committed(apply(unnamed, committed(apply(unnamed, null, startAs(alice))), result))), []);
});
