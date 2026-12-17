/**
 * How a process instance ends when its root scope ends abnormally under the standards reading (CIB-INT-0007): a Terminate
 * End at the process level and an interrupting Event Sub-Process there end it `terminated`, and one a handled Error began
 * ends it `failed` with that Error (BPMN 2.0.2 §13.5.4, §13.5.6, §13.2). CIB ends every one of them completed
 * (`SubProcessActivityBehavior.java:57-58`, `DefaultHistoryEventProducer.java:654-665`). Admission refuses the Event
 * Sub-Processes under the standards reading (`profile.interruptedScopeEnd.terminated`), so their programs are decoded
 * and stepped without it.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { Program, State } from "@bpmn-lean/kernel";

import { admit, decodeProgram, step, stimulusFromJson, valuesOf } from "./lean-paired.ts";
import {
  activity, append, base, end, errorTrigger, eventSubProcess, flow, gateway, message, replace, scope, serviceWork, start, terminateThrow,
  text, userWork, withFlows, withOptions, wired,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const standards = { abnormalScopeEnd: "withoutOutflow", interruptedScopeEnd: "terminated" };
const cib = { abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed" };
const instance = "I";

function decoded(json: Json, options: Json): Program {
  const program = decodeProgram(wired(withOptions(json, options)));
  assert.ok(program.ok, program.ok ? "" : program.refusal);
  return program.value;
}

function stimulus(raw: Json, index: number) {
  const input = stimulusFromJson({ commandId: `c${index}`, ...raw });
  assert.ok(input.ok, input.ok ? "" : input.refusal);
  return input.value[1];
}

/** The committed states of `inputs`, in order. */
function run(program: Program, ...inputs: Json[]): State[] {
  const states: State[] = [];
  for (const [index, raw] of inputs.entries()) {
    const outcome = step(program, states.at(-1) ?? null, stimulus(raw, index));
    assert.ok(outcome.ok, JSON.stringify(outcome));
    states.push(outcome.value);
  }
  return states;
}

const occurrence = (elementId: string) => ({ processInstanceId: instance, elementId, activation: 1 });
const begin: Json = { kind: "start", instanceId: instance, variables: [] };
const complete = (element: string): Json =>
  ({ kind: "command", occurrence: occurrence(element), action: { kind: "completeUserTask", values: [] } });
const fail = (element: string, code: string): Json =>
  ({ kind: "effectResult", occurrence: occurrence(element), outcome: { kind: "businessFailure", code, outputs: [] } });
const cancelMessage: Json =
  ({ kind: "deliver", trigger: { kind: "message", channel: { kind: "directMessage", messageId: "M" } }, occurrence: occurrence("HS") });

const terminating: Json = withFlows(
  append(replace(base(), "T", gateway("P", "parallel", { outgoing: ["p1", "p2"] })),
    activity("A", userWork()), activity("W", userWork()), end("X", terminateThrow)),
  flow("f1", "S", "P"), flow("p1", "P", "A"), flow("p2", "P", "W"), flow("a1", "A", "E"), flow("w1", "W", "X"));

/** The failing Service Task `T` at the process level beside the Event Sub-Process `H`: start `HS`, User Task `HU`, end `HE`. */
const handled = (trigger: Json, interrupting = true, handlerEnd = "none"): Json => withFlows(
  append(replace(base(), "T", activity("T", serviceWork())),
    scope("H", eventSubProcess(trigger, interrupting)), start("HS", trigger, [], "H"), activity("HU", userWork(), {}, "H"), end("HE", handlerEnd, "H")),
  flow("h1", "HS", "HU"), flow("h2", "HU", "HE"));
const boom = errorTrigger({ code: "BOOM" });
const cancelled = message({ messageRef: "M", name: text("cancelOrder") });

function ended(state: State, status: string): void {
  assert.equal(state.status, status);
  assert.equal(valuesOf(state.openItems).length, 0);
  assert.equal(valuesOf(state.occurrences).length, 0);
}

test("a Terminate End at the process level terminates the instance under the standards reading, and CIB completes it", () => {
  for (const [options, status] of [[standards, "terminated"], [cib, "completed"]] as const) {
    const program = decoded(terminating, options);
    assert.equal(admit(program), null);
    const last = run(program, begin, complete("W")).at(-1)!;
    ended(last, status);
    assert.equal(last.failure, null);
  }
});

test("an Error an interrupting Event Sub-Process of the process handled fails the instance once the handler completes", () => {
  const [, waiting, last] = run(decoded(handled(boom), standards), begin, fail("T", "BOOM"), complete("HU"));
  assert.equal(waiting!.status, "running");
  assert.equal(waiting!.failure, null);
  assert.equal(waiting!.handledError?.code, "BOOM");
  ended(last!, "failed");
  assert.equal(last!.failure?.code, "BOOM");
  assert.equal(last!.failure?.occurrence.element, "T");
  assert.deepEqual(last!.failure, waiting!.handledError);
});

test("a handler that ends on its own Terminate End still fails the instance with the Error it handled", () => {
  const last = run(decoded(handled(boom, true, terminateThrow), standards), begin, fail("T", "BOOM"), complete("HU")).at(-1)!;
  ended(last, "failed");
  assert.equal(last.failure?.code, "BOOM");
});

test("an interrupting Message start at the process level terminates the instance once the handler completes", () => {
  const [, waiting, last] = run(decoded(handled(cancelled), standards), begin, cancelMessage, complete("HU"));
  assert.equal(waiting!.handledError, null);
  ended(last!, "terminated");
  assert.equal(last!.failure, null);
});

test("CIB completes the instance after either interrupting handler, and keeps no handled Error", () => {
  for (const [trigger, interruption] of [[boom, fail("T", "BOOM")], [cancelled, cancelMessage]] as const) {
    const [, waiting, last] = run(decoded(handled(trigger), cib), begin, interruption, complete("HU"));
    assert.equal(waiting!.handledError, null);
    ended(last!, "completed");
    assert.equal(last!.failure, null);
  }
});

test("a non-interrupting handler at the process level leaves the instance to complete", () => {
  const program = decoded(handled(cancelled, false), standards);
  const last = run(program, begin, cancelMessage, complete("HU"),
    { kind: "effectResult", occurrence: occurrence("T"), outcome: { kind: "success", outputs: [] } }).at(-1)!;
  ended(last, "completed");
});
