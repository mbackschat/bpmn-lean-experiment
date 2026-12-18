/**
 * R1: what a root start's trigger carries lands at the root before the start Event begins (`step.ts#openRootStart`), as
 * CIB sets a starting instance's variables before it runs the process start (`PvmExecutionImpl.java:285`, `:294`), so the
 * start Event's own start listener sees them. The oracle is the variables the listener's request carries (`bindings`);
 * each run goes through lean-paired.ts, so the Lean kernel answers it too.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, step, stimulusFromJson } from "./lean-paired.ts";
import type { Program } from "@bpmn-lean/kernel";

import {
  activity, append, base, eventSubProcess, mapping, message, replace, scope, signal, start, text, userWork, variable,
  withEventEnvelope, withEventSubProcessStart, withOptions, wired,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const options = { deliveryVariables: "installs", undeclaredWrite: "atInstanceRoot", signalPayload: "variables" };
const listener: Json = {
  event: "start", implementation: { handler: { payload: { family: "delegateExpression", text: "${runs}", delegateRoot: "runs", fields: [] } } },
};

/** `S -> T -> E`, `S` fired by `trigger` and heard by one start listener, `T` a User Task, beside `handlers`. */
function started(trigger: Json, outputs: Json[] = [], handlers: (json: Json) => Json = (json) => json): Program {
  const heard = withEventEnvelope(start("S", trigger, outputs), { listeners: [listener] });
  const json = handlers(replace(replace(base(), "S", heard), "T", activity("T", userWork())));
  const decoded = decodeProgram(wired({ ...withOptions(json, options), variables: ["received", "hit"] }));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  return decoded.value;
}

/** What the start listener of `S` sees: the bindings of the request its first run asks. */
function seen(program: Program, trigger: Json): Json {
  const input = stimulusFromJson({ commandId: "c", kind: "start", instanceId: "I", variables: [], trigger });
  assert.ok(input.ok, input.ok ? "" : input.refusal);
  const outcome = step(program, null, input.value[1]);
  assert.ok(!outcome.ok && outcome.failure.tag === "request", JSON.stringify(outcome));
  const request = (outcome.failure as unknown as { request: { payload: { holder: string; bindings: Json } } }).request.payload;
  assert.equal(request.holder, "S");
  return request.bindings;
}

const str = (value: string): Json => ({ kind: "string", value });

test("a Signal start's variables are set before its start Event's start listener runs", () => {
  const bindings = seen(started(signal()), { kind: "signal", signalRef: { id: "Sig" }, variables: [{ name: "hit", value: str("yes") }] });
  assert.deepEqual(bindings, [["hit", { tag: "string", value: "yes" }]]);
});

test("a Message start's payload is written before its start Event's start listener runs", () => {
  const order = message({ messageRef: "M", name: text("M") });
  const program = started(order, [mapping("received", variable("Out"), "dataAssociation")]);
  const bindings = seen(program, { kind: "message", channel: { kind: "directMessage", messageId: "M" }, payload: str("p") });
  assert.deepEqual(bindings, [["received", { tag: "string", value: "p" }]]);
});

/** A Condition true once `hit` is `yes`. */
const hit: Json = {
  condition: { payload: { condition: { simpleBoolean: { body: { stringEquals: { name: "hit", value: "yes" } } } }, variableName: null, variableEvents: [] } },
};

test("an interrupting root Conditional start a Signal start's variables satisfy fires before the start Event begins", () => {
  const program = started(signal(), [], (json) => withEventSubProcessStart(append(json, scope("H", eventSubProcess(hit, true))), "H"));
  const input = stimulusFromJson({ commandId: "c", kind: "start", instanceId: "I", variables: [],
    trigger: { kind: "signal", signalRef: { id: "Sig" }, variables: [{ name: "hit", value: str("yes") }] } });
  assert.ok(input.ok, input.ok ? "" : input.refusal);
  const outcome = step(program, null, input.value[1]);
  assert.ok(outcome.ok, JSON.stringify(outcome));
  const begun = outcome.value.journal.flatMap((transition) => transition.started.map((fact) => fact.occurrence.element));
  assert.deepEqual([begun.includes("H"), begun.includes("S")], [true, false]);
});
