/**
 * A Call's `camunda:in businessKey` under `CalledBusinessKey.evaluated`: evaluated in the Call's own context after its
 * inputs, a String is the called instance's business key, `null` gives it none, and another type rolls the reaching
 * input back (`CallableElementActivityBehavior.java:115-129`, `CallableElement.java:52-63`). The expectations are the
 * answers of CIB single-scenario probes of `scenarios/open-rows/call-business-key` (2026-12-07): a delivery whose
 * business-key criterion names another key is rejected and one naming the evaluated key fires; with a `null` key every
 * key criterion is rejected; an Integer key rolls the start back.
 *
 * `Start -> T -> End`, `T` a Call of the process `Called`, whose `CS -> CT -> CE` waits in the Receive Task `CT` on `M`.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { admit, decodeProgram, step, stimulusFromJson } from "./lean-paired.ts";
import type { Program, State } from "@bpmn-lean/kernel";

import {
  activity, append, base, callWork, definitionRef, end, flow, receiveWork, start, task, text, variable, wired, withFlows,
  withOptions,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const selected = { messageCorrelation: "apiCriteria", calledBusinessKey: "evaluated" };
const calledInstance = "call:1:I:1:T:1";

function program(businessKeys: Json[]): Program {
  const called = withFlows(
    append(task(activity("T", callWork({ businessKeys })))(base()),
      start("CS"), activity("CT", receiveWork({ messageRef: "M", name: text("M") }), { incoming: [], outgoing: [] }), end("CE")),
    flow("CS_out", "CS", "CT"), flow("CE_in", "CT", "CE"));
  const json = withOptions({
    ...called,
    processes: [{ definition: definitionRef("Called"), children: ["CS", "CT", "CE"], variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }],
  }, selected);
  const decoded = decodeProgram(wired(json));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  assert.equal(admit(decoded.value), null);
  return decoded.value;
}

const stimulus = (raw: Json) => {
  const decoded = stimulusFromJson({ commandId: "c", ...raw });
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  return decoded.value[1];
};

const begin = (keyed: Program, orderId: Json) =>
  step(keyed, null, stimulus({ kind: "start", instanceId: "I", variables: [{ name: "orderId", value: orderId }] }));

const deliver = (keyed: Program, state: State, key: string) =>
  step(keyed, state, stimulus({
    kind: "deliver", occurrence: { processInstanceId: calledInstance, elementId: "CT", activation: 1 },
    trigger: { kind: "message", channel: { kind: "directMessage", messageId: "M" } },
    correlation: [{ target: { kind: "businessKey" }, expected: { kind: "string", value: key } }], variables: [],
  }));

const mismatch = { ok: false, failure: { tag: "rejected", code: "message-correlation-mismatch" } };

test("a Call's String business key keys its called instance, so only a delivery naming that key fires", () => {
  const keyed = program([variable("orderId")]);
  const started = begin(keyed, { kind: "string", value: "ORD-7" });
  assert.ok(started.ok, JSON.stringify(started));
  assert.deepEqual(JSON.parse(JSON.stringify(deliver(keyed, started.value, "ORD-9"))), mismatch);
  assert.ok(deliver(keyed, started.value, "ORD-7").ok);
});

test("a Call's null business key gives its called instance none, so every key criterion is rejected", () => {
  const keyed = program([variable("orderId")]);
  const started = begin(keyed, { kind: "null" });
  assert.ok(started.ok, JSON.stringify(started));
  assert.deepEqual(JSON.parse(JSON.stringify(deliver(keyed, started.value, "ORD-7"))), mismatch);
});

test("a Call's business key of another type rolls back the input that reaches the Call", () => {
  const keyed = program([variable("orderId")]);
  assert.deepEqual(JSON.parse(JSON.stringify(begin(keyed, { kind: "integer", value: 7 }))),
    { ok: false, failure: { tag: "rolledBack", code: "call-business-key-type" } });
});
