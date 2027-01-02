/**
 * CIB-LIM-0192: CIB sets a boundary's delivered variables on its host's execution (`EventHandlerImpl.java:56-58`), so a
 * name the host holds as a local is written there, where an interrupting host then drops it (Verify run 50290978472,
 * `trigger-values-host-local`); the kernel writes them outward from the boundary's scope occurrence, so a firing that
 * names a local of the host's own frame is `unsupported`, and admission refuses the mapped payload outputs it sees
 * (`boundary.payloadHostLocal`, admission-refusals-subscriptions.test.ts).
 *
 * `S -> T -> E`, `T` a User Task with the input-mapped local `loc` and the interrupting Message boundary `B` on `M` to `BE`.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { admit, decodeProgram, step, stimulusFromJson } from "./lean-paired.ts";
import type { Outcome, Program, State } from "@bpmn-lean/kernel";

import {
  activity, base, boundary, end, flow, mapping, message, model, start, text, userWork, variable, withOptions, wired,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const options = { deliveryVariables: "installs", undeclaredWrite: "atInstanceRoot" };

function admitted(): Program {
  const hit = boundary("B", message({ messageRef: "M", name: text("M") }), { outgoing: ["b1"] });
  const decoded = decodeProgram(wired(withOptions(model([
    start("S"), activity("T", userWork(), { inputs: [mapping("loc", variable("a"))], boundaries: [hit] }), end("E"), end("BE"),
  ], [flow("f1", "S", "T"), flow("f2", "T", "E"), flow("b1", "B", "BE")])(base()), options)));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  assert.equal(admit(decoded.value), null);
  return decoded.value;
}

function stepped(program: Program, state: State | null, raw: Json): Outcome {
  const input = stimulusFromJson({ commandId: "c", ...raw });
  assert.ok(input.ok, input.ok ? "" : input.refusal);
  return step(program, state, input.value[1]);
}

const deliver = (name: string): Json => ({
  kind: "deliver", occurrence: { processInstanceId: "I", elementId: "B", activation: 1 },
  trigger: { kind: "message", channel: { kind: "directMessage", messageId: "M" } },
  variables: [{ name, value: { kind: "integer", value: 9 } }],
});

test("a boundary firing whose delivered variable names its host's input-mapped local is unsupported; another name fires", () => {
  const program = admitted();
  const started = stepped(program, null, { kind: "start", instanceId: "I", variables: [{ name: "a", value: { kind: "integer", value: 1 } }] });
  assert.ok(started.ok, JSON.stringify(started));
  assert.deepEqual(stepped(program, started.value, deliver("loc")), { ok: false, failure: { tag: "unsupported", code: "boundary-payload-host-local" } });
  const fired = stepped(program, started.value, deliver("other"));
  assert.ok(fired.ok, JSON.stringify(fired));
});
