/**
 * Every variable value lies in the value domain under the program's bounds (DATA-SEMANTICS-SPEC "Values"): an input's
 * values are checked at ingress, and a value the kernel builds or takes from a host's text is checked where it is
 * written (`Feature.Data.write`), so none reaches the state outside it. Each run goes through lean-paired.ts, so the
 * Lean kernel answers it too.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { admit, decodeProgram, rootScope, variablesOf } from "./lean-paired.ts";
import type { Outcome, Program } from "@bpmn-lean/kernel";

import {
  activity, base, boundary, end, errorTrigger, flow, loop, mapping, literalValue, serviceWork, task, userWork, withFlows, withOptions, wired,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";
import { committedState, driveFrom, instance } from "./compensation-support.ts";

function admitted(json: Json): Json {
  const decoded = decodeProgram(json);
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  assert.equal(admit(decoded.value as Program), null);
  return json;
}

const refusal = (outcome: Outcome): unknown => outcome.ok ? "committed" : outcome.failure;
const rootValue = (outcome: Outcome, name: string): unknown =>
  new Map(new Map(variablesOf(committedState(outcome).variables)).get(rootScope) ?? []).get(name);

/** A List nested `depth` containers deep, the innermost holding one String, in its wire form. */
const nested = (depth: number): Json =>
  depth === 0 ? { kind: "string", value: "x" } : { kind: "list", value: [nested(depth - 1)] };
/** `nested(depth)` as the kernel holds it. */
const held = (depth: number): Json => depth === 0 ? { tag: "string", value: "x" } : { tag: "list", items: [held(depth - 1)] };

/** `S -> T -> E`, `T` a User Task looping in parallel over the List `items`, aggregating each `result` into `results`. */
const aggregating = (): Json => admitted(withOptions(wired(task(activity("T", userWork(), {
  multiInstance: loop({ outputCollection: "results" }),
}))(base())), { undeclaredWrite: "atInstanceRoot" }));

const items: Json[] = [{ name: "items", value: { kind: "list", value: [{ kind: "string", value: "a" }] } }];
const complete = (result: Json): Json => ({
  kind: "command", occurrence: { processInstanceId: instance, elementId: "T", activation: 1 },
  action: { kind: "completeUserTask", values: [{ name: "result", value: result }] },
});

test("a Multi-Instance output collection that would nest past the bounds' container levels is unsupported, not written", () => {
  // Each instance's output lies in the domain; the List gathering them adds one container level.
  const program = aggregating();
  assert.deepEqual(rootValue(driveFrom(program, items, complete(nested(3))), "results"), held(4));
  assert.deepEqual(refusal(driveFrom(program, items, complete(nested(4)))),
    { tag: "unsupported", code: "write.valueOutsideDomain" });
});

/** `S -> W -> E`, `W` a Service Task whose Error boundary `B` keeps a caught Error's message in `reason` (CIB-EXT-0028). */
const caught = (): Json => admitted(withOptions(wired(withFlows({
  ...base(),
  elements: [...(base().elements as Json[]).filter((element) => !("activity" in element)),
    activity("T", serviceWork(), { boundaries: [boundary("B", errorTrigger({ messageVariable: "reason" }), { outgoing: ["b1"] })] }),
    end("EB")],
}, flow("b1", "B", "EB"))), { errorCatchVariables: "eventScope", undeclaredWrite: "atInstanceRoot" }));

const failure = (message: string): Json => ({
  kind: "effectResult", occurrence: { processInstanceId: instance, elementId: "T", activation: 1 },
  outcome: { kind: "businessFailure", code: "E", message, outputs: [] },
});

test("a caught Error's message past the bounds' text bytes is unsupported, not written to its message variable", () => {
  const program = caught();
  assert.deepEqual(rootValue(driveFrom(program, [], failure("m".repeat(1024))), "reason"), { tag: "string", value: "m".repeat(1024) });
  assert.deepEqual(refusal(driveFrom(program, [], failure("m".repeat(1025)))),
    { tag: "unsupported", code: "write.valueOutsideDomain" });
});

test("a literal input parameter past the bounds' text bytes is refused at admission", () => {
  const program = (text: string): Json => wired(task(activity("T", userWork(), { inputs: [mapping("x", literalValue({ kind: "string", value: text }))] }))(base()));
  const decoded = (text: string): Program => {
    const read = decodeProgram(program(text));
    assert.ok(read.ok, read.ok ? "" : read.refusal);
    return read.value;
  };
  assert.equal(admit(decoded("t".repeat(1024))), null);
  assert.equal(admit(decoded("t".repeat(1025))), "mapping.literalOutsideDomain");
});
