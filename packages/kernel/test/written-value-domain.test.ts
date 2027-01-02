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
  activity, append, base, boundary, callWork, definitionRef, end, errorTrigger, flow, loop, mapping, literalValue, serviceWork, start,
  signalThrow, structuredMapping, task, throwing, userWork, withFlows, withOptions, wired,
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
  assert.deepEqual(rootValue(driveFrom(program, [], failure("m".repeat(8192))), "reason"), { tag: "string", value: "m".repeat(8192) });
  assert.deepEqual(refusal(driveFrom(program, [], failure("m".repeat(8193)))),
    { tag: "unsupported", code: "write.valueOutsideDomain" });
});

/** `S -> T -> E` under JUEL with CIB's loop options, `T` the Activity `work` with `env`. */
const underJuel = (work: Json, env: Json = {}): Json => wired(withOptions(task(activity("T", work, env))(base()), {
  evaluator: "juel", multiInstanceBinding: "loopReferences", localValues: "activityLocals", multiInstanceCounters: "cibLocals",
  branchSchedule: "declarationDepthFirst", multiInstanceInputFailure: "rollback", multiInstanceCount: "javaInt",
  structuredParameters: "built", undeclaredWrite: "atInstanceRoot",
}));
/** `T` a Service Task whose loop has `over`, each instance's item in its element variable `item`. */
const looping = (over: Json): Json => underJuel(serviceWork(), {
  multiInstance: loop({ inputDataItem: null, outputDataItem: null, elementVariable: "item", ...over }),
});
/** `T` an intermediate throw of the Signal `Sig` under `businessKey`. */
const signalling = (businessKey: Json): Json => {
  const thrown = signalThrow as { signal: { payload: Json } };
  return wired(withOptions(task(throwing("T", { signal: { payload: { ...thrown.signal.payload, businessKey } } }))(base()),
    { evaluator: "juel", signalPayload: "variables" }));
};
/** `T` a Call of the process `Called`, `CS -> CE`. */
const calling = (businessKey: Json): Json => wired(withOptions({
  ...withFlows(append(task(activity("T", callWork({ businessKeys: [businessKey] })))(base()), start("CS"), end("CE")), flow("called", "CS", "CE")),
  processes: [{ definition: definitionRef("Called"), children: ["CS", "CE"], variables: [], executable: true, declarations: [],
    priorities: { job: null, task: null }, listeners: [] }],
}, { evaluator: "juel", calledBusinessKey: "evaluated" }));

/** Every admission site that reads a literal value (`Admission.Data.literal`), as a program carrying `value` there. */
const literalSites: ReadonlyArray<readonly [string, (value: Json) => Json]> = [
  ["a mapping", (value) => wired(task(activity("T", userWork(), { inputs: [mapping("x", value)] }))(base()))],
  ["a structured parameter's leaf", (value) => underJuel(userWork(), { inputs: [structuredMapping("x", [{ value: { body: value } }, { list: { items: [0] } }])] })],
  ["a loop's collection", (value) => looping({ count: { collection: { items: value } } })],
  ["a loop's cardinality", (value) => looping({ count: { cardinality: { count: value } }, elementVariable: null })],
  ["a loop's completion condition", (value) => looping({ completionCondition: value })],
  ["a User Task field", (value) => underJuel(userWork({ assignee: { expression: { body: value } } }))],
  ["a Signal throw's business key", signalling],
  ["a Call's business key", calling],
];
const list = (...items: Json[]): Json => ({ kind: "list", value: items });
const decimal = (coefficient: string, scale: number): Json => ({ kind: "decimal", coefficient, scale });
/** A text one byte over `bytes`, beside the longest within it. */
const textBytes = (bytes: number): readonly [string, Json, Json] =>
  ["text bytes", { kind: "string", value: "t".repeat(bytes + 1) }, { kind: "string", value: "t".repeat(bytes) }];
/** The other bounds a literal can pass, each beside the nearest value within it. */
const literals: ReadonlyArray<readonly [string, Json, Json]> = [
  ["a Decimal's canonical form", list(decimal("10", 1)), list(decimal("1", 0))],
  ["a List's members", list(...Array.from({ length: 33 }, () => decimal("1", 0))), list(...Array.from({ length: 32 }, () => decimal("1", 0)))],
];

test("a literal outside the value domain is refused at admission wherever a model states one", () => {
  const admission = (program: Json): string | null => {
    const read = decodeProgram(program);
    assert.ok(read.ok, read.ok ? "" : read.refusal);
    return admit(read.value);
  };
  const cases = literalSites.flatMap(([site, at]) => [textBytes(site.endsWith("business key") ? 1024 : 8192), ...literals].map((literal) => [site, at, literal] as const));
  assert.deepEqual(
    cases.map(([site, at, [bound, outside, inside]]) => [site, bound, admission(at(literalValue(inside))), admission(at(literalValue(outside)))]),
    cases.map(([site, , [bound]]) => [site, bound, null, "value.outsideDomain"]),
  );
});
