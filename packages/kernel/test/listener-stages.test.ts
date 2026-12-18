/**
 * The end stage of an execution listener (listener design, commit 4): a completion whose element declares end listeners
 * asks its host for each in turn (`HostRequest.listener`) after it disarms and selects and before it resolves its
 * outputs, so the outputs read what a listener wrote, as CIB runs end listeners before the output mappings. Admission
 * refuses every listener until listener admission opens, so every step here runs ungated; the expectations are the
 * contract's, not CIB answers.
 *
 * `Start -> T -> N -> End`, `T` and `N` User Tasks under the JUEL evaluator and CIB's output context; `N`'s input reads
 * what `T`'s completion left at the root.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, hostViewJson, step, stimulusFromJson } from "./lean-paired.ts";
import type { Program, State } from "@bpmn-lean/kernel";

import { activity, append, base, flow, mapping, task, userWork, variable, wired, withFlows, withOptions } from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const cibOptions = {
  evaluator: "juel", undeclaredWrite: "atInstanceRoot", outputContext: "activityScope", submission: "installsVariables", structuredParameters: "built",
};
const integer = (value: number): Json => ({ kind: "integer", value });
const kernelInt = (value: number): Json => ({ tag: "int", value });
const wireBinding = (name: string, value: Json): Json => ({ name, value });
const handler = (event: string, text = "${audit}"): Json =>
  ({ event, implementation: { handler: { payload: { family: "delegateExpression", text, delegateRoot: "audit", fields: [] } } } });

/** `T` carries `listeners` and `env`; `N` copies the root's `y` into its own `seen`. */
function program(listeners: Json[], env: Json = {}, options: Json = {}): Program {
  const json = task(activity("T", userWork(), { listeners, ...env }))(base());
  const extended = withFlows(append({ ...json, flows: (json.flows as Json[]).filter((item) => item.id !== "f2") },
    activity("N", userWork(), { inputs: [mapping("seen", variable("y"))] })), flow("f2", "T", "N"), flow("f3", "N", "E"));
  const decoded = decodeProgram(wired(withOptions(extended, { ...cibOptions, ...options })));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  return decoded.value;
}

const stimulus = (raw: Json) => {
  const decoded = stimulusFromJson(raw);
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  return decoded.value[1];
};

function started(keyed: Program): State {
  const outcome = step(keyed, null, stimulus({ commandId: "c", kind: "start", instanceId: "I", variables: [wireBinding("a", integer(1))] }));
  assert.ok(outcome.ok, JSON.stringify(outcome));
  return outcome.value;
}

/** The command completing `T`, with `answers` when given. */
const completeT = (answers: Json[] | null = null) => stimulus({
  commandId: "d", kind: "command", occurrence: { processInstanceId: "I", elementId: "T", activation: 1 },
  action: { kind: "completeUserTask", values: [] }, ...(answers === null ? {} : { answers }),
});

/** The key of `T`'s committed first occurrence's end listener at `position` in instance `I`. */
const endKey = (position: number): string => `on1:I1:Tc1;0;e${position};`;
const answerAt = (position: number, reply: Json): Json =>
  ({ kind: "listener", request: { key: endKey(position), holder: "T", event: "end", position, bindings: [] }, answer: reply });

type OpenView = { openWaits: { userTask: { inputs: unknown } }[] };
const openOf = (keyed: Program, state: State): OpenView["openWaits"] => (hostViewJson(keyed, state) as OpenView).openWaits;

test("an end listener without an answer ends the completion in its request, keyed by the occurrence, event and position", () => {
  const keyed = program([handler("end")]);
  assert.deepEqual(step(keyed, started(keyed), completeT()), { ok: false, failure: { tag: "request", request: {
    tag: "listener", payload: { key: endKey(0), holder: "T", event: "end", position: 0, bindings: [["a", kernelInt(1)]] },
  } } });
});

test("a start listener is not run at a completion, and a completion without end listeners asks nothing", () => {
  const keyed = program([handler("start")], { outputs: [mapping("y", variable("a"))] });
  const outcome = step(keyed, started(keyed), completeT());
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.deepEqual(openOf(keyed, outcome.value).map((wait) => wait.userTask.inputs), [[{ name: "seen", value: integer(1) }]]);
});

test("an end listener's writes land before the outputs resolve, so an output reads them", () => {
  const keyed = program([handler("end")], { outputs: [mapping("y", variable("x"))] });
  const outcome = step(keyed, started(keyed), completeT([answerAt(0, { kind: "ran", writes: [wireBinding("x", integer(5))] })]));
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.deepEqual(openOf(keyed, outcome.value).map((wait) => wait.userTask.inputs), [[{ name: "seen", value: integer(5) }]]);
});

test("listeners run in declaration order, each asked once the one before it was answered", () => {
  const keyed = program([handler("end"), handler("end", "${other}")]);
  const outcome = step(keyed, started(keyed), completeT([answerAt(0, { kind: "ran", writes: [wireBinding("x", integer(5))] })]));
  assert.deepEqual(outcome, { ok: false, failure: { tag: "request", request: {
    tag: "listener", payload: { key: endKey(1), holder: "T", event: "end", position: 1, bindings: [["a", kernelInt(1)], ["x", kernelInt(5)]] },
  } } });
});

test("a raised BPMN error ends the completion: the second listener is not asked and the uncaught error fails the instance", () => {
  const keyed = program([handler("end"), handler("end", "${other}")]);
  const outcome = step(keyed, started(keyed), completeT([answerAt(0, { kind: "raised", code: "E1", message: "m", writes: [] })]));
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.deepEqual(openOf(keyed, outcome.value), []);
});

test("a thrown answer rolls the completion back as listener-thrown", () => {
  const keyed = program([handler("end")]);
  assert.deepEqual(step(keyed, started(keyed), completeT([answerAt(0, { kind: "thrown", message: "boom" })])),
    { ok: false, failure: { tag: "rolledBack", code: "listener-thrown" } });
});

test("an unsupported answer ends the input unsupported with the answer's code", () => {
  const keyed = program([handler("end")]);
  assert.deepEqual(step(keyed, started(keyed), completeT([answerAt(0, { kind: "unsupported", code: "listener-host-object" })])),
    { ok: false, failure: { tag: "unsupported", code: "listener-host-object" } });
});

test("a run that needs more answers than Bounds.listenerAnswers ends unsupported as listener-answer-bound", () => {
  const bounds = {
    containerLevels: 4, containerMembers: 32, valueNodes: 256, canonicalBytes: 16384, textBytes: 1024, instanceIdentityBytes: 1024,
    scriptAnswers: 64, listenerAnswers: 1, closureSteps: 100000, closureWork: 10000000,
  };
  const keyed = program([handler("end"), handler("end", "${other}")], {}, { bounds });
  assert.deepEqual(step(keyed, started(keyed), completeT([answerAt(0, { kind: "ran", writes: [] })])),
    { ok: false, failure: { tag: "unsupported", code: "listener-answer-bound" } });
});
