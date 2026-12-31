/**
 * Host-evaluated script values inside a transition (SCRIPT-SEMANTICS-SPEC "Host-evaluated values inside a transition"):
 * a micro-step that reaches a script whose answer the input does not carry ends the input in a request, and an input
 * that carries the answer evaluates through it. Admission refuses every script site (`mapping.parameter.script`), so
 * every step here runs ungated; the expectations are the contract's, not CIB answers.
 *
 * `Start -> T -> End`, `T` a User Task whose input or output parameter is a `camunda:script`, under the JUEL evaluator
 * and CIB's output context.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, evaluate, hostViewJson, runStimuli, step, stimulusFromJson } from "./lean-paired.ts";
import type { Program, State } from "@bpmn-lean/kernel";

import { activity, append, base, conditionOn, flow, literalValue, mapping, structuredMapping, task, userWork, wired, withFlows, withOptions } from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const cibOptions = {
  evaluator: "juel", undeclaredWrite: "atInstanceRoot", outputContext: "activityScope", submission: "installsVariables", structuredParameters: "built",
};
const source = "a + b";
const script = (text = source): Json => ({ script: { payload: { format: "javascript", source: text, resource: null } } });
const integer = (value: number): Json => ({ kind: "integer", value });
const wireBinding = (name: string, value: Json): Json => ({ name, value });
/** A listener's `set` operation in its wire form. */
const setOp = (name: string, value: Json): Json => ({ kind: "set", name, value });
const startVariables = [wireBinding("a", integer(1)), wireBinding("b", integer(2))];

function program(env: Json, options: Json = {}, next = false): Program {
  let json = task(activity("T", userWork(), env))(base());
  // `T -> N -> E` keeps the instance open after `T` completes, so the root's variables stay observable.
  if (next) json = withFlows(append({ ...json, flows: (json.flows as Json[]).filter((item) => item.id !== "f2") }, activity("N", userWork())),
    flow("f2", "T", "N"), flow("f3", "N", "E"));
  const decoded = decodeProgram(wired(withOptions(json, { ...cibOptions, ...options })));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  return decoded.value;
}

const startJson = (answers: Json[] | null = null): Json =>
  ({ commandId: "c", kind: "start", instanceId: "I", variables: startVariables, ...(answers === null ? {} : { answers }) });

const stimulus = (raw: Json) => {
  const decoded = stimulusFromJson(raw);
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  return decoded.value[1];
};

/** An answer to the script `text` over `bindings`, in its wire form: the request as reported, with the reply beside it. */
const answer = (bindings: Json[], reply: Json, text = source): Json =>
  ({ kind: "script", request: { format: "javascript", source: text, bindings }, answer: reply });
/** An answer to the listener request whose opaque key is `key`, in its wire form. */
const listenerAnswer = (key: string, reply: Json, event = "end"): Json =>
  ({ kind: "listener", request: { key, holder: "T", event, position: 0, bindings: [] }, answer: reply });
/** The bindings the input parameter's script sees: the start variables in name order. */
const seen = [wireBinding("a", integer(1)), wireBinding("b", integer(2))];

type OpenView = { openWaits: { userTask: { inputs: unknown } }[] };
const inputsOf = (keyed: Program, state: State): unknown => (hostViewJson(keyed, state) as OpenView).openWaits[0]!.userTask.inputs;

const kernelInt = (value: number): Json => ({ tag: "int", value });

test("a script parameter without an answer ends the input in its request: its format, source and bindings", () => {
  const keyed = program({ inputs: [structuredMapping("x", [script()])] });
  assert.deepEqual(step(keyed, null, stimulus(startJson())), { ok: false, failure: { tag: "request", request: {
    tag: "script", payload: { format: "javascript", source, bindings: [["a", kernelInt(1)], ["b", kernelInt(2)]] },
  } } });
});

test("an output parameter's script sees each name once, the activity's own binding over the root's, in name order", () => {
  const keyed = program({
    inputs: [mapping("z", literalValue(integer(0))), mapping("a", literalValue(integer(5)))], outputs: [structuredMapping("y", [script()])],
  }, {}, true);
  const started = step(keyed, null, stimulus(startJson()));
  assert.ok(started.ok, JSON.stringify(started));
  const completed = step(keyed, started.value, stimulus({
    commandId: "d", kind: "command", occurrence: { processInstanceId: "I", elementId: "T", activation: 1 },
    action: { kind: "completeUserTask", values: [] },
  }));
  assert.deepEqual(completed, { ok: false, failure: { tag: "request", request: {
    tag: "script", payload: { format: "javascript", source, bindings: [["a", kernelInt(5)], ["b", kernelInt(2)], ["z", kernelInt(0)]] },
  } } });
});

test("an answered script parameter takes the answer's value", () => {
  const keyed = program({ inputs: [structuredMapping("x", [script()])] });
  const outcome = step(keyed, null, stimulus(startJson([answer(seen, { kind: "value", value: integer(3) })])));
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.deepEqual(inputsOf(keyed, outcome.value), [{ name: "x", value: integer(3) }]);
});

test("a null answer writes a null variable", () => {
  const keyed = program({ inputs: [structuredMapping("x", [script()])] });
  const outcome = step(keyed, null, stimulus(startJson([answer(seen, { kind: "value", value: { kind: "null" } })])));
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.deepEqual(inputsOf(keyed, outcome.value), [{ name: "x", value: { kind: "null" } }]);
});

test("a thrown answer rolls the input back as script-thrown", () => {
  const keyed = program({ inputs: [structuredMapping("x", [script()])] });
  assert.deepEqual(step(keyed, null, stimulus(startJson([answer(seen, { kind: "thrown", message: "boom" })]))),
    { ok: false, failure: { tag: "rolledBack", code: "script-thrown" } });
});

test("an unsupported answer ends the input unsupported with the answer's code", () => {
  const keyed = program({ inputs: [structuredMapping("x", [script()])] });
  assert.deepEqual(step(keyed, null, stimulus(startJson([answer(seen, { kind: "unsupported", code: "script-deadline" })]))),
    { ok: false, failure: { tag: "unsupported", code: "script-deadline" } });
});

test("an answer to other bindings or another source answers nothing, so the script is requested", () => {
  const keyed = program({ inputs: [structuredMapping("x", [script()])] });
  const other = [answer([wireBinding("a", integer(1)), wireBinding("b", integer(3))], { kind: "value", value: integer(4) }),
    answer(seen, { kind: "value", value: integer(4) }, "a - b")];
  const outcome = step(keyed, null, stimulus(startJson(other)));
  assert.equal(outcome.ok ? null : outcome.failure.tag, "request");
});

test("a run that needs more answers than Bounds.scriptAnswers ends unsupported as script-answer-bound", () => {
  const bounds = {
    containerLevels: 4, containerMembers: 32, valueNodes: 256, canonicalBytes: 16384, textBytes: 1024, keyBytes: 1024, instanceIdentityBytes: 1024,
    scriptAnswers: 1, listenerAnswers: 1, scriptOperations: 64, closureSteps: 100000, closureWork: 10000000,
  };
  const keyed = program({ inputs: [structuredMapping("x", [script()]), structuredMapping("y", [script("a * b")])] }, { bounds });
  assert.deepEqual(step(keyed, null, stimulus(startJson([answer(seen, { kind: "value", value: integer(3) })]))),
    { ok: false, failure: { tag: "unsupported", code: "script-answer-bound" } });
  const first = step(keyed, null, stimulus(startJson()));
  assert.equal(first.ok ? null : first.failure.tag, "request");
});

test("an answered text over the program's text bytes ends the run unsupported, and one of exactly as many is taken", () => {
  const keyed = program({ inputs: [structuredMapping("x", [script()])] });
  const answered = (value: Json) => step(keyed, null, stimulus(startJson([answer(seen, { kind: "value", value })])));
  assert.equal(answered({ kind: "string", value: "é".repeat(4096) }).ok, true);
  // Every quotation mark takes two bytes of the canonical JSON, which `canonicalBytes` bounds.
  for (const text of [`${"é".repeat(4096)}x`, '"'.repeat(8192)]) {
    assert.deepEqual(answered({ kind: "string", value: text }), { ok: false, failure: { tag: "unsupported", code: "script-result-unrepresentable" } });
  }
});

test("a request that reaches the runner's recorder is a harness failure, never a recorded outcome", () => {
  const keyed = program({ inputs: [structuredMapping("x", [script()])] });
  assert.throws(() => runStimuli(keyed, [startJson()]), { message: "host-request-unanswered" });
});

test("the stimulus codec refuses two answers to one request, whatever their replies", () => {
  const twice = stimulusFromJson(startJson([answer(seen, { kind: "value", value: integer(3) }), answer(seen, { kind: "thrown", message: "x" })]));
  assert.deepEqual(twice, { ok: false, refusal: "codec.malformed: two answers to one script request" });
});

test("the stimulus codec refuses an answered value outside the Script value domain", () => {
  for (const value of [integer(-1), integer(-2147483648), integer(2147483647), { kind: "double", bits: "4609434218613702656" }]) {
    assert.equal(stimulusFromJson(startJson([answer(seen, { kind: "value", value })])).ok, true, JSON.stringify(value));
  }
  for (const value of [integer(-2147483649), integer(2147483648), { kind: "double", bits: "9218868437227405312" }, { kind: "list", value: [] }]) {
    assert.deepEqual(stimulusFromJson(startJson([answer(seen, { kind: "value", value })])),
      { ok: false, refusal: "codec.malformed: script answer outside the Script value domain" }, JSON.stringify(value));
  }
  assert.deepEqual(stimulusFromJson(startJson([answer(seen, { kind: "returned", value: integer(1) })])),
    { ok: false, refusal: "codec.malformed: unknown script answer kind returned" });
});

// `Expression.script`: a Sequence Flow condition whose own element names a language. `T -> E`'s flow `f2` carries it.

const inlineCondition = (text = "a < b"): Json => ({ script: { format: "javascript", source: { inline: { text } } } });
const conditioned = (condition: Json): Program => {
  const decoded = decodeProgram(wired(withOptions(conditionOn(base(), "f2", condition), cibOptions)));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  return decoded.value;
};
const conditionAnswer = (reply: Json): Json => answer(seen, reply, "a < b");

test("a script condition without an answer ends the input in its request over the leaving execution's variables", () => {
  assert.deepEqual(step(conditioned(inlineCondition()), null, stimulus(startJson())), { ok: false, failure: { tag: "request", request: {
    tag: "script", payload: { format: "javascript", source: "a < b", bindings: [["a", kernelInt(1)], ["b", kernelInt(2)]] },
  } } });
});

test("a script condition's boolean answer is the flow's verdict", () => {
  const outcome = step(conditioned(inlineCondition()), null, stimulus(startJson([conditionAnswer({ kind: "value", value: { kind: "boolean", value: true } })])));
  assert.ok(outcome.ok, JSON.stringify(outcome));
});

test("a script condition's non-boolean answer, null included, rolls the input back as condition-not-boolean", () => {
  for (const value of [{ kind: "null" }, integer(1), { kind: "string", value: "true" }]) {
    assert.deepEqual(step(conditioned(inlineCondition()), null, stimulus(startJson([conditionAnswer({ kind: "value", value })]))),
      { ok: false, failure: { tag: "rolledBack", code: "condition-not-boolean" } }, JSON.stringify(value));
  }
});

test("a script condition's thrown answer rolls the input back as script-thrown", () => {
  assert.deepEqual(step(conditioned(inlineCondition()), null, stimulus(startJson([conditionAnswer({ kind: "thrown", message: "boom" })]))),
    { ok: false, failure: { tag: "rolledBack", code: "script-thrown" } });
});

test("a resource script is never requested: it ends unsupported as expression.resource", () => {
  const resource = { script: { format: "javascript", source: { resource: { name: "c.js" } } } };
  assert.deepEqual(step(conditioned(resource), null, stimulus(startJson())), { ok: false, failure: { tag: "unsupported", code: "expression.resource" } });
});

test("the evaluate entry asks for, takes and refuses a script expression's answer", () => {
  const variables = [wireBinding("a", integer(1))];
  const request = { format: "javascript", source: "a", bindings: [wireBinding("a", integer(1))] };
  assert.deepEqual(evaluate(inlineCondition("a"), variables), { request: { kind: "script", request } });
  assert.deepEqual(evaluate(inlineCondition("a"), variables, 0, [{ kind: "script", request, answer: { kind: "value", value: integer(7) } }]), { value: integer(7) });
  assert.deepEqual(evaluate(inlineCondition("a"), variables, 0, [{ kind: "script", request, answer: { kind: "thrown", message: "x" } }]), { failure: "script-thrown" });
});

test("listener answers neither answer a script nor count against Bounds.scriptAnswers", () => {
  const bounds = {
    containerLevels: 4, containerMembers: 32, valueNodes: 256, canonicalBytes: 16384, textBytes: 1024, keyBytes: 1024, instanceIdentityBytes: 1024,
    scriptAnswers: 1, listenerAnswers: 1, scriptOperations: 64, closureSteps: 100000, closureWork: 10000000,
  };
  const keyed = program({ inputs: [structuredMapping("x", [script()])] }, { bounds });
  const outcome = step(keyed, null, stimulus(startJson([listenerAnswer("k", { kind: "ran", operations: [] })])));
  assert.equal(outcome.ok ? null : outcome.failure.tag, "request");
});

test("the stimulus codec reads every listener answer form beside a script answer", () => {
  const replies = [
    { kind: "ran", operations: [setOp("w", integer(1))] },
    { kind: "raised", code: "E", message: "m", operations: [] },
    { kind: "raised", code: "E", operations: [] },
    { kind: "thrown", message: "boom" },
    { kind: "unsupported", code: "listener-host-object" },
  ];
  const entries = replies.map((reply, index) => listenerAnswer(`k${index}`, reply, ["start", "end", "cancelledEnd", "take", "end"][index]));
  const decoded = stimulusFromJson(startJson([answer(seen, { kind: "value", value: integer(3) }), ...entries]));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
});

test("the stimulus codec refuses two answers to one listener key, whatever their replies", () => {
  const twice = stimulusFromJson(startJson([listenerAnswer("k", { kind: "ran", operations: [] }), listenerAnswer("k", { kind: "thrown", message: "x" }, "start")]));
  assert.deepEqual(twice, { ok: false, refusal: "codec.malformed: two answers to one listener request" });
});

test("the stimulus codec refuses an answer entry without its request's kind", () => {
  const bare = stimulusFromJson(startJson([{ request: { format: "javascript", source, bindings: seen }, answer: { kind: "value", value: integer(3) } }]));
  assert.equal(bare.ok, false);
});

test("the stimulus codec refuses an unknown listener event", () => {
  assert.equal(stimulusFromJson(startJson([listenerAnswer("k", { kind: "ran", operations: [] }, "leave")])).ok, false);
});
