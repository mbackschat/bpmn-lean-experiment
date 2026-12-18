/**
 * The start and end stages of an execution listener (listener design, commit 4): a completion whose element declares end
 * listeners asks its host for each in turn (`HostRequest.listener`) after it disarms and selects and before it resolves
 * its outputs, so the outputs read what a listener wrote, as CIB runs end listeners before the output mappings; a begin
 * asks for its start listeners once what it opens stands and before its first Conditional evaluation, which reads their
 * writes. Admission refuses every listener until listener admission opens, so every step here runs ungated; the
 * expectations are the contract's, not CIB answers.
 *
 * `Start -> T -> N -> End`, `T` and `N` User Tasks under the JUEL evaluator and CIB's output context; `N`'s input reads
 * what `T`'s completion left at the root.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, hostViewJson, step, stimulusFromJson } from "./lean-paired.ts";
import type { Program, State } from "@bpmn-lean/kernel";

import {
  activity, append, base, boundary, end, endAfter, errorTrigger, eventSubProcess, flow, juel, mapping, replace, scope, start, task, userWork,
  variable, wired, withEventSubProcessStart, withFlows, withOptions,
} from "./admission-refusal-support.ts";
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

function started(keyed: Program, answers: Json[] | null = null): State {
  const outcome = step(keyed, null, startWith(answers));
  assert.ok(outcome.ok, JSON.stringify(outcome));
  return outcome.value;
}

/** The command starting `I` with `a = 1`, with `answers` when given. */
const startWith = (answers: Json[] | null = null) => stimulus({
  commandId: "c", kind: "start", instanceId: "I", variables: [wireBinding("a", integer(1))], ...(answers === null ? {} : { answers }),
});

/** The command completing `T`, with `answers` when given. */
const completeT = (answers: Json[] | null = null) => stimulus({
  commandId: "d", kind: "command", occurrence: { processInstanceId: "I", elementId: "T", activation: 1 },
  action: { kind: "completeUserTask", values: [] }, ...(answers === null ? {} : { answers }),
});

/** The key of `T`'s committed first occurrence's end listener at `position` in instance `I`. */
const endKey = (position: number): string => `on1:I1:Tc1;0;e${position};`;
const answerAt = (position: number, reply: Json): Json =>
  ({ kind: "listener", request: { key: endKey(position), holder: "T", event: "end", position, bindings: [] }, answer: reply });

/** The key of the start listener at `position` of `T`'s first occurrence, begun in instance `I`'s start. */
const startKey = (position: number): string => `on1:I1:TfI1;t0;1;0;s${position};`;
const startAnswer = (position: number, reply: Json): Json =>
  ({ kind: "listener", request: { key: startKey(position), holder: "T", event: "start", position, bindings: [] }, answer: reply });
const hitCondition: Json = { condition: { payload: { condition: juel({ identifier: { name: "hit" } }), variableName: null, variableEvents: [] } } };
const ranHit: Json = { kind: "ran", writes: [wireBinding("hit", { kind: "boolean", value: true })] };

/** `T` with a start listener and the interrupting Conditional boundary `Hit` (`${hit}`), whose route ends at `HE`. */
function guarded(): Program {
  const hit = boundary("Hit", hitCondition, { outgoing: ["b1"] });
  const json = withFlows(append(replace(base(), "T", activity("T", userWork(), { listeners: [handler("start")], boundaries: [hit] })),
    end("HE")), flow("b1", "Hit", "HE"));
  const decoded = decodeProgram(wired(withOptions(json, cibOptions)));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  return decoded.value;
}

/** `T` with a start listener, beside the root's interrupting Conditional Event Sub-Process `ESP` (`${hit}`). */
function besideSubProcess(): Program {
  const json = withEventSubProcessStart(append(task(activity("T", userWork(), { listeners: [handler("start")] }))(base()),
    scope("ESP", eventSubProcess(hitCondition, true))), "ESP");
  const decoded = decodeProgram(wired(withOptions(json, cibOptions)));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  return decoded.value;
}

/**
 * Whether the run journalled `T`'s User Task as opened: an interruption removes the task either way, so only the journal
 * tells a suppressed behaviour from one that ran and was cancelled.
 */
const taskOpened = (state: State): boolean => (state as unknown as { journal: { opened?: { kind: { tag: string } }[] }[] }).journal
  .some((entry) => (entry.opened ?? []).some((opened) => opened.kind.tag === "userTask"));

/**
 * The Sub-Process `T` (`TS -> end`) with a start listener, its own interrupting Error Event Sub-Process `X` catching
 * `C`, and `boundaries`, under CIB's reading of an interrupted scope's end.
 */
function ownHandler(boundaries: Json[] = []): Program {
  const json = withEventSubProcessStart(endAfter(append(task(scope("T", "embedded", {}, { listeners: [handler("start")], boundaries }))(base()),
    start("TS", null, [], "T"), scope("X", eventSubProcess(errorTrigger({ code: "C" }), true), {}, {}, "T")), "TS"), "X");
  const decoded = decodeProgram(wired(withOptions(json,
    { ...cibOptions, abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed" })));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  return decoded.value;
}
const raising = (code: string): Json => ({ kind: "raised", code, message: "m", writes: [] });
/** Whether the run journalled an occurrence of `element` as started. */
const began = (state: State, element: string): boolean =>
  (state as unknown as { journal: { started?: { occurrence: { element: string } }[] }[] }).journal
    .some((entry) => (entry.started ?? []).some((started) => started.occurrence.element === element));

type OpenView = { openWaits: { userTask: { inputs: unknown } }[] };
const openOf = (keyed: Program, state: State): OpenView["openWaits"] => (hostViewJson(keyed, state) as OpenView).openWaits;

test("an end listener without an answer ends the completion in its request, keyed by the occurrence, event and position", () => {
  const keyed = program([handler("end")]);
  assert.deepEqual(step(keyed, started(keyed), completeT()), { ok: false, failure: { tag: "request", request: {
    tag: "listener", payload: { key: endKey(0), holder: "T", event: "end", position: 0, bindings: [["a", kernelInt(1)]] },
  } } });
});

test("a start listener runs at the begin alone, and a completion without end listeners asks nothing", () => {
  const keyed = program([handler("start")], { outputs: [mapping("y", variable("a"))] });
  const outcome = step(keyed, started(keyed, [startAnswer(0, { kind: "ran", writes: [] })]), completeT());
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

test("a start listener without an answer ends the begin in its request, with the inputs the entry evaluated in sight", () => {
  const keyed = program([handler("start")]);
  assert.deepEqual(step(keyed, null, startWith()), { ok: false, failure: { tag: "request", request: {
    tag: "listener", payload: { key: startKey(0), holder: "T", event: "start", position: 0, bindings: [["a", kernelInt(1)]] },
  } } });
});

test("a start listener's writes land before the behaviour, and the behaviour runs once it is answered", () => {
  const keyed = program([handler("start")], { outputs: [mapping("y", variable("x"))] });
  const begun = started(keyed, [startAnswer(0, { kind: "ran", writes: [wireBinding("x", integer(5))] })]);
  assert.equal(openOf(keyed, begun).length, 1);
  const outcome = step(keyed, begun, completeT());
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.deepEqual(openOf(keyed, outcome.value).map((wait) => wait.userTask.inputs), [[{ name: "seen", value: integer(5) }]]);
});

test("a start listener's raise ends the begin before the behaviour: no task opens and the uncaught error fails the instance", () => {
  const keyed = program([handler("start"), handler("start", "${other}")]);
  const begun = started(keyed, [startAnswer(0, { kind: "raised", code: "E1", message: "m", writes: [] })]);
  assert.deepEqual([openOf(keyed, begun), taskOpened(begun)], [[], false]);
});

test("a start listener's write that fires the begun task's own interrupting Conditional boundary suppresses its behaviour", () => {
  const keyed = guarded();
  const hit = started(keyed, [startAnswer(0, ranHit)]);
  assert.deepEqual([openOf(keyed, hit), taskOpened(hit)], [[], false]);
  assert.equal(taskOpened(started(keyed, [startAnswer(0, { kind: "ran", writes: [] })])), true);
});

test("a start listener's write offered to an item open beside the begin fires it, and its interruption suppresses the behaviour", () => {
  const keyed = besideSubProcess();
  const hit = started(keyed, [startAnswer(0, ranHit)]);
  assert.deepEqual([openOf(keyed, hit), taskOpened(hit)], [[], false]);
  assert.equal(taskOpened(started(keyed, [startAnswer(0, { kind: "ran", writes: [] })])), true);
});

test("a Sub-Process's start listener raise is searched from its own scope: its own Error Event Sub-Process catches it", () => {
  const keyed = ownHandler();
  const caught = started(keyed, [startAnswer(0, raising("C"))]);
  assert.deepEqual([caught.status, began(caught, "XS"), began(caught, "TS")], ["completed", true, false]);
  assert.equal(started(keyed, [startAnswer(0, raising("D"))]).status, "failed");
});

test("at a Sub-Process's own level its Error Event Sub-Process precedes its Error boundary", () => {
  const keyed = ownHandler([boundary("B", errorTrigger({ code: "C" }), { outgoing: ["b1"] })]);
  const caught = started(keyed, [startAnswer(0, raising("C"))]);
  assert.deepEqual([began(caught, "XS"), began(caught, "B")], [true, false]);
});
