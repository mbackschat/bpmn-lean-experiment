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

import { decodeProgram, entriesOf, hostViewJson, rootScope, step, stimulusFromJson, variablesOf } from "./lean-paired.ts";
import type { Program, State } from "@bpmn-lean/kernel";

import {
  activity, append, base, boundary, callWork, definitionRef, end, endAfter, errorTrigger, eventSubProcess, flow, gateway, juel, literalValue, loop, mapping, message, model,
  replace, scope, start, task, terminateThrow, text, userWork, variable, wired, withEventEnvelope, withEventSubProcessStart, withFlows, withOptions,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";
import { chain, compensateAll, complete, driveFrom, parts, throwing, userTask } from "./compensation-support.ts";

const cibOptions = {
  evaluator: "juel", undeclaredWrite: "atInstanceRoot", outputContext: "activityScope", submission: "installsVariables", structuredParameters: "built",
};
const integer = (value: number): Json => ({ kind: "integer", value });
const kernelInt = (value: number): Json => ({ tag: "int", value });
const wireBinding = (name: string, value: Json): Json => ({ name, value });
/** A listener's `set` operation in its wire form. */
const setOp = (name: string, value: Json): Json => ({ kind: "set", name, value });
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
/** The key of `T`'s committed first occurrence's end listener at `position`, run at its cancellation. */
const cancelKey = (position: number): string => `on1:I1:Tc1;0;c${position};`;
const cancelAnswer = (position: number, reply: Json): Json =>
  ({ kind: "listener", request: { key: cancelKey(position), holder: "T", event: "cancelledEnd", position, bindings: [] }, answer: reply });

/** The key of the start listener at `position` of `T`'s first occurrence, begun in instance `I`'s start. */
const startKey = (position: number): string => `on1:I1:TfI1;t0;1;0;s${position};`;
const startAnswer = (position: number, reply: Json): Json =>
  ({ kind: "listener", request: { key: startKey(position), holder: "T", event: "start", position, bindings: [] }, answer: reply });
const hitCondition: Json = { condition: { payload: { condition: juel({ identifier: { name: "hit" } }), variableName: null, variableEvents: [] } } };
const ranHit: Json = { kind: "ran", operations: [setOp("hit", { kind: "boolean", value: true })] };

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
const raising = (code: string): Json => ({ kind: "raised", code, message: "m", operations: [] });
/** Whether the run journalled an occurrence of `element` as started. */
const began = (state: State, element: string): boolean =>
  (state as unknown as { journal: { started?: { occurrence: { element: string } }[] }[] }).journal
    .some((entry) => (entry.started ?? []).some((started) => started.occurrence.element === element));

/** `program` decoded under the CIB options and CIB's reading of an interrupted scope's end. */
function decodedCib(json: Json): Program {
  const decoded = decodeProgram(wired(withOptions(json,
    { ...cibOptions, abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed" })));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  return decoded.value;
}

/**
 * The Sub-Process `T` (`TS -> end`) with an end listener, its own interrupting Conditional Event Sub-Process `X` and the
 * root's non-interrupting one `R`, both on `${hit}`: `T` completes at the start.
 */
function ownAndOuterConditional(): Program {
  const conditional = (id: string, interrupting: boolean, parent: string | null) =>
    scope(id, eventSubProcess(hitCondition, interrupting), {}, {}, parent);
  return decodedCib(withEventSubProcessStart(endAfter(append(task(scope("T", "embedded", {}, { listeners: [handler("end")] }))(base()),
    start("TS", null, [], "T"), conditional("X", true, "T"), conditional("R", false, null)), "TS"), "X", "R"));
}

/** The Sub-Process `P` (`PS -> T -> PE`) with the interrupting Conditional boundary `Hit` (`${hit}`) to `HE`; `T` a User Task with an end listener and the output `y = a`. */
function enclosedTask(): Program {
  const hit = boundary("Hit", hitCondition, { outgoing: ["b1"] });
  return decodedCib(model([
    start("S"), scope("P", "embedded", {}, { boundaries: [hit] }), end("E"), end("HE"), start("PS", null, [], "P"),
    activity("T", userWork(), { listeners: [handler("end")], outputs: [mapping("y", variable("a"))] }, "P"), end("PE", "none", "P"),
  ], [flow("f1", "S", "P"), flow("f2", "P", "E"), flow("b1", "Hit", "HE"), flow("p1", "PS", "T"), flow("p2", "T", "PE")])(base()));
}

/** `enclosedTask` with `T` given the local `loc` (`= a`) by an input mapping, so its removal takes `T`'s own frame. */
function enclosedLocal(): Program {
  const hit = boundary("Hit", hitCondition, { outgoing: ["b1"] });
  return decodedCib(model([
    start("S"), scope("P", "embedded", {}, { boundaries: [hit] }), end("E"), end("HE"), start("PS", null, [], "P"),
    activity("T", userWork(), { listeners: [handler("end")], inputs: [mapping("loc", variable("a"))] }, "P"), end("PE", "none", "P"),
  ], [flow("f1", "S", "P"), flow("f2", "P", "E"), flow("b1", "Hit", "HE"), flow("p1", "PS", "T"), flow("p2", "T", "PE")])(base()));
}

/** Whether the run journalled a write of `name`. */
const wrote = (state: State, name: string): boolean =>
  (state as unknown as { journal: { writes?: { name: string }[] }[] }).journal
    .some((entry) => (entry.writes ?? []).some((write) => write.name === name));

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
  const outcome = step(keyed, started(keyed, [startAnswer(0, { kind: "ran", operations: [] })]), completeT());
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.deepEqual(openOf(keyed, outcome.value).map((wait) => wait.userTask.inputs), [[{ name: "seen", value: integer(1) }]]);
});

test("an end listener's writes land before the outputs resolve, so an output reads them", () => {
  const keyed = program([handler("end")], { outputs: [mapping("y", variable("x"))] });
  const outcome = step(keyed, started(keyed), completeT([answerAt(0, { kind: "ran", operations: [setOp("x", integer(5))] })]));
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.deepEqual(openOf(keyed, outcome.value).map((wait) => wait.userTask.inputs), [[{ name: "seen", value: integer(5) }]]);
});

/** Running `T`'s asynchronous continuation's job, its anchor's first activation on its job counter. */
const runTJob = () => stimulus({
  commandId: "j", kind: "timerFire", logicalTimeMs: 0, occurrence: { processInstanceId: "I", elementId: "T", activation: 1, role: "job" },
});

test("an asyncAfter task's end listener runs once, at its completion, and its job's run asks for none", () => {
  // CIB runs it before the job (`PvmAtomicOperationTransitionNotifyListenerEnd`, then the non-async
  // `TRANSITION_DESTROY_SCOPE`); the job's anchor is no activity instance of T's.
  const keyed = program([handler("end")], { asyncAfter: true, outputs: [mapping("y", variable("a"))] });
  const completed = step(keyed, started(keyed), completeT([answerAt(0, { kind: "ran", operations: [] })]));
  assert.ok(completed.ok, JSON.stringify(completed));
  const ran = step(keyed, completed.value, runTJob());
  assert.ok(ran.ok, JSON.stringify(ran));
  assert.equal(openOf(keyed, ran.value).length, 1);
});

test("an asyncBefore task's job runs none of its end listeners before the task begins", () => {
  const keyed = program([handler("end")], { asyncBefore: true });
  const ran = step(keyed, started(keyed), runTJob());
  assert.ok(ran.ok, JSON.stringify(ran));
  assert.equal(openOf(keyed, ran.value).length, 1);
});

test("listeners run in declaration order, each asked once the one before it was answered", () => {
  const keyed = program([handler("end"), handler("end", "${other}")]);
  const outcome = step(keyed, started(keyed), completeT([answerAt(0, { kind: "ran", operations: [setOp("x", integer(5))] })]));
  assert.deepEqual(outcome, { ok: false, failure: { tag: "request", request: {
    tag: "listener", payload: { key: endKey(1), holder: "T", event: "end", position: 1, bindings: [["a", kernelInt(1)], ["x", kernelInt(5)]] },
  } } });
});

test("a raised BPMN error ends the completion: the second listener is not asked and the uncaught error fails the instance", () => {
  const keyed = program([handler("end"), handler("end", "${other}")]);
  const outcome = step(keyed, started(keyed), completeT([answerAt(0, { kind: "raised", code: "E1", message: "m", operations: [] })]));
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.deepEqual(openOf(keyed, outcome.value), []);
});

test("the instance failure that removes an end listener's raiser drops its failed-end mark (State.endRaised)", () => {
  const keyed = program([handler("end")]);
  const outcome = step(keyed, started(keyed), completeT([answerAt(0, raising("E1"))]));
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.deepEqual(entriesOf(outcome.value.endRaised), []);
});

test("a cancelled task's end listener reads its removed frame; a write that frame holds is dropped with it, any other lands outward", () => {
  const keyed = enclosedLocal();
  const asked = step(keyed, started(keyed), completeT([answerAt(0, ranHit)]));
  assert.ok(!asked.ok && asked.failure.tag === "request", JSON.stringify(asked));
  const bindings = (asked.failure as unknown as { request: { payload: { event: string; bindings: [string, unknown][] } } }).request.payload;
  assert.equal(bindings.event, "cancelledEnd");
  assert.deepEqual(bindings.bindings.map(([name]) => name), ["a", "hit", "loc"]);
  const fired = step(keyed, started(keyed), completeT([answerAt(0, ranHit),
    cancelAnswer(0, { kind: "ran", operations: [setOp("loc", integer(9)), setOp("z", integer(7))] })]));
  assert.ok(fired.ok, JSON.stringify(fired));
  const names = variablesOf(fired.value.variables).flatMap(([, entries]) => entries.map(([name, value]) => [name, value] as const));
  assert.deepEqual(names.filter(([name]) => name === "loc" || name === "z"), [["z", kernelInt(7)]]);
});

test("an end listener whose raise an enclosing Sub-Process's Error boundary catches is not asked again as that removal cancels its task", () => {
  // CIB runs only built-in listeners on an execution whose end listener failed (`PvmExecutionImpl.java:362-368`), which
  // `State.endRaised` carries to the removal of the Sub-Process that takes the raising task.
  const keyed = decodedCib(model([
    start("S"), scope("P", "embedded", {}, { boundaries: [boundary("B", errorTrigger({ code: "E1" }), { outgoing: ["b1"] })] }), end("E"), end("BE"),
    start("PS", null, [], "P"), activity("T", userWork(), { listeners: [handler("end")] }, "P"), end("PE", "none", "P"),
  ], [flow("f1", "S", "P"), flow("f2", "P", "E"), flow("b1", "B", "BE"), flow("p1", "PS", "T"), flow("p2", "T", "PE")])(base()));
  const outcome = step(keyed, started(keyed), completeT([answerAt(0, raising("E1"))]));
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.deepEqual([began(outcome.value, "BE"), began(outcome.value, "PE")], [true, false]);
  assert.deepEqual(entriesOf(outcome.value.endRaised), []);
});

/**
 * `ownHandler` whose Error Event Sub-Process `X` has a start listener, beside the root's non-interrupting Conditional
 * Event Sub-Process `R` (`${hit}`): `T`'s raising start listener writes `hit` and `X` carries that write to its begin.
 * `boundaries` hang on `T`.
 */
function caughtBesideOuter(boundaries: Json[] = []): Program {
  const json = withEventSubProcessStart(endAfter(append(task(scope("T", "embedded", {}, { listeners: [handler("start")], boundaries }))(base()),
    start("TS", null, [], "T"), scope("X", eventSubProcess(errorTrigger({ code: "C" }), true), {}, { listeners: [handler("start")] }, "T"),
    scope("R", eventSubProcess(hitCondition, false))), "TS"), "X", "R");
  return decodedCib(boundaries.length === 0 ? json : withFlows(append(json, end("BE")), flow("b1", "B", "BE")));
}
/** `T`'s start listener's answer: it writes `hit = true` and raises `C`, which `X` catches. */
const raiseHitC: Json = { kind: "raised", code: "C", message: "m", operations: [setOp("hit", { kind: "boolean", value: true })] };
/** The answer `reply` to `X`'s start listener, begun from `T`'s raise in the start of `I`. */
const xStartAnswer = (reply: Json): Json =>
  ({ kind: "listener", answer: reply, request: { key: "on1:I1:XfI3;s0;s0;t0;1;0;s0;", holder: "X", event: "start", position: 0, bindings: [] } });

test("a begin offers a caught raise's carried write outward only after its start listeners, which see it superseded", () => {
  // CIB keeps the variable events delayed across the error's catch and dispatches them at the catcher's activity start,
  // after its start listeners (`PvmAtomicOperationActivityStart.java:30-34`, `PvmExecutionImpl.java:2124-2145`), so `R`
  // reads `hit` as `X`'s start listener left it.
  const keyed = caughtBesideOuter();
  const unset = xStartAnswer({ kind: "ran", operations: [setOp("hit", { kind: "boolean", value: false })] });
  const outcome = step(keyed, null, startWith([startAnswer(0, raiseHitC), unset]));
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.deepEqual([began(outcome.value, "XS"), began(outcome.value, "RS"), rootVariables(outcome.value).get("hit")],
    [true, false, { tag: "bool", value: false }]);
});

test("a begin's start listener that raises carries the write its begin was carrying on to the next catch", () => {
  // CIB dispatches no delayed event where a start listener fails (`AbstractEventAtomicOperation.java:58-64`), so the
  // write `T`'s raise left stays delayed through `X`'s raise to `T`'s Error boundary `B` (to `BE`), whose start offers it to `R`.
  const keyed = caughtBesideOuter([boundary("B", errorTrigger({ code: "D" }), { outgoing: ["b1"] })]);
  const outcome = step(keyed, null, startWith([startAnswer(0, raiseHitC), xStartAnswer(raising("D"))]));
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.deepEqual([began(outcome.value, "B"), began(outcome.value, "RS")], [true, true]);
});

/**
 * `T` in the Sub-Process `P` (`PS -> T -> PE`), `T` with an end listener, `P` with the interrupting Conditional boundary
 * `Hit` (`${hit}`) to `HE`, and the Error boundary `B` on `E1` to `BE`: on `T` (`inner`, witness 6's shape, `BE` in `P`)
 * or on `P` beside `Hit`.
 */
function writesThenRaises(inner: boolean): Program {
  const caught = boundary("B", errorTrigger({ code: "E1" }), { outgoing: ["c1"] });
  const hit = boundary("Hit", hitCondition, { outgoing: ["b1"] });
  return decodedCib(model([
    start("S"), scope("P", "embedded", {}, { boundaries: inner ? [hit] : [hit, caught] }), end("E"), end("HE"),
    inner ? end("BE", "none", "P") : end("BE"), start("PS", null, [], "P"),
    activity("T", userWork(), { listeners: [handler("end")], boundaries: inner ? [caught] : [] }, "P"), end("PE", "none", "P"),
  ], [flow("f1", "S", "P"), flow("f2", "P", "E"), flow("b1", "Hit", "HE"), flow("c1", "B", "BE"), flow("p1", "PS", "T"),
    flow("p2", "T", "PE")])(base()));
}
const writeAndRaise: Json = { kind: "raised", code: "E1", message: "m", operations: [setOp("hit", { kind: "boolean", value: true })] };

test("a raising end listener's write is offered once its catch on the Sub-Process removed the Conditional beside it", () => {
  // CIB offers the write at the catcher's begin, after the catch deleted the Sub-Process with its subscriptions
  // (`BpmnExceptionHandler.java:154`, `PvmAtomicOperationCancelActivity.java:60`, `PvmAtomicOperationActivityStart.java:33`).
  const keyed = writesThenRaises(false);
  const outcome = step(keyed, started(keyed), completeT([answerAt(0, writeAndRaise)]));
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.deepEqual([began(outcome.value, "BE"), began(outcome.value, "HE"), rootVariables(outcome.value).get("hit")],
    [true, false, { tag: "bool", value: true }]);
});

test("a raising end listener's write fires the Conditional around its catch, which removes what the catch began", () => {
  // Witness 6 (`end-listener-writes-then-raises`): CIB keeps the write and opens `Handler_Ready` alone.
  const keyed = writesThenRaises(true);
  const outcome = step(keyed, started(keyed), completeT([answerAt(0, writeAndRaise)]));
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.deepEqual([began(outcome.value, "BE"), began(outcome.value, "HE")], [false, true]);
});

test("a raising start listener's write is offered once its task's Error boundary caught, so its own Conditional does not fire", () => {
  const caught = boundary("B", errorTrigger({ code: "E1" }), { outgoing: ["c1"] });
  const hit = boundary("Hit", hitCondition, { outgoing: ["b1"] });
  const keyed = decodedCib(withFlows(append(replace(base(), "T", activity("T", userWork(), { listeners: [handler("start")], boundaries: [hit, caught] })),
    end("HE"), end("BE")), flow("b1", "Hit", "HE"), flow("c1", "B", "BE")));
  const outcome = step(keyed, null, startWith([startAnswer(0, writeAndRaise)]));
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.deepEqual([began(outcome.value, "BE"), began(outcome.value, "HE")], [true, false]);
});

test("a cancellation's end listener that raises rolls the input back as listener-cancel-raised", () => {
  const keyed = enclosedTask();
  assert.deepEqual(step(keyed, started(keyed), completeT([answerAt(0, ranHit), cancelAnswer(0, raising("E1"))])),
    { ok: false, failure: { tag: "rolledBack", code: "listener-cancel-raised" } });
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
    containerLevels: 4, containerMembers: 32, valueNodes: 256, canonicalBytes: 16384, textBytes: 1024, keyBytes: 1024, instanceIdentityBytes: 1024,
    scriptAnswers: 64, listenerAnswers: 1, scriptOperations: 64, closureSteps: 100000, closureWork: 10000000,
  };
  const keyed = program([handler("end"), handler("end", "${other}")], {}, { bounds });
  assert.deepEqual(step(keyed, started(keyed), completeT([answerAt(0, { kind: "ran", operations: [] })])),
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
  const begun = started(keyed, [startAnswer(0, { kind: "ran", operations: [setOp("x", integer(5))] })]);
  assert.equal(openOf(keyed, begun).length, 1);
  const outcome = step(keyed, begun, completeT());
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.deepEqual(openOf(keyed, outcome.value).map((wait) => wait.userTask.inputs), [[{ name: "seen", value: integer(5) }]]);
});

test("a start listener's raise ends the begin before the behaviour: no task opens and the uncaught error fails the instance", () => {
  const keyed = program([handler("start"), handler("start", "${other}")]);
  const begun = started(keyed, [startAnswer(0, { kind: "raised", code: "E1", message: "m", operations: [] })]);
  assert.deepEqual([openOf(keyed, begun), taskOpened(begun)], [[], false]);
});

test("a start listener's write that fires the begun task's own interrupting Conditional boundary suppresses its behaviour", () => {
  const keyed = guarded();
  const hit = started(keyed, [startAnswer(0, ranHit)]);
  assert.deepEqual([openOf(keyed, hit), taskOpened(hit)], [[], false]);
  assert.equal(taskOpened(started(keyed, [startAnswer(0, { kind: "ran", operations: [] })])), true);
});

test("a start listener's write offered to an item open beside the begin fires it, and its interruption suppresses the behaviour", () => {
  const keyed = besideSubProcess();
  const hit = started(keyed, [startAnswer(0, ranHit)]);
  assert.deepEqual([openOf(keyed, hit), taskOpened(hit)], [[], false]);
  assert.equal(taskOpened(started(keyed, [startAnswer(0, { kind: "ran", operations: [] })])), true);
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

test("a completing Sub-Process's own Conditional start does not see its end listener's write, the enclosing scope's does", () => {
  // CIB sets the completing scope ENDING and offers a variable event only to executions in the default state
  // (`PvmAtomicOperationActivityLeave.java:42`, `ExecutionEntity.java:1741-1756`); the completion closes the Sub-Process's
  // own items first, its starts among them, so the own start cannot join the outer one in `conditions-simultaneous`.
  const keyed = ownAndOuterConditional();
  const answer = { kind: "listener", answer: ranHit,
    request: { key: "on1:I1:TfI1;t0;1;0;e0;", holder: "T", event: "end", position: 0, bindings: [] } };
  const outcome = step(keyed, null, startWith([answer]));
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.deepEqual([began(outcome.value, "RS"), began(outcome.value, "XS"), began(outcome.value, "E")], [true, false, true]);
});

test("an end listener's write that fires an interrupting Conditional around the completing task ends the completion before its outputs", () => {
  // `end-listener-true-outputs`: the normal outputs do not run and the task takes no outgoing flow, and the boundary's
  // cancellation of the task runs its end listener again, flagged cancelled, as CIB's retained `runs = "xx"` shows.
  const keyed = enclosedTask();
  const asked = step(keyed, started(keyed), completeT([answerAt(0, ranHit)]));
  assert.deepEqual(asked, { ok: false, failure: { tag: "request", request: { tag: "listener", payload: {
    key: cancelKey(0), holder: "T", event: "cancelledEnd", position: 0, bindings: [["a", kernelInt(1)], ["hit", { tag: "bool", value: true }]],
  } } } });
  const fired = step(keyed, started(keyed), completeT([answerAt(0, ranHit), cancelAnswer(0, { kind: "ran", operations: [] })]));
  assert.ok(fired.ok, JSON.stringify(fired));
  assert.deepEqual([began(fired.value, "HE"), began(fired.value, "PE"), wrote(fired.value, "y")], [true, false, false]);
  const quiet = step(keyed, started(keyed), completeT([answerAt(0, { kind: "ran", operations: [] })]));
  assert.ok(quiet.ok, JSON.stringify(quiet));
  assert.deepEqual([began(quiet.value, "HE"), began(quiet.value, "PE"), wrote(quiet.value, "y")], [false, true, true]);
});

test("a compensation handler's end listener that raises rolls the input back as listener-compensation-raised", () => {
  // CIB ends a handler its compensation throw ran by `endCompensation` (`BpmnActivityBehavior.java:120-122`), whose
  // `FIRE_ACTIVITY_END` handles no listener failure as a BPMN error (`AbstractPvmEventAtomicOperation.java:43,62`).
  const H = activity("H", userWork(), { incoming: [], outgoing: [], forCompensation: true, listeners: [handler("end")] });
  const raw = chain([userTask("A", "H"), throwing("C", compensateAll)], "none", parts({ elements: [H], flows: [] }), cibOptions);
  const asked = driveFrom(raw, [], complete("A"), complete("H"));
  assert.ok(!asked.ok && asked.failure.tag === "request", JSON.stringify(asked));
  const request = (asked.failure as unknown as { request: { payload: Json } }).request.payload;
  assert.deepEqual([request.holder, request.event, request.position], ["H", "end", 0]);
  const answers = [{ kind: "listener", request: { ...request, bindings: [] }, answer: raising("E1") }];
  assert.deepEqual(driveFrom(raw, [], complete("A"), { ...complete("H"), answers }),
    { ok: false, failure: { tag: "rolledBack", code: "listener-compensation-raised" } });
});

test("a cancelled task's end listener's write into a removed frame is read by its Sub-Process's cancelled end listener", () => {
  // One removal cancels `T` and `P`, whose end listeners run in turn after the micro-step through the frames it took
  // (`Draft.frames`); `T`'s write of `P`'s local `loc` lands in `P`'s removed frame, so `P`'s listener sees it.
  const hit = boundary("Hit", hitCondition, { outgoing: ["b1"] });
  const keyed = decodedCib(model([
    start("S"), scope("P", "embedded", {}, { boundaries: [hit], inputs: [mapping("loc", variable("a"))], listeners: [handler("end")] }),
    end("E"), end("HE"), start("PS", null, [], "P"),
    activity("T", userWork(), { listeners: [handler("end")] }, "P"), end("PE", "none", "P"),
  ], [flow("f1", "S", "P"), flow("f2", "P", "E"), flow("b1", "Hit", "HE"), flow("p1", "PS", "T"), flow("p2", "T", "PE")])(base()));
  const asked = step(keyed, started(keyed), completeT([answerAt(0, ranHit),
    cancelAnswer(0, { kind: "ran", operations: [setOp("loc", integer(9))] })]));
  assert.ok(!asked.ok && asked.failure.tag === "request", JSON.stringify(asked));
  const payload = (asked.failure as unknown as { request: { payload: { holder: string; event: string; bindings: [string, Json][] } } }).request.payload;
  assert.deepEqual([payload.holder, payload.event], ["P", "cancelledEnd"]);
  assert.deepEqual(payload.bindings.filter(([name]) => name === "loc"), [["loc", kernelInt(9)]]);
});

/**
 * `S -> P -> B -> E`: the Sub-Process `P` (`PS -> T -> PE`) with the local `loc = a`, the interrupting Conditional boundary
 * `Hit` (`${hit}`) and end listeners on itself and on its User Task `T`; the Sub-Process `B` after it. `items` are the
 * Properties `P` and `B` declare.
 */
function besideDeclaring(items: { P?: string[]; B?: string[] }): Program {
  const hit = boundary("Hit", hitCondition, { outgoing: ["b1"] });
  return decodedCib(model([
    start("S"), scope("P", "embedded", { items: items.P ?? [] }, { boundaries: [hit], inputs: items.P === undefined ? [mapping("loc", variable("a"))] : [], listeners: [handler("end")] }),
    scope("B", "embedded", { items: items.B ?? [] }), end("E"), end("HE"), start("PS", null, [], "P"),
    activity("T", userWork(), { listeners: [handler("end")] }, "P"), end("PE", "none", "P"), start("BS", null, [], "B"), end("BE", "none", "B"),
  ], [flow("f1", "S", "P"), flow("f2", "P", "B"), flow("f3", "B", "E"), flow("b1", "Hit", "HE"), flow("p1", "PS", "T"), flow("p2", "T", "PE"),
    flow("i1", "BS", "BE")])(base()));
}
/** What the listener request `step` ended in shows of `name`. */
function requested(outcome: ReturnType<typeof step>, name: string): [string, unknown[]] {
  assert.ok(!outcome.ok && outcome.failure.tag === "request", JSON.stringify(outcome));
  const { holder, bindings } = (outcome.failure as unknown as { request: { payload: { holder: string; bindings: [string, Json][] } } }).request.payload;
  return [holder, bindings.filter(([bound]) => bound === name).map(([, value]) => value)];
}

test("a cancelled end listener outside a Sub-Process that declares its local's name as an item reads and writes the local", () => {
  const keyed = besideDeclaring({ B: ["loc"] });
  assert.deepEqual(requested(step(keyed, started(keyed), completeT([answerAt(0, ranHit)])), "loc"), ["T", [kernelInt(1)]]);
  const wrote9 = cancelAnswer(0, { kind: "ran", operations: [setOp("loc", integer(9))] });
  assert.deepEqual(requested(step(keyed, started(keyed), completeT([answerAt(0, ranHit), wrote9])), "loc"), ["P", [kernelInt(9)]]);
});

test("a cancelled end listener inside the declaring Sub-Process sees no outer variable of the item's name while the item is unset", () => {
  // The start gives the process `a = 1`, and `P` declares the item `a`: the removed `P` still hides the process's `a`.
  const keyed = besideDeclaring({ P: ["a"] });
  const wrote9 = cancelAnswer(0, { kind: "ran", operations: [setOp("a", integer(9))] });
  assert.deepEqual(requested(step(keyed, started(keyed), completeT([answerAt(0, ranHit)])), "a"), ["T", []]);
  assert.deepEqual(requested(step(keyed, started(keyed), completeT([answerAt(0, ranHit), wrote9])), "a"), ["P", [kernelInt(9)]]);
});

/** The answers a run asks for, each `ran` without operations, and the input's outcome once none is missing. */
function answering(keyed: Program, state: State | null, raw: Json, writes: (holder: string, event: string) => Json[] = () => []):
  { asked: string[][]; outcome: ReturnType<typeof step> } {
  const answers: Json[] = [];
  const asked: string[][] = [];
  for (let round = 0; round < 8; round += 1) {
    const outcome = step(keyed, state, stimulus({ ...raw, answers }));
    if (outcome.ok || outcome.failure.tag !== "request") return { asked, outcome };
    const payload = (outcome.failure as unknown as { request: { payload: { key: string; holder: string; event: string; position: number } } })
      .request.payload;
    asked.push([payload.holder, payload.event]);
    answers.push({ kind: "listener", request: { key: payload.key, holder: payload.holder, event: payload.event, position: payload.position,
      bindings: [] }, answer: { kind: "ran", operations: writes(payload.holder, payload.event) } });
  }
  assert.fail("more than eight listener requests");
}

/**
 * `S -> G`, a fork to the User Task `Other`, which has an end listener, then `OE`, and to the User Task `T`, then `finish`;
 * the process has a start and an end listener, under CIB's reading of a scope's abnormal end.
 */
function forkedTo(finish: Json): Program {
  const keyed = decodeProgram(wired(withOptions({ ...model([
    start("S"), gateway("G", "parallel", { outgoing: ["g1", "g2"] }), activity("Other", userWork(), { listeners: [handler("end")] }),
    end("OE"), activity("T", userWork()), finish,
  ], [flow("f1", "S", "G"), flow("g1", "G", "Other"), flow("g2", "G", "T"), flow("o1", "Other", "OE"), flow("t1", "T", "Finish")])(base()),
  listeners: [handler("end"), handler("start")] }, { ...cibOptions, abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed" })));
  assert.ok(keyed.ok, keyed.ok ? "" : keyed.refusal);
  return keyed.value;
}
const bare: Json = { commandId: "c", kind: "start", instanceId: "I", variables: [] };
const completing: Json = { commandId: "d", kind: "command", occurrence: { processInstanceId: "I", elementId: "T", activation: 1 },
  action: { kind: "completeUserTask", values: [] } };

test("a start runs the process's start listeners before its start Event begins", () => {
  const { asked, outcome } = answering(forkedTo(end("Finish")), null, bare);
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.deepEqual(asked, [["Process_SimpleBooleanChoice", "start"]]);
});

test("a Terminate End that completes the instance runs the process's end listener after the other path's cancelled end", () => {
  // Verify run 50290978472, `root-terminate-ends`: CIB answers `ocpn`, Other's end listener cancelled, then the process's
  // end listener not cancelled (`TerminateEndEventActivityBehavior.java:37`, `end(true)`).
  const keyed = forkedTo(end("Finish", terminateThrow));
  const begun = answering(keyed, null, bare).outcome;
  assert.ok(begun.ok, JSON.stringify(begun));
  const { asked, outcome } = answering(keyed, begun.value, completing);
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.deepEqual(asked, [["Other", "cancelledEnd"], ["Process_SimpleBooleanChoice", "end"]]);
  assert.equal(outcome.value.status, "completed");
});

test("an end listener's local operation at a Task without a frame beside another live path ends unsupported", () => {
  // CIB runs `Other` on its path's concurrent execution, whose locals a join drops and the last path left merges
  // (CIB-LIM-0099, `PvmExecutionImpl.java:1042-1051`, `:577-609`); once `T`'s path has ended, `Other`'s path is the
  // scope's own execution and the local lands at the root.
  const keyed = forkedTo(end("Finish"));
  const begun = answering(keyed, null, bare).outcome;
  assert.ok(begun.ok, JSON.stringify(begun));
  const completeOther: Json = { ...completing, occurrence: { processInstanceId: "I", elementId: "Other", activation: 1 } };
  const local = (holder: string) => holder === "Other" ? [{ kind: "setLocal", name: "z", value: integer(1) }] : [];
  assert.deepEqual(answering(keyed, begun.value, completeOther, local).outcome,
    { ok: false, failure: { tag: "unsupported", code: "local-variable-beside-path" } });
  const alone = answering(keyed, begun.value, completing).outcome;
  assert.ok(alone.ok, JSON.stringify(alone));
  const landed = answering(keyed, alone.value, completeOther, local).outcome;
  assert.ok(landed.ok, JSON.stringify(landed));
  assert.deepEqual(rootVariables(landed.value).get("z"), kernelInt(1));
});

/**
 * `S -> C -> E`, the Call `C` with an end listener and the interrupting Message boundary `B -> BE`; the called process
 * `CS -> CU -> CE` has `calledListeners`, an end listener unless given, and its User Task `CU` an end listener of its own
 * and the inputs `taskInputs`.
 */
function callingBesideStop(calledListeners: Json[] = [handler("end")], call: Json = callWork(), taskInputs: Json[] = []): Program {
  const json = model([
    start("S"), activity("C", call, { listeners: [handler("end")], boundaries: [boundary("B", message({ messageRef: "M", name: text("stop") }), { outgoing: ["b"] })] }),
    end("E"), end("BE"), start("CS"), activity("CU", userWork(), { listeners: [handler("end")], inputs: taskInputs }), end("CE"),
  ], [flow("s", "S", "C"), flow("c", "C", "E"), flow("b", "B", "BE"), flow("cs", "CS", "CU"), flow("cu", "CU", "CE")])(base());
  const keyed = decodeProgram(wired(withOptions({ ...json, processes: [{ definition: definitionRef("Called"), children: ["CS", "CU", "CE"],
    variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: calledListeners }] }, cibOptions)));
  assert.ok(keyed.ok, keyed.ok ? "" : keyed.refusal);
  return keyed.value;
}

test("an interrupting boundary on a Call runs the called Task's, the called process's and the Call's end listeners in that order", () => {
  // CIB deletes the called instance leaf first and before the Call's execution (`PvmAtomicOperationDeleteCascade.java:35-70`);
  // `cancel-called-by-boundary` shows only the caller's `kc`, the called instance's writes staying in it.
  const keyed = callingBesideStop();
  const begun = answering(keyed, null, bare).outcome;
  assert.ok(begun.ok, JSON.stringify(begun));
  const { asked, outcome } = answering(keyed, begun.value, { commandId: "d", kind: "deliver",
    trigger: { kind: "message", channel: { kind: "directMessage", messageId: "M" } }, occurrence: { processInstanceId: "I", elementId: "B", activation: 1 } });
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.deepEqual(asked, [["CU", "cancelledEnd"], ["Called", "cancelledEnd"], ["C", "cancelledEnd"]]);
});

test("a Call runs its called process's start listeners at the called root, after its inputs, before the called start Event begins", () => {
  // CIB starts the called instance as any process instance, its start listeners first (`PvmAtomicOperationProcessStart.java:41-47`),
  // on the called root that already holds the Call's input copies (`CallableElementActivityBehavior.java:116-128`).
  const keyed = callingBesideStop([handler("start")], callWork({ inputs: [mapping("a", literalValue(integer(1)), "callVariable")] }),
    [mapping("seen", variable("w"))]);
  const first = step(keyed, null, stimulus(bare));
  assert.ok(!first.ok && first.failure.tag === "request", JSON.stringify(first));
  const request = (first.failure as unknown as { request: { payload: { holder: string; event: string; bindings: unknown } } }).request.payload;
  assert.deepEqual([request.holder, request.event, request.bindings], ["Called", "start", [["a", kernelInt(1)]]]);
  const { asked, outcome } = answering(keyed, null, bare, () => [setOp("w", integer(3))]);
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.deepEqual(asked, [["Called", "start"]]);
  assert.deepEqual(openOf(keyed, outcome.value).filter((wait) => wait.userTask !== undefined).map((wait) => wait.userTask.inputs),
    [[{ name: "seen", value: integer(3) }]]);
});

test("a called instance's normal end runs its process's end listeners after its last Task's, before the Call's outputs and end listener", () => {
  // CIB runs the called process's end listeners before it passes the Call's outputs (`PvmAtomicOperationProcessEnd.java:37-61`).
  const keyed = callingBesideStop([handler("end")], callWork({ outputs: [mapping("out", variable("w"), "callVariable")] }));
  const begun = answering(keyed, null, bare).outcome;
  assert.ok(begun.ok, JSON.stringify(begun));
  const { asked, outcome } = answering(keyed, begun.value, { commandId: "d", kind: "command",
    occurrence: { processInstanceId: "call:1:I:1:C:1", elementId: "CU", activation: 1 }, action: { kind: "completeUserTask", values: [] } },
    (holder) => holder === "Called" ? [setOp("w", integer(5))] : []);
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.deepEqual(asked, [["CU", "end"], ["Called", "end"], ["C", "end"]]);
  const root = new Map(variablesOf(outcome.value.variables)).get(rootScope) ?? [];
  assert.deepEqual(root.filter(([name]) => name === "out"), [["out", kernelInt(5)]]);
});

/** The root's own variables after `state`, by name. */
const rootVariables = (state: State): Map<string, unknown> => new Map(new Map(variablesOf(state.variables)).get(rootScope) ?? []);

test("an end listener's operations apply in order, each seeing the one before, and remove deletes the nearest holder", () => {
  // R-67: CIB's `execution.setVariable` and `removeVariable` act on the execution tree when called
  // (`AbstractVariableScope.java:327-346`, `:447-465`).
  const keyed = program([handler("end")]);
  const outcome = step(keyed, started(keyed), completeT([answerAt(0, { kind: "ran", operations: [
    setOp("x", integer(1)), setOp("x", integer(2)), { kind: "remove", name: "a" }, { kind: "remove", name: "never" },
    setOp("y", integer(0))] })]));
  assert.ok(outcome.ok, JSON.stringify(outcome));
  const root = rootVariables(outcome.value);
  assert.deepEqual([root.get("x"), root.has("a"), root.has("never")], [kernelInt(2), false, false]);
});

test("an end listener's local operations on a Task without a frame act on the scope occurrence its last path runs in", () => {
  // CIB runs the last path of a scope on the scope's own execution (`PvmExecutionImpl.java:577-609`), so
  // `setVariableLocal` there writes the scope's variables; the probe's answer P1 reads it at the root.
  const keyed = program([handler("end")]);
  const outcome = step(keyed, started(keyed), completeT([answerAt(0, { kind: "ran", operations: [
    { kind: "setLocal", name: "loc", value: integer(3) }, { kind: "removeLocal", name: "a" }, setOp("y", integer(0))] })]));
  assert.ok(outcome.ok, JSON.stringify(outcome));
  const root = rootVariables(outcome.value);
  assert.deepEqual([root.get("loc"), root.has("a")], [kernelInt(3), false]);
});

test("a listener's write through another activity's execution ends unsupported", () => {
  const keyed = program([handler("end")]);
  assert.deepEqual(step(keyed, started(keyed), completeT([answerAt(0, { kind: "ran", operations: [
    { kind: "setIn", name: "x", value: integer(1), activity: "T" }] })])),
  { ok: false, failure: { tag: "unsupported", code: "script-write-target-activity" } });
});

test("an answer with more operations than Bounds.scriptOperations ends unsupported before any applies", () => {
  const bounds = {
    containerLevels: 4, containerMembers: 32, valueNodes: 256, canonicalBytes: 16384, textBytes: 1024, keyBytes: 1024, instanceIdentityBytes: 1024,
    scriptAnswers: 64, listenerAnswers: 64, scriptOperations: 1, closureSteps: 100000, closureWork: 10000000,
  };
  const keyed = program([handler("end")], {}, { bounds });
  const answered = (count: number) => step(keyed, started(keyed), completeT([answerAt(0, { kind: "ran",
    operations: Array.from({ length: count }, (_, index) => setOp(index === 0 ? "y" : `x${index}`, integer(index))) })]));
  assert.equal(answered(1).ok, true);
  assert.deepEqual(answered(2), { ok: false, failure: { tag: "unsupported", code: "script-operation-bound" } });
});

test("a cancelled task's end listener's local operation ends unsupported; its outward one lands as before", () => {
  // The retained probe P4: CIB keeps the local on the cancelled execution or its enclosing one, which the cancellation
  // may have removed; the kernel refuses it until PLAN:G places it.
  const keyed = enclosedLocal();
  const local = step(keyed, started(keyed), completeT([answerAt(0, ranHit),
    cancelAnswer(0, { kind: "ran", operations: [{ kind: "setLocal", name: "z", value: integer(1) }] })]));
  assert.deepEqual(local, { ok: false, failure: { tag: "unsupported", code: "listener-local-cancelled" } });
  const outward = step(keyed, started(keyed), completeT([answerAt(0, ranHit),
    cancelAnswer(0, { kind: "ran", operations: [setOp("z", integer(7))] })]));
  assert.ok(outward.ok, JSON.stringify(outward));
});

test("a Multi-Instance instance's start listener's local operation ends unsupported; an outward one lands", () => {
  // The probe's answer P5: a sequential instance's local lives on the body's execution and a parallel one's on its own
  // concurrent execution; the kernel refuses both until PLAN:G places them.
  const items = { kind: "list", value: [integer(1)] };
  const keyed = program([handler("start")], { multiInstance: loop({ mode: "sequential" }) });
  const begin = { commandId: "c", kind: "start", instanceId: "I", variables: [wireBinding("items", items)] };
  assert.deepEqual(answering(keyed, null, begin, () => [{ kind: "setLocal", name: "z", value: integer(1) }]).outcome,
    { ok: false, failure: { tag: "unsupported", code: "local-operation-multi-instance" } });
  const outward = answering(keyed, null, begin, () => [setOp("z", integer(1))]).outcome;
  assert.ok(outward.ok, JSON.stringify(outward));
  assert.deepEqual(rootVariables(outward.value).get("z"), kernelInt(1));
});
