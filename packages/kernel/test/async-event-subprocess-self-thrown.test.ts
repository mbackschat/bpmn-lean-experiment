/**
 * R-06 under a Signal its own Process throws: an interrupting Event Sub-Process marked `asyncBefore` that a Signal thrown
 * inside the scope occurrence it interrupts starts. The throw queues its receivers' firings ahead of its own completion
 * (CIB-OP-0019), so the firing must leave the thrower standing until that completion ran, as an unmarked one's does
 * (#151): the input commits with the job as the interrupted scope occurrence's only work, and nothing behind the thrower
 * begins. Each run goes through lean-paired.ts, so the Lean kernel answers it too.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { admit, decodeProgram, step, stimulusFromJson, valuesOf } from "./lean-paired.ts";
import type { Program, State } from "@bpmn-lean/kernel";

import {
  activity, base, boundary, callWork, catchEvent, copies, definitionRef, end, eventSubProcess, flow, gateway, hears, juel, literalValue, mapping,
  scope, start, throwing, throws, userWork, variable, wired, withEventEnvelope, withOptions,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const options = { signalPayload: "variables", evaluator: "juel", undeclaredWrite: "atInstanceRoot", branchSchedule: "declarationDepthFirst", abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed" };
type Part = Readonly<{ elements: Json[]; flows: Json[] }>;

/** An InputSet no write makes available, which holds its element's occurrence (R-24). */
const unavailable: Json = { inputs: [mapping("local", variable("missing"), "dataAssociation")] };
/** The Event Sub-Process `id` of `parent` on the Signal `Sig`, interrupting, `held` or free: `${id}S -> ${id}T -> ${id}E`. */
const handler = (marked: boolean, parent: string | null = null, id = "H", held = false): Part => ({
  elements: [scope(id, eventSubProcess(hears("Sig"), true), {}, { asyncBefore: marked, ...(held ? unavailable : {}) }, parent),
    withEventEnvelope(start(`${id}S`, hears("Sig"), [], id), {}), activity(`${id}T`, userWork(), {}, id), end(`${id}E`, "none", id)],
  flows: [flow(`${id}1`, `${id}S`, `${id}T`), flow(`${id}2`, `${id}T`, `${id}E`)],
});
/** `S -> T -> X`, `X` a Signal End, in `parent`, whose elements' identifiers start with `prefix`. */
const thrower = (parent: string | null = null, prefix = ""): Part => ({
  elements: [start(`${prefix}S`, null, [], parent), activity("T", userWork(), {}, parent), end("X", throws("Sig"), parent)],
  flows: [flow("t1", `${prefix}S`, "T"), flow("t2", "T", "X")],
});
/** `S -> host -> V -> E`, `V` a User Task. */
const around = (host: string, element: Json): Part => ({
  elements: [start("S"), element, activity("V", userWork()), end("E")],
  flows: [flow("a1", "S", host), flow("a2", host, "V"), flow("a3", "V", "E")],
});

function program(parts: readonly Part[], extra: Json = {}): Program {
  const json = { ...base(), elements: parts.flatMap((part) => part.elements), flows: parts.flatMap((part) => part.flows), ...extra };
  const decoded = decodeProgram(wired(withOptions(json, options)));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  assert.equal(admit(decoded.value), null);
  return decoded.value;
}

const at = (elementId: string, over: Json = {}): Json => ({ processInstanceId: "I", elementId, activation: 1, ...over });
/** What addresses the instance the Call `C` called. */
const called: Json = { processInstanceId: "call:1:I:1:C:1" };
const begin: Json = { kind: "start", instanceId: "I", variables: [] };
const complete = (elementId: string, over: Json = {}): Json =>
  ({ kind: "command", occurrence: at(elementId, over), action: { kind: "completeUserTask", values: [] } });
const runJob = (elementId: string, over: Json = {}): Json =>
  ({ kind: "timerFire", logicalTimeMs: 0, occurrence: at(elementId, { role: "job", ...over }) });

/** The state after `stimuli`, each of which must commit. */
function run(json: Program, ...stimuli: readonly Json[]): State {
  let state: State | null = null;
  for (const [index, stimulus] of stimuli.entries()) {
    const input = stimulusFromJson({ commandId: `c${index}`, ...stimulus });
    assert.ok(input.ok, input.ok ? "" : input.refusal);
    const outcome = step(json, state, input.value[1]);
    assert.ok(outcome.ok, `step ${index}: ${JSON.stringify(outcome)}`);
    state = outcome.value;
  }
  assert.ok(state !== null);
  return state;
}
const waits = (state: State): string[] => valuesOf(state.openItems).map((item) => `${item.element}:${item.kind.tag}`).sort();
/** Every occurrence the state holds, so that work beside the job shows even where it opens no wait. */
const standing = (state: State): string[] => valuesOf(state.occurrences).map((occurrence) => `${occurrence.element}:${occurrence.role}`).sort();

/** What each transition of the journal ended: `cause: element terminal`. */
const ends = (state: State): string[] => state.journal.flatMap((transition) => transition.ended.map(([occurrence, terminal]) =>
  `${transition.cause.tag === "signal" ? transition.cause.name : transition.cause.tag}: ${occurrence.element} ${terminal}`));

/** `json`'s thrower stands `H`'s job alone in the interrupted scope occurrence, beside `outside`; the job's run begins `H`. */
function interrupts(json: Program, outside: readonly string[] = []): void {
  const stood = run(json, begin, complete("T"));
  assert.deepEqual(waits(stood), ["H:job"]);
  assert.deepEqual(standing(stood), ["H:job", ...outside].sort());
  assert.deepEqual(waits(run(json, begin, complete("T"), runJob("H"))), ["HT:userTask"]);
}

test("a Signal End in the interrupted scope stands the marked handler's job, whose run begins it to its end", () => {
  const json = program([thrower(), handler(true)]);
  interrupts(json);
  assert.equal(run(json, begin, complete("T"), runJob("H"), complete("HT")).status, "completed");
});

test("an unmarked handler of the same throw begins in the throwing input", () => {
  assert.deepEqual(waits(run(program([thrower(), handler(false)]), begin, complete("T"))), ["HT:userTask"]);
});

test("the work behind an Intermediate Signal throw never begins once the marked handler interrupts", () => {
  interrupts(program([
    { elements: [start("S"), activity("T", userWork()), throwing("X", throws("Sig")), activity("V", userWork()), end("E")],
      flows: [flow("f1", "S", "T"), flow("f2", "T", "X"), flow("f3", "X", "V"), flow("f4", "V", "E")] },
    handler(true)]));
});

test("a throw inside a Sub-Process stands the outer marked handler's job with the Sub-Process gone", () => {
  interrupts(program([around("Q", scope("Q", "embedded")), thrower("Q", "Q"), handler(true)]));
});

test("a throw beside a marked handler in one Sub-Process leaves the Sub-Process by the handler's end alone", () => {
  const json = program([around("Q", scope("Q", "embedded")), thrower("Q", "Q"), handler(true, "Q")]);
  interrupts(json, ["Q:element"]);
  assert.deepEqual(waits(run(json, begin, complete("T"), runJob("H"), complete("HT"))), ["V:userTask"]);
});

test("of two marked handlers of one throw the outer one's job stands alone", () => {
  interrupts(program([around("Q", scope("Q", "embedded")), thrower("Q", "Q"), handler(true, "Q", "K"), handler(true)]));
});

test("the interruption is a transition of its own, behind the thrower's completion", () => {
  const json = program([
    { elements: [start("S"), gateway("P", "parallel"), activity("T", userWork()), end("X", throws("Sig")), activity("U", userWork()), end("E")],
      flows: [flow("f1", "S", "P"), flow("f2", "P", "T"), flow("f3", "T", "X"), flow("f4", "P", "U"), flow("f5", "U", "E")] },
    handler(true)]);
  interrupts(json);
  assert.deepEqual(ends(run(json, begin, complete("T"))).slice(-2), ["complete: X completed", "interrupt: U cancelled"]);
});

test("of an inner marked and an outer unmarked handler of one throw the outer one runs alone", () => {
  const stood = run(program([around("Q", scope("Q", "embedded")), thrower("Q", "Q"), handler(true, "Q", "K"), handler(false)]), begin, complete("T"));
  assert.deepEqual(waits(stood), ["HT:userTask"]);
});

/** `S -> P`, a fork to the Sub-Process `Q` and to `beside`, whose `R` begins behind `P`. */
const forked = (beside: Part): Part => ({
  elements: [start("S"), gateway("P", "parallel"), scope("Q", "embedded"), end("E"), ...beside.elements],
  flows: [flow("a1", "S", "P"), flow("a2", "P", "Q"), flow("a3", "Q", "E"), flow("a4", "P", "R"), ...beside.flows],
});

test("a second receiver of the throw outside the interrupted scope goes on beside the job", () => {
  const json = program([
    forked({ elements: [catchEvent("R", hears("Sig")), activity("V", userWork()), end("F")], flows: [flow("b1", "R", "V"), flow("b2", "V", "F")] }),
    thrower("Q", "Q"), handler(true, "Q")]);
  const stood = run(json, begin, complete("T"));
  assert.deepEqual(waits(stood), ["H:job", "V:userTask"]);
  assert.deepEqual(standing(stood), ["H:job", "Q:element", "V:element"]);
  assert.deepEqual(waits(run(json, begin, complete("T"), runJob("H"))), ["HT:userTask", "V:userTask"]);
  assert.equal(run(json, begin, complete("T"), runJob("H"), complete("HT"), complete("V")).status, "completed");
});

/** `X` throwing `Sig` with `flag` set, in `Q` beside its marked handler `H`, and the process's own `G` on `flag`. */
const heard = (interrupting: boolean): Program => {
  const carrying = throws("Sig") as { signal: { payload: Json } };
  const event = { signal: { payload: { ...carrying.signal.payload, payload: copies([mapping("flag", literalValue({ kind: "boolean", value: true }), "callVariable")]) } } };
  const flagged: Json = { condition: { payload: { condition: juel({ identifier: { name: "flag" } }), variableName: null, variableEvents: [] } } };
  return program([around("Q", scope("Q", "embedded")),
    { elements: [start("QS", null, [], "Q"), activity("T", userWork(), {}, "Q"), end("X", event, "Q")], flows: [flow("t1", "QS", "T"), flow("t2", "T", "X")] },
    handler(true, "Q"),
    { elements: [scope("G", eventSubProcess(flagged, interrupting)), withEventEnvelope(start("GS", flagged, [], "G"), {}), activity("GT", userWork(), {}, "G"), end("GE", "none", "G")],
      flows: [flow("g1", "GS", "GT"), flow("g2", "GT", "GE")] }], { variables: ["flag"] });
};

test("an outer Conditional start hears the payload the marked handler's firing writes and leaves its job standing", () => {
  const stood = run(heard(false), begin, complete("T"));
  assert.deepEqual(waits(stood).filter((wait) => !wait.startsWith("GS:")), ["GT:userTask", "H:job"]);
});

test("an outer interrupting Conditional start that hears the payload ends the marked handler's job with its scope", () => {
  assert.deepEqual(waits(run(heard(true), begin, complete("T"))), ["GT:userTask"]);
});

/** `S -> C -> V -> E`, `C` a Call of `CS -> T -> X` with the marked handler `H`, beside the caller's own `outer`. */
const calledProcess = (...children: readonly string[]): Json => ({
  processes: [{ definition: definitionRef("Called"), children: [...children], variables: [], executable: true, declarations: [],
    priorities: { job: null, task: null }, listeners: [] }],
});
const calling = (...outer: readonly Part[]): Program =>
  program([around("C", activity("C", callWork())), thrower(null, "C"), handler(true), ...outer], calledProcess("CS", "T", "X", "H"));

test("a throw in a called process interrupts that process's instance alone, and its handler's end returns the call", () => {
  const json = calling();
  const stood = run(json, begin, complete("T", called));
  assert.deepEqual(waits(stood), ["H:job"]);
  assert.deepEqual(standing(stood), ["C:element", "H:job"]);
  assert.deepEqual(waits(run(json, begin, complete("T", called), runJob("H", called))), ["HT:userTask"]);
  assert.deepEqual(waits(run(json, begin, complete("T", called), runJob("H", called), complete("HT", called))), ["V:userTask"]);
});

test("the caller's own handler of the throw ends the call with its marked handler", () => {
  assert.deepEqual(waits(run(calling(handler(false, null, "K")), begin, complete("T", called))), ["KT:userTask"]);
  assert.deepEqual(waits(run(calling(handler(true, null, "K")), begin, complete("T", called))), ["K:job"]);
});

/**
 * The receivers of one throw fire in arming order (`ownReceivers`), so the caller's `K`, armed before the Call, fires before
 * the called process's `H` although the identifier `z`, unlike `I`, sorts after `call:1:z:1:C:1`.
 */
const later = { begin: { ...begin, instanceId: "z" } as Json, called: { processInstanceId: "call:1:z:1:C:1" } as Json };

test("the caller's handler ends the call with its marked one whatever the caller's identifier", () => {
  for (const marked of [false, true]) {
    const stood = run(calling(handler(marked, null, "K")), later.begin, complete("T", later.called));
    assert.deepEqual(standing(stood), marked ? ["K:job"] : ["K:element", "KT:element"]);
  }
});

test("the caller's identifier does not decide which receiver of a throw fires first", () => {
  const json = program([
    { elements: [start("S"), gateway("P", "parallel"), activity("C", callWork()), activity("U", userWork()), end("X", throws("Sig")), end("E")],
      flows: [flow("a1", "S", "P"), flow("a2", "P", "C"), flow("a3", "C", "E"), flow("a4", "P", "U"), flow("a5", "U", "X")] },
    { elements: [start("CS"), activity("T", userWork()), end("CE")], flows: [flow("t1", "CS", "T"), flow("t2", "T", "CE")] },
    handler(true), handler(false, null, "K")], calledProcess("CS", "T", "CE", "H"));
  const stood = run(json, later.begin, complete("U", { processInstanceId: "z" }));
  assert.deepEqual(waits(stood), ["KT:userTask"]);
  assert.deepEqual(ends(stood), ends(run(json, begin, complete("U"))));
  assert.deepEqual(ends(stood).slice(-4), ["complete: X completed", "begin: T cancelled", "begin: C cancelled", "begin: KS completed"]);
});

/**
 * `H` waits held, so it drops its start's reservation (`Scopes.heldStart`) in its own begin: a cancellation queued instead
 * would find its occurrence gone once an outer receiver that fires behind `H` removed the process around both, which is an
 * invariant failure. In arming order the outer receiver fires first, so the outcomes below no longer show the difference.
 */
test("a held interrupting handler drops its start's reservation in its own begin and leaves nothing queued", () => {
  const stood = run(program([thrower(), handler(false, null, "H", true)]), begin, complete("T"));
  assert.deepEqual(waits(stood), []);
  assert.deepEqual(stood.journal.map(({ cause }) => cause.tag === "signal" ? cause.name : cause.tag), ["input", "arrive", "fire", "complete", "begin"]);
});

const outerReceivers: readonly (readonly [name: string, waits: readonly string[], call: Json, part: (parent: string | null) => Part])[] = [
  ["a marked handler", ["K:job"], {}, (parent) => handler(true, parent, "K")],
  ["an unmarked handler", ["KT:userTask"], {}, (parent) => handler(false, parent, "K")],
  ["a boundary on the Call", ["BT:userTask"], { boundaries: [boundary("B", hears("Sig"))] }, (parent) => ({
    elements: [activity("BT", userWork(), {}, parent), end("BE", "none", parent)],
    flows: [flow("b1", "B", "BT"), flow("b2", "BT", "BE")] })],
];
for (const [name, answer, call, outer] of outerReceivers) {
  test(`${name} of the caller ends the called process whose own handler of the throw waits held`, () => {
    const json = program([around("C", activity("C", callWork(), call)), thrower(null, "C"), handler(false, null, "H", true), outer(null)],
      calledProcess("CS", "T", "X", "H"));
    assert.deepEqual(waits(run(json, begin, complete("T", called))), answer);
  });

  test(`${name} around the Call ends the called process held by a throw outside both`, () => {
    const json = program([
      { elements: [start("S"), gateway("P", "parallel"), scope("Q", "embedded"), activity("U", userWork()), end("X", throws("Sig")), end("E")],
        flows: [flow("a1", "S", "P"), flow("a2", "P", "Q"), flow("a3", "Q", "E"), flow("a4", "P", "U"), flow("a5", "U", "X")] },
      { elements: [start("QS", null, [], "Q"), activity("C", callWork(), call, "Q"), end("QE", "none", "Q")], flows: [flow("q1", "QS", "C"), flow("q2", "C", "QE")] },
      { elements: [start("CS"), activity("T", userWork()), end("CE")], flows: [flow("t1", "CS", "T"), flow("t2", "T", "CE")] },
      handler(false, null, "H", true), outer("Q")], calledProcess("CS", "T", "CE", "H"));
    assert.deepEqual(waits(run(json, begin, complete("U"))), answer);
  });
}
