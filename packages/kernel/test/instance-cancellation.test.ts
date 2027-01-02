/**
 * `cancelInstance`, an operator's end of one running process instance (docs/kernel/semantics/WORK-SEMANTICS-SPEC.md,
 * "Instance cancellation"; CIB-EXT-0077): whatever stands open ends cancelled, as BPMN 2.0.2 §10.5.1 describes
 * Termination, "without compensation or Event handling", and the root's variables stay. The gate reads the instance the
 * input names, never what it waits for, so each kind of open work is cancelled once here.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, step, stimulusFromJson, valuesOf, variablesOf } from "./lean-paired.ts";
import type { Outcome, Program, State } from "@bpmn-lean/kernel";

import {
  activity, append, base, boundary, callWork, catchEvent, condition, definitionRef, duration, end, eventSubProcess, flow,
  gateway, loop, message, scope, serviceWork, signal, simpleBoolean, start, task, userWork, wired, withFlows,
  withOptions,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";
import { chain, compensateAll, handlerTask, parts, throwing, userTask } from "./compensation-support.ts";

const begin: Json = { kind: "start", instanceId: "I", variables: [{ name: "kept", value: { kind: "string", value: "before" } }] };
const cancel = (over: Json = {}): Json =>
  ({ kind: "cancelInstance", processInstanceId: "I", externallyTerminated: true, ...over });
const complete = (elementId: string, activation = 1, processInstanceId = "I", values: Json[] = []): Json => ({
  kind: "command", occurrence: { processInstanceId, elementId, activation }, action: { kind: "completeUserTask", values },
});

function programOf(json: Json): Program {
  const decoded = decodeProgram(wired(json));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  return decoded.value;
}

function apply(program: Program, state: State | null, raw: Json): Outcome {
  const stimulus = stimulusFromJson({ commandId: "c", ...raw });
  assert.ok(stimulus.ok, stimulus.ok ? "" : stimulus.refusal);
  return step(program, state, stimulus.value[1]);
}

function run(program: Program, stimuli: readonly Json[]): State {
  let state: State | null = null;
  for (const raw of stimuli) {
    const outcome = apply(program, state, raw);
    assert.ok(outcome.ok, JSON.stringify(outcome));
    state = outcome.value;
  }
  assert.ok(state !== null);
  return state;
}

const waiting = (state: State): string[] => valuesOf(state.openItems).map((item) => item.element as string).sort();
const failureOf = (outcome: Outcome): unknown => outcome.ok ? "committed" : [outcome.failure.tag, (outcome.failure as { code?: string }).code];

/** Every occurrence the last input ended, as `<element> <terminal>`, and what it began. */
const ended = (state: State): string[] => state.journal.flatMap((transition) =>
  transition.ended.map(([key, terminal]) => `${key.element} ${terminal}`)).sort();
const begun = (state: State): string[] => state.journal.flatMap((transition) => transition.started.map((fact) => fact.occurrence.element as string));

/**
 * After `begin` and `stimuli` `program` waits at `open`; its cancellation leaves nothing of it, begins nothing, ends
 * exactly `gone` as cancelled and keeps the root's variables; a later input finds the instance ended.
 */
function cancels(json: Json, stimuli: readonly Json[], open: readonly string[], gone: readonly string[], started = begin): void {
  const program = programOf(json);
  const before = run(program, [started, ...stimuli]);
  assert.equal(before.status, "running");
  assert.deepEqual(waiting(before), [...open]);
  const outcome = apply(program, before, cancel());
  assert.ok(outcome.ok, JSON.stringify(outcome));
  const after = outcome.value;
  assert.equal(after.status, "cancelled");
  assert.deepEqual([waiting(after), valuesOf(after.occurrences), valuesOf(after.scopes).length], [[], [], 1]);
  assert.deepEqual(ended(after), gone.map((element) => `${element} cancelled`));
  assert.deepEqual(begun(after), []);
  assert.deepEqual(variablesOf(after.variables), variablesOf(before.variables).filter(([owner]) => owner === ""));
  assert.deepEqual(failureOf(apply(program, after, cancel())), ["rejected", "instance-not-running"]);
}

/** `S -> P`, a parallel fork into `branches`, each entered by its own flow and followed by its own End. */
function forked(branches: readonly Json[], extra: Readonly<{ elements: Json[]; flows: Json[] }> = parts()): Json {
  const idOf = (element: Json): string => ((Object.values(element)[0] as Json)["header"] as Json)["id"] as string;
  const ids = branches.map(idOf);
  return {
    ...base(),
    elements: [start("S"), gateway("P", "parallel"), ...branches, ...ids.map((id) => end(`${id}End`)), ...extra.elements],
    flows: [flow("p", "S", "P"), ...ids.flatMap((id) => [flow(`in${id}`, "P", id), flow(`out${id}`, id, `${id}End`)]), ...extra.flows],
  };
}

test("a cancellation removes healthy waits of every kind", () => {
  const never = { condition: { payload: { ...((condition()["condition"] as Json)["payload"] as Json), condition: simpleBoolean(false) } } };
  const waits = [activity("A", userWork()), activity("B", serviceWork()), catchEvent("C", duration("PT5S")), catchEvent("D", message()),
    catchEvent("F", signal()), catchEvent("G", never)];
  const ids = ["A", "B", "C", "D", "F", "G"];
  cancels(forked(waits), [], ids, ids);
});

test("a cancellation needs no open wait: an instance holding only a parked join ends too", () => {
  const json = {
    ...base(),
    elements: [start("S"), gateway("X", { exclusive: { candidates: ["xa"], default: "xb" } }), gateway("J", "parallel"), end("E")],
    flows: [flow("sx", "S", "X"), flow("xa", "X", "J", simpleBoolean(false)), flow("xb", "X", "J"), flow("je", "J", "E")],
  };
  const program = programOf(json);
  const parked = run(program, [begin]);
  assert.deepEqual([parked.status, waiting(parked)], ["running", []]);
  const after = run(program, [begin, cancel()]);
  assert.deepEqual([after.status, valuesOf(after.occurrences), begun(after)], ["cancelled", [], []]);
});

/** `S -> T -> Done -> E`: the Transaction `T` runs `TS -> W1 -> W2 -> W3 -> TC`, a Cancel End; `B` catches its Cancel. */
const transaction = (): Json => chain(
  [scope("T", { transaction: { payload: { method: "compensate" } } }, {}, { boundaries: [boundary("B", "cancel")] }), userTask("Done")],
  "none", parts({
    elements: [start("TS", null, [], "T"), userTask("W1", "H1", "T"), userTask("W2", "H2", "T"), userTask("W3", null, "T"), end("TC", "cancel", "T"),
      handlerTask("H1", "T"), handlerTask("H2", "T"), userTask("Cancelled")],
    flows: [flow("t0", "TS", "W1"), flow("t1", "W1", "W2"), flow("t2", "W2", "W3"), flow("t3", "W3", "TC"), flow("b0", "B", "Cancelled")],
  }));

test("a cancellation ends an open Transaction without rolling back its completed work", () => {
  cancels(transaction(), [complete("W1"), complete("W2")], ["W3"], ["T", "W3"]);
});

test("a cancellation ends a compensation under way, and the handlers still to come never start", () => {
  const program = programOf(transaction());
  const rolling = run(program, [begin, complete("W1"), complete("W2"), complete("W3")]);
  assert.deepEqual(waiting(rolling), ["H2"]);
  const after = run(program, [begin, complete("W1"), complete("W2"), complete("W3"), cancel()]);
  assert.deepEqual([after.status, waiting(after), begun(after)], ["cancelled", [], []]);
  assert.ok(ended(after).includes("H2 cancelled") && !ended(after).some((fact) => fact.startsWith("H1")), ended(after).join());
});

test("a cancellation compensates nothing the root remembers, beside a compensation throw it never reaches", () => {
  cancels(chain([userTask("W", "H"), userTask("N"), throwing("X", compensateAll)], "none", parts({ elements: [handlerTask("H")], flows: [] })),
    [complete("W")], ["N"], ["N"]);
});

const items: Json = { ...begin, variables: [{ name: "items", value: { kind: "list", value: ["a", "b", "c"].map((value) => ({ kind: "string", value })) } }] };
const looping = (mode: string): Json => task(activity("T", userWork(), { multiInstance: loop({ mode }) }))(base());

test("a cancellation removes a Multi-Instance body with every instance, and starts no further one", () => {
  const first = complete("T", 1, "I", [{ name: "result", value: { kind: "string", value: "done" } }]);
  cancels(looping("parallel"), [first], ["T", "T"], ["T", "T", "T"], items);
  cancels(looping("sequential"), [first], ["T"], ["T", "T"], items);
});

test("a cancellation removes an Activity that waits as a job", () => {
  const program = programOf(task(activity("T", userWork(), { asyncBefore: true }))(base()));
  const after = run(program, [begin, cancel()]);
  assert.deepEqual([after.status, waiting(after), valuesOf(after.occurrences), begun(after)], ["cancelled", [], [], []]);
});

test("a cancellation removes a running Event Sub-Process with its scope", () => {
  const json = append(withFlows({ ...task(activity("T", userWork()))(base()) }, flow("h1", "HS", "U"), flow("h2", "U", "HE")),
    scope("H", eventSubProcess(signal(), false)), start("HS", signal(), [], "H"), activity("U", userWork(), {}, "H"), end("HE", "none", "H"));
  const program = programOf(withOptions(json, { signalDelivery: "occurrenceTargeted" }));
  const armed = run(program, [begin]);
  const item = valuesOf(armed.openItems).find((entry) => entry.element !== "T");
  assert.ok(item !== undefined, "the Event Sub-Process has no start wait");
  const caught = { kind: "deliver", occurrence: { processInstanceId: "I", elementId: item.element, activation: 1 }, trigger: { kind: "signal", signalRef: { id: "Sig" } } };
  const running = run(program, [begin, caught]);
  assert.ok(waiting(running).includes("U"), waiting(running).join());
  const after = run(program, [begin, caught, cancel()]);
  assert.deepEqual([after.status, waiting(after), valuesOf(after.scopes).length], ["cancelled", [], 1]);
  assert.ok(ended(after).includes("U cancelled") && ended(after).includes("T cancelled"), ended(after).join());
});

const called = "call:1:I:1:T:1";
/** `S -> T -> E`, where `T` calls `Called`, `CS -> CW -> CE`. */
const calling = (): Json => {
  const caller = append(task(activity("T", callWork()))(base()), start("CS"), activity("CW", userWork()), end("CE"));
  return withFlows({ ...caller, processes: [{ definition: definitionRef("Called"), children: ["CS", "CW", "CE"], variables: [], executable: true,
    declarations: [], priorities: { job: null, task: null }, listeners: [] }] }, flow("c1", "CS", "CW"), flow("c2", "CW", "CE"));
};

test("a cancellation of the root ends its called instances with it, each under its own identity", () => {
  cancels(calling(), [], ["CW"], ["CW", "T"]);
  const after = run(programOf(calling()), [begin, cancel()]);
  assert.deepEqual(after.journal.flatMap((transition) => transition.ended.map(([key]) => [key.element, key.processInstanceId])).sort(),
    [["CW", called], ["T", "I"]]);
});

test("a called instance is refused as the target and never exchanged for its root", () => {
  const program = programOf(calling());
  const before = run(program, [begin]);
  assert.deepEqual(failureOf(apply(program, before, cancel({ processInstanceId: called }))), ["unsupported", "cancel-instance-called"]);
  const over = run(program, [begin, complete("CW", 1, called)]);
  assert.deepEqual(failureOf(apply(program, over, cancel({ processInstanceId: called }))), ["rejected", "instance-not-running"]);
});

test("an identity no standing instance has is rejected", () => {
  const program = programOf(calling());
  const before = run(program, [begin]);
  for (const processInstanceId of ["J", "", "call:1:I:1:T:2"]) {
    assert.deepEqual(failureOf(apply(program, before, cancel({ processInstanceId }))), ["rejected", "unknown-process-instance"]);
  }
  assert.deepEqual(failureOf(apply(program, null, cancel())), ["rejected", "instance-not-started"]);
});

test("a cancellation needs no incident and no profile that selects an incident's cancellation", () => {
  const program = programOf(withOptions(task(activity("T", serviceWork()))(base()), { technicalFailure: "incident", incidentProcessCancellation: false }));
  const fail = { kind: "effectResult", occurrence: { processInstanceId: "I", elementId: "T", activation: 1 }, outcome: { kind: "technicalFailure" } };
  const after = run(program, [begin, fail, fail, fail, cancel()]);
  assert.deepEqual([after.status, waiting(after), ended(after)], ["cancelled", [], ["T cancelled"]]);
});

test("a cancellation advances the clock to its own time and never backward", () => {
  const program = programOf(task(activity("T", userWork()))(base()));
  assert.equal(run(program, [begin, cancel({ at: 700 })]).logicalTimeMs, 700);
  const later = run(program, [{ ...begin, at: 900 }]);
  assert.deepEqual(failureOf(apply(program, later, cancel({ at: 700 }))), ["rejected", "logical-time-backward"]);
});
