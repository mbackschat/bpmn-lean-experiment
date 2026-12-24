/**
 * R-69's begin pipeline through the population path: a begin opens what its entry created (an Activity's boundaries, an
 * Event-Based Gateway's arms, the Event Sub-Process starts of the scope occurrence it entered or, for an instance's
 * start, of the instance's root), evaluates their Conditionals once, and runs the behaviour only while no firing of that
 * evaluation interrupts the occurrence (CIB-INT-0098: `PvmAtomicOperationActivityExecute.java:39-61`). The cases are
 * the classes CIB-INT-0098's retained answers separate (`scenarios/open-rows/begin-entry/`,
 * `scenarios/open-rows/plain-task-boundaries/`), stated here on minimal models; where the journal is the answer, the start
 * runs through `step`.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  activity, base, boundary, callWork, catchEvent, definitionRef, duration, end, eventBased, eventSubProcess, flow, gateway, juel, loop, mapping,
  scope, start, userWork, variable, wired, withOptions,
} from "./admission-refusal-support.ts";
import { decodeProgram, step, stimulusFromJson, valuesOf } from "./lean-paired.ts";
import { model, populator, type Json } from "./population-support.ts";

const populate = populator("begin-pipeline");
const conditional = { evaluator: "juel", conditionalRetrigger: "eachWrite", abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed", submission: "installsVariables" };

/** `${name}`, offered only writes of `name`. */
const holds = (name: string): Json => ({
  condition: { payload: { condition: juel({ identifier: { name } }), variableName: name, variableEvents: [] } },
});
const bool = (value: boolean): Json => ({ kind: "boolean", value });
const int = (value: number): Json => ({ kind: "integer", value });
/** A start of `I` with `variables`, given in name order as the codec requires. */
const startStimulus = (variables: readonly (readonly [string, Json])[]): Json =>
  ({ kind: "start", commandId: "start", instanceId: "I", variables: variables.map(([name, value]) => ({ name, value })) });
const started = (variables: readonly (readonly [string, Json])[]): Json => ({
  kind: "instance", definitionRef: "d1", instanceId: "I",
  stimulus: startStimulus(variables),
});
const completed = (element: string, activation: number, values: readonly (readonly [string, Json])[] = []): Json => ({
  kind: "instance", definitionRef: "d1", instanceId: "I",
  stimulus: {
    kind: "command", commandId: `complete-${element}-${String(activation)}`, occurrence: { processInstanceId: "I", elementId: element, activation },
    action: { kind: "completeUserTask", values: values.map(([name, value]) => ({ name, value })) },
  },
});
/** The open waits of the one instance, as element and activation. */
const waits = (result: Json): Array<[unknown, unknown]> => {
  const [state] = result.processStates as Json[];
  assert.ok(state !== undefined, JSON.stringify(result));
  return (state.openWaits as Json[]).map((wait) => [(wait.id as Json).elementId, (wait.id as Json).activation]);
};
const withVariables = (program: Json, variables: readonly string[]): Json => ({ ...program, variables });
/** How each occurrence the start of `program` with `variables` journals ended, by element, and the elements it started. */
const startJournal = (program: Json, variables: readonly (readonly [string, Json])[]) => {
  const decoded = decodeProgram(program);
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  const input = stimulusFromJson(startStimulus(variables));
  assert.ok(input.ok, input.ok ? "" : input.refusal);
  const outcome = step(decoded.value, null, input.value[1]);
  assert.ok(outcome.ok, JSON.stringify(outcome));
  const journal = outcome.value.journal;
  return {
    started: journal.flatMap((transition) => transition.started.map((entry) => entry.occurrence.element)),
    ended: new Map(journal.flatMap((transition) => transition.ended.map(([occurrence, terminal]) => [occurrence.element, terminal] as const))),
  };
};

/** The interrupting Conditional boundary `Hit` (`${hit}`) to the User Task `Early`, beside `T`'s normal flow to `After`. */
const hitRoute = (host: string): [Json[], Json[]] => [
  [activity("Early", userWork()), end("EEarly")],
  [flow("hit", "Hit", "Early"), flow("ee", "Early", "EEarly")],
];
const hitBoundary = boundary("Hit", holds("hit"), { outgoing: ["hit"] });

const plainTask = (env: Json, options: Json = {}): Json => {
  const [elements, flows] = hitRoute("T");
  return withVariables(model("Plain", [start("S"), activity("T", "none", env), activity("After", userWork()), end("E"), ...elements],
    [flow("s", "S", "T"), flow("t", "T", "After"), flow("a", "After", "E"), ...flows], { ...conditional, ...options }), ["hit"]);
};

test("a plain Task whose interrupting Conditional boundary holds as it begins skips its behaviour and takes the boundary", () => {
  const result = populate([plainTask({ boundaries: [hitBoundary] })], [started([["hit", bool(true)]])]);
  assert.deepEqual(waits(result), [["Early", 1]]);
});

test("a malformed Timer on a plain Task rolls back the begin that opens it", () => {
  const broken = boundary("Late", duration("soon"), { outgoing: ["late"] });
  const program = withVariables(model("Plain", [start("S"), activity("T", "none", { boundaries: [broken] }), activity("After", userWork()),
    end("E"), activity("Slow", userWork()), end("ESlow")],
  [flow("s", "S", "T"), flow("t", "T", "After"), flow("a", "After", "E"), flow("late", "Late", "Slow"), flow("sl", "Slow", "ESlow")],
  { ...conditional, malformedTimer: "rollsBackArming" }), []);
  const result = populate([program], [started([])]);
  assert.deepEqual(result.inputFailures, [{ commandId: "start", outcome: "rolledBack", code: "timer-duration" }]);
});

test("a begin opens everything before it evaluates anything: a later malformed Timer is the failure, not an earlier condition", () => {
  // CIB creates every Timer of the scope (`ExecutionEntity.java:417-425`) before its first evaluation: an Activity's
  // (`PvmAtomicOperationActivityExecute.java:42-61`), a gateway's (`EventBasedGatewayActivityBehavior.java:31-46`) or an
  // instance's (`PvmAtomicOperationProcessStart.java:62-77`).
  const options = { ...conditional, malformedTimer: "rollsBackArming" };
  const routes = ["Bad", "Late"].map((id): [Json[], Json[]] =>
    [[activity(`${id}U`, userWork()), end(`${id}E`)], [flow(`${id}1`, id, `${id}U`), flow(`${id}2`, `${id}U`, `${id}E`)]]);
  const [elements, flows] = [routes.flatMap(([found]) => found), routes.flatMap(([, found]) => found)];
  const bounded = withVariables(model("Bounded", [start("S"), activity("T", userWork(), {
    boundaries: [boundary("Bad", holds("n"), { outgoing: ["Bad1"] }), boundary("Late", duration("soon"), { outgoing: ["Late1"] })],
  }), end("E"), ...elements], [flow("s", "S", "T"), flow("t", "T", "E"), ...flows], options), ["n"]);
  const armed = withVariables(model("Armed", [start("S"), gateway("G", eventBased()), catchEvent("Bad", holds("n")), catchEvent("Late", duration("soon")),
    ...elements], [flow("s", "S", "G"), flow("g1", "G", "Bad"), flow("g2", "G", "Late"), ...flows], options), ["n"]);
  const started_ = (id: string, trigger: Json): Json[] =>
    [scope(id, eventSubProcess(trigger, true)), start(`${id}S`, trigger, [], id), end(`${id}E`, "none", id)];
  const rooted = withVariables(model("Rooted", [start("S"), activity("T", userWork()), end("E"), ...started_("Bad", holds("n")), ...started_("Late", duration("soon"))],
    [flow("s", "S", "T"), flow("t", "T", "E"), flow("Bad1", "BadS", "BadE"), flow("Late1", "LateS", "LateE")], options), ["n"]);
  for (const program of [bounded, armed, rooted]) {
    assert.deepEqual(populate([program], [started([["n", int(1)]])]).inputFailures,
      [{ commandId: "start", outcome: "rolledBack", code: "timer-duration" }]);
  }
});

test("a root whose interrupting Conditional Event Sub-Process start holds at instance start never reaches its start Event", () => {
  const program = withVariables(model("Rooted", [start("S"), activity("T", userWork()), end("E"),
    scope("H", eventSubProcess(holds("hit"), true)), start("HS", holds("hit"), [], "H"), activity("HU", userWork(), {}, "H"), end("HE", "none", "H")],
  [flow("s", "S", "T"), flow("t", "T", "E"), flow("h1", "HS", "HU"), flow("h2", "HU", "HE")], conditional), ["hit"]);
  assert.deepEqual(waits(populate([program], [started([["hit", bool(true)]])])), [["HU", 1]]);
  const { started: opened, ended } = startJournal(program, [["hit", bool(true)]]);
  // The root's first evaluation precedes the start Event's begin, as CIB dispatches the delayed variable events before
  // it starts the start activity (`PvmAtomicOperationProcessStart.java:67`, `:75`): the start Event is never begun.
  assert.deepEqual([opened.includes("S"), ended.get("S")], [false, undefined]);
  assert.ok(!opened.includes("T"), opened.join());
});

/** `Each` loops `${n}` times over a User Task, with `Hit` and, when `timed`, the interrupting Timer boundary `Expire`. */
const looped = (options: Json = {}, timed = false): Json => {
  const [elements, flows] = hitRoute("Each");
  const expire = boundary("Expire", duration("PT1H"), { outgoing: ["expire"] });
  const each = activity("Each", userWork(), {
    multiInstance: loop({ count: { cardinality: { count: variable("n") } }, inputDataItem: null, outputDataItem: null }),
    boundaries: timed ? [hitBoundary, expire] : [hitBoundary],
  });
  return withVariables(model("Looped", [start("S"), each, activity("After", userWork()), ...(timed ? [] : [end("E")]), activity("Late", userWork()), end("ELate"),
    ...elements],
  [flow("s", "S", "Each"), flow("t", "Each", "After"), flow("a", "After", timed ? "Each" : "E"), flow("expire", "Expire", "Late"),
    flow("l", "Late", "ELate"), ...flows],
  {
    ...conditional, multiInstanceBinding: "loopReferences", multiInstanceCounters: "cibLocals", multiInstanceInputFailure: "rollback",
    multiInstanceCount: "javaInt", branchSchedule: "declarationDepthFirst", ...options,
  }), ["n", "hit"]);
};

test("a zero-instance body whose interrupting Conditional boundary holds as it begins takes the boundary, not its outgoing flow", () => {
  const result = populate([looped()], [started([["hit", bool(true)], ["n", int(0)]])]);
  assert.deepEqual(waits(result), [["Early", 1]]);
});

test("a body's count is read in its behaviour, so a Conditional that interrupts first commits though the count is missing", () => {
  const result = populate([looped()], [started([["hit", bool(true)]])]);
  assert.deepEqual(waits(result), [["Early", 1]]);
});

test("a body entered with zero instances opens its boundaries, so the next entry's Timer is the second activation", () => {
  const result = populate([looped({}, true)], [started([["hit", bool(false)], ["n", int(0)]]), completed("After", 1, [["n", int(1)]])]);
  assert.deepEqual(waits(result).filter(([element]) => element === "Expire"), [["Expire", 2]]);
});

test("every begin opens its own subscriptions, so no closure journals an arming signal", () => {
  const timed = boundary("Late", duration("PT1H"), { outgoing: ["late"] });
  const program = withVariables(model("Forked", [start("S"), gateway("P", "parallel", { outgoing: ["p1", "p2"] }), gateway("G", eventBased()),
    catchEvent("C1", holds("a")), catchEvent("C2", holds("b")), end("E1"), end("E2"), activity("W", userWork(), { boundaries: [timed] }),
    end("EW"), activity("Slow", userWork()), end("ES"), end("E")],
  [flow("s", "S", "P"), flow("p1", "P", "G"), flow("p2", "P", "W"), flow("g1", "G", "C1"), flow("g2", "G", "C2"), flow("c1", "C1", "E1"),
    flow("c2", "C2", "E2"), flow("w", "W", "EW"), flow("late", "Late", "Slow"), flow("sl", "Slow", "ES")], conditional), ["a", "b"]);
  const decoded = decodeProgram(program);
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  const input = stimulusFromJson(startStimulus([]));
  assert.ok(input.ok, input.ok ? "" : input.refusal);
  const outcome = step(decoded.value, null, input.value[1]);
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.deepEqual(valuesOf(outcome.value.openItems).map((item) => item.element).sort(), ["C1", "C2", "Late", "W"]);
  const signals = outcome.value.journal.flatMap((transition) => transition.cause.tag === "signal" ? [transition.cause.name] : []);
  assert.deepEqual(signals.filter((name) => name.startsWith("arm")), []);
});

/**
 * The Call `C`, its input a Data Association from `missing`, beside the User Task `W` that writes `missing`; `C`'s
 * Conditional boundary `Hit` (`${hit}`), interrupting or not, leads to `Early`. `Called` waits in `CU`.
 */
const heldCall = (interrupting: boolean): Json => {
  const call = activity("C", callWork({
    inputs: [mapping("x", variable("missing"), "dataAssociation")], outputs: [mapping("y", variable("x"), "dataAssociation")],
  }), { boundaries: [boundary("Hit", holds("hit"), { outgoing: ["hit"], interrupting })] });
  const shaped = wired(withOptions({
    ...base(),
    elements: [start("S"), gateway("P", "parallel", { outgoing: ["p1", "p2"] }), call, end("E"), activity("Early", userWork()), end("EE"),
      activity("W", userWork()), end("EW"), start("CS"), activity("CU", userWork()), end("CE")],
    flows: [flow("s", "S", "P"), flow("p1", "P", "C"), flow("p2", "P", "W"), flow("c", "C", "E"), flow("hit", "Hit", "Early"),
      flow("ee", "Early", "EE"), flow("w", "W", "EW"), flow("cs", "CS", "CU"), flow("cu", "CU", "CE")],
    processes: [{ definition: definitionRef("Called"), children: ["CS", "CU", "CE"], variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }],
  }, conditional));
  return withVariables({ ...shaped, identity: { ...(shaped.identity as Json), processId: "Held", sourceSha256: "Held-sha" } }, ["hit", "missing"]);
};

for (const interrupting of [true, false]) {
  const kind = interrupting ? "an interrupting" : "a non-interrupting";
  test(`a Call held for its unavailable InputSet opens nothing, so ${kind} Conditional boundary that holds waits for the release`, () => {
    const result = populate([heldCall(interrupting)], [started([["hit", bool(true)]])]);
    assert.deepEqual(waits(result), [["W", 1]]);
    const released = populate([heldCall(interrupting)], [started([["hit", bool(true)]]), completed("W", 1, [["missing", int(1)]])]);
    assert.deepEqual(waits(released).map(([element]) => element).sort(), interrupting ? ["Early"] : ["CU", "Early", "Hit"]);
  });
}

/**
 * The Call `C` passes `hit` to `Called`, whose interrupting Conditional Event Sub-Process `H` (start `HS` on `${hit}`)
 * would end `CU`; `C`'s Conditional boundary `Hit` on the same variable, interrupting or not, leads to `Early`. No
 * ranking is given, so a contest between `Hit` and `HS` would be refused `conditions-simultaneous`. Without `interrupting`,
 * `C` has no boundary.
 */
const callingHandler = (interrupting: boolean | null): Json => {
  const call = activity("C", callWork({ inputs: [mapping("hit", variable("hit"))] }),
    { boundaries: interrupting === null ? [] : [boundary("Hit", holds("hit"), { outgoing: ["hit"], interrupting })] });
  const shaped = wired(withOptions({
    ...base(),
    elements: [start("S"), call, end("E"), activity("Early", userWork()), end("EE"), start("CS"), activity("CU", userWork()), end("CE"),
      scope("H", eventSubProcess(holds("hit"), true)), start("HS", holds("hit"), [], "H"), activity("HU", userWork(), {}, "H"), end("HE", "none", "H")],
    flows: [flow("s", "S", "C"), flow("c", "C", "E"), flow("hit", "Hit", "Early"), flow("ee", "Early", "EE"), flow("cs", "CS", "CU"),
      flow("cu", "CU", "CE"), flow("h1", "HS", "HU"), flow("h2", "HU", "HE")],
    processes: [{ definition: definitionRef("Called"), children: ["CS", "CU", "CE", "H"], variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }],
  }, conditional));
  return withVariables({ ...shaped, identity: { ...(shaped.identity as Json), processId: "Calling", sourceSha256: "Calling-sha" } }, ["hit"]);
};

test("a Call's Conditional boundary and its called root's Conditional start are no contest: an interrupting boundary wins at the begin", () => {
  const result = populate([callingHandler(true)], [started([["hit", bool(true)]])]);
  assert.deepEqual(result.inputFailures, undefined);
  assert.deepEqual(waits(result), [["Early", 1]]);
});

test("a Call's non-interrupting Conditional boundary fires at the begin, and its called root's interrupting start at the called start", () => {
  const result = populate([callingHandler(false)], [started([["hit", bool(true)]])]);
  assert.deepEqual(result.inputFailures, undefined);
  assert.deepEqual(waits(result).map(([element]) => element).sort(), ["Early", "HU", "Hit"]);
});

test("a called root whose interrupting Conditional Event Sub-Process start holds at its start never reaches its start Event", () => {
  const result = populate([callingHandler(null)], [started([["hit", bool(true)]])]);
  assert.deepEqual(result.inputFailures, undefined);
  assert.deepEqual(waits(result).map(([element]) => element).sort(), ["HU"]);
  const { started: opened, ended } = startJournal(callingHandler(null), [["hit", bool(true)]]);
  assert.equal(ended.get("CS"), "cancelled");
  assert.ok(!opened.includes("CU"), opened.join());
});

/** `Each` loops over `items` under the standards profile, with the interrupting Conditional boundary `Hit` (`hit` is `yes`). */
const standardLoop = (): Json => {
  const hit = { condition: { payload: { condition: { simpleBoolean: { body: { stringEquals: { name: "hit", value: "yes" } } } }, variableName: null, variableEvents: [] } } };
  const each = activity("Each", userWork(), { multiInstance: loop(), boundaries: [boundary("Hit", hit, { outgoing: ["hit"] })] });
  return withVariables(model("Looped", [start("S"), each, activity("After", userWork()), end("E"), activity("Early", userWork()), end("EEarly")],
    [flow("s", "S", "Each"), flow("t", "Each", "After"), flow("a", "After", "E"), flow("hit", "Hit", "Early"), flow("ee", "Early", "EEarly")]),
  ["hit", "items"]);
};
const text = (value: string): Json => ({ kind: "string", value });

test("under `hold` a collection that is no list fails in the behaviour, so a Conditional that interrupts first commits", () => {
  const interrupted = populate([standardLoop()], [started([["hit", text("yes")], ["items", text("x")]])]);
  assert.deepEqual(waits(interrupted), [["Early", 1]]);
  const failed = populate([standardLoop()], [started([["hit", text("no")], ["items", text("x")]])]);
  assert.deepEqual(failed.inputFailures, [{ commandId: "start", outcome: "semanticFailure", code: "multi-instance-collection" }]);
});
