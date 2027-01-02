/**
 * PLAN:A5: a held occurrence is released when a write may make its InputSet available (BPMN 2.0.2 §10.4.2: an
 * implementation waits for the sources of its data associations "to become available and then re-evaluate the
 * InputSets"). A micro-step that writes a name the held occurrence's InputSet reads (`releaseReads`), a deletion
 * included, queues its release behind the writer's Conditional firings; the release reads the input then, arms the
 * boundaries then, and journals `activated` when the occurrence leaves Ready, or nothing when its input is still
 * unavailable. An interruption decided in the same batch withdraws the held entry first (R1), so the occurrence is never
 * activated. Each run goes through lean-paired.ts, so the Lean kernel answers it too.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, hostViewJson, rootScope, valuesOf, variablesOf } from "./lean-paired.ts";

import {
  activity, append, base, boundary, callWork, catchEvent, definitionRef, duration, end, errorTrigger, eventSubProcess, flow, gateway, juel, loop, mapping, scope,
  serviceWork, start, taskProperty, userWork, variable, wired, withFlows, withOptions,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";
import { committedState, driveFrom, instance } from "./compensation-support.ts";

const str = (value: string): Json => ({ kind: "string", value });
const reads = (...names: string[]): Json[] => names.map((name) => mapping(`in_${name}`, variable(name), "dataAssociation"));
const key = (elementId: string, activation = 1): Json => ({ processInstanceId: instance, elementId, activation, role: "element" });
const at = (elementId: string, activation = 1): Json => ({ processInstanceId: instance, elementId, activation });

/** Set `values` through the open User Task `element`, written outward to the instance root. */
const write = (element: string, values: [string, Json][]): Json => ({
  kind: "command", occurrence: at(element), action: { kind: "setVariables", values: values.map(([name, value]) => ({ name, value })) },
});
const remove = (element: string, ...names: string[]): Json =>
  ({ kind: "command", occurrence: at(element), action: { kind: "removeVariables", names } });

/**
 * `S -> P`, a Parallel fork whose `p1` enters `held` and whose `p2` enters `writer`, by default the User Task `W`, each
 * branch to its own End.
 */
function forked(held: Json, extra: Json[] = [], extraFlows: Json[] = [], writer = "W"): Json {
  const program = base();
  return wired(withOptions({
    ...program,
    elements: [start("S"), gateway("P", "parallel"), held, activity("W", userWork()), end("E1"), end("E2"), ...extra],
    flows: [flow("f", "S", "P"), flow("p1", "P", idOf(held)), flow("p2", "P", writer), flow("h", idOf(held), "E1"), flow("w", "W", "E2"), ...extraFlows],
  }, rootWrites));
}

/** Writes of names no scope declares land at the instance root. */
const rootWrites = { undeclaredWrite: "atInstanceRoot" };

function idOf(element: Json): string {
  const body = Object.values(element)[0] as { header: { id: string } };
  return body.header.id;
}

/** Start `program` with `variables`, apply `stimuli`, and return the committed state and its published journal. */
function run(program: Json, variables: Json[], ...stimuli: Json[]) {
  const decoded = decodeProgram(program);
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  const state = committedState(driveFrom(program, variables, ...stimuli));
  const journal = (hostViewJson(decoded.value, state) as { journal: Json[] }).journal;
  return { state, journal, open: valuesOf(state.openItems).map((item) => item.element).sort(), held: valuesOf(state.slots.held).length };
}

const activated = (journal: Json[]): Json[] => journal.flatMap((transition) => (transition.activated as Json[] | undefined) ?? []);
const releases = (journal: Json[]): Json[] =>
  journal.filter((transition) => JSON.stringify(transition.cause) === JSON.stringify({ kind: "signal", signal: "release" }));

const heldTask = (...names: string[]): Json => activity("T", userWork(), { inputs: reads(...names) });

test("a write of its source releases a held User Task, which opens and is published activated in the release's step", () => {
  const { open, held, journal } = run(forked(heldTask("missing")), [], write("W", [["missing", str("here")]]));
  assert.deepEqual(open, ["T", "W"]);
  assert.equal(held, 0);
  assert.deepEqual(activated(journal), [key("T")]);
  assert.equal(releases(journal).length, 1);
  assert.deepEqual(releases(journal)[0]?.activated, [key("T")]);
});

test("a write of a name the held occurrence does not read releases nothing", () => {
  const { open, held, journal } = run(forked(heldTask("missing")), [], write("W", [["other", str("here")]]));
  assert.deepEqual(open, ["W"]);
  assert.equal(held, 1);
  assert.deepEqual(releases(journal), []);
});

test("a release whose InputSet is still unavailable journals an empty release and keeps the occurrence held", () => {
  const { open, held, journal } = run(forked(heldTask("a", "b")), [], write("W", [["a", str("here")]]));
  assert.deepEqual(open, ["W"]);
  assert.equal(held, 1);
  const [release] = releases(journal);
  assert.ok(release !== undefined, JSON.stringify(journal));
  assert.deepEqual([release.started, release.ended, release.ready, release.activated], [[], [], undefined, undefined]);
});

test("a deletion of a name the held occurrence reads releases it, an empty release while the name stays unset", () => {
  const { held, journal } = run(forked(heldTask("a", "b")), [{ name: "a", value: str("set") }], remove("W", "a"));
  assert.equal(held, 1);
  assert.equal(releases(journal).length, 1);
  assert.deepEqual(activated(journal), []);
});

test("a held Sub-Process is released by a write of its input's source and enters its children", () => {
  const region = scope("R", "embedded", {}, { inputs: reads("missing") });
  const program = forked(region, [start("RS", null, [], "R"), activity("RT", userWork(), {}, "R"), end("RE", "none", "R")],
    [flow("r1", "RS", "RT"), flow("r2", "RT", "RE")]);
  assert.deepEqual(run(program, []).open, ["W"]);
  const { open, journal } = run(program, [], write("W", [["missing", str("here")]]));
  assert.deepEqual(open, ["RT", "W"]);
  assert.deepEqual(activated(journal), [key("R")]);
});

/** `forked` with the Call `held` of the process `Called`, `CS -> CT -> CE`, which waits in the User Task `CT`. */
function calling(held: Json, extra: Json[] = [], extraFlows: Json[] = [], writer = "W"): Json {
  const program = forked(held, [start("CS"), activity("CT", userWork()), end("CE"), ...extra],
    [flow("c1", "CS", "CT"), flow("c2", "CT", "CE"), ...extraFlows], writer);
  return wired({
    ...program,
    processes: [{ definition: definitionRef("Called"), children: ["CS", "CT", "CE"], variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }],
  });
}

test("a held Call is released by a write of its input's source and starts its called instance", () => {
  const program = calling(activity("T", callWork({ inputs: [mapping("memo", variable("missing"), "dataAssociation")] })));
  assert.deepEqual(run(program, []).open, ["W"]);
  const { open, journal } = run(program, [], write("W", [["missing", str("here")]]));
  assert.deepEqual(open, ["CT", "W"]);
  assert.deepEqual(activated(journal), [key("T")]);
});

test("a held Call's Timer boundary is armed at its release, so it counts from the release", () => {
  const timed = activity("T", callWork({ inputs: [mapping("memo", variable("missing"), "dataAssociation")] }), {
    boundaries: [boundary("D", duration("PT30S"))],
  });
  // The writer's branch waits in the `PT10S` Timer catch `C` before `W`, so the write comes at 10 s.
  const program = calling(timed, [catchEvent("C", duration("PT10S"))], [flow("cw", "C", "W")], "C");
  const fire = { kind: "timerFire", occurrence: at("C"), logicalTimeMs: 10_000 };
  const { state } = run(program, [], fire, write("W", [["missing", str("here")]]));
  const deadlines = valuesOf(state.openItems).flatMap((item) =>
    item.element === "D" ? [(JSON.parse(JSON.stringify(item.kind)) as { detail: { deadlineMs: number } }).detail.deadlineMs] : []);
  assert.deepEqual(deadlines, [40_000]);
});

test("a release whose arrival fails fails the writing input", () => {
  // `T`'s business key reads the Integer `key`, which `CalledBusinessKey.evaluated` refuses once the release begins it.
  const keyed = callWork({ inputs: [mapping("memo", variable("missing"), "dataAssociation")], businessKeys: [variable("key")] });
  const program = withOptions(calling(activity("T", keyed)), { ...rootWrites, calledBusinessKey: "evaluated" });
  const integer = [{ name: "key", value: { kind: "integer", value: 7 } }];
  assert.deepEqual(run(program, integer).open, ["W"]);
  const outcome = driveFrom(program, integer, write("W", [["missing", str("here")]]));
  assert.deepEqual(JSON.parse(JSON.stringify(outcome)), { ok: false, failure: { tag: "rolledBack", code: "call-business-key-type" } });
});

test("W11: an interrupting Conditional boundary fired by the write that would release a held occurrence inside its host wins", () => {
  // `R`, interrupted by the Conditional boundary `C` on `flag`, holds `B`, which reads `flag`; its sibling `RW` writes it.
  const condition = { condition: { payload: { condition: juel({ identifier: { name: "flag" } }), variableName: "flag", variableEvents: [] } } };
  const region = scope("R", "embedded", {}, { boundaries: [boundary("C", condition)] });
  const program = wired(withFlows(append(withOptions({ ...base(), elements: [start("S"), region, end("E")], flows: [flow("f", "S", "R"), flow("e", "R", "E")] }, rootWrites),
    start("RS", null, [], "R"), gateway("RP", "parallel", {}, "R"), activity("B", userWork(), { inputs: reads("flag") }, "R"),
    activity("RW", userWork(), {}, "R"), end("RE1", "none", "R"), end("RE2", "none", "R"), activity("Late", userWork())),
  flow("r0", "RS", "RP"), flow("r1", "RP", "B"), flow("r2", "RP", "RW"), flow("r3", "B", "RE1"), flow("r4", "RW", "RE2"),
  flow("c", "C", "Late"), flow("l", "Late", "E")));
  const { open, held, journal } = run(program, [], write("RW", [["flag", { kind: "boolean", value: true }]]));
  assert.deepEqual(open, ["Late"]);
  assert.equal(held, 0);
  assert.deepEqual(activated(journal), []);
  const ended = journal.flatMap((transition) => transition.ended as Json[]);
  assert.ok(ended.some((fact) => JSON.stringify(fact) === JSON.stringify({ occurrence: key("B"), terminal: "cancelled" })), JSON.stringify(ended));
});

test("W12: an interrupting Error boundary whose catch writes a held occurrence's source withdraws it before its release", () => {
  // `R` runs the Service Task `X` beside `B`, which reads `failMessage`; `X`'s Error `FAIL` is caught by `R`'s boundary
  // `F`, whose catch writes `failMessage` on `R` (`errorCatchVariables: eventScope`).
  const region = scope("R", "embedded", {}, { boundaries: [boundary("F", errorTrigger({ code: "FAIL", messageVariable: "failMessage" }))] });
  const program = wired(withFlows(append(withOptions({ ...base(), elements: [start("S"), region, end("E")], flows: [flow("f", "S", "R"), flow("e", "R", "E")] },
    { ...rootWrites, errorCatchVariables: "eventScope", errorPathOutputs: "mapped" }),
    start("RS", null, [], "R"), gateway("RP", "parallel", {}, "R"), activity("B", userWork(), { inputs: reads("failMessage") }, "R"),
    activity("X", serviceWork(), {}, "R"), end("RE1", "none", "R"), end("RE2", "none", "R"), activity("Late", userWork())),
  flow("r0", "RS", "RP"), flow("r1", "RP", "B"), flow("r2", "RP", "X"), flow("r3", "B", "RE1"), flow("r4", "X", "RE2"),
  flow("x", "F", "Late"), flow("l", "Late", "E")));
  const failure = {
    kind: "effectResult", occurrence: at("X"), outcome: { kind: "businessFailure", code: "FAIL", message: "boom", outputs: [] },
  };
  const { open, held, journal } = run(program, [], failure);
  assert.deepEqual(open, ["Late"]);
  assert.equal(held, 0);
  assert.deepEqual(activated(journal), []);
});

/** The cibseven-2.2.0 profile's option selections (`profiles/cibseven-2.2.0/README.md`), whose branch schedule is CIB's. */
const cibseven = {
  submission: "installsVariables", undeclaredWrite: "atInstanceRoot", errorPathOutputs: "mapped", raisedCallOutputs: "atCalledRoot",
  technicalFailure: "incident", incidentProcessCancellation: true, abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed",
  unhandledError: "endsThrowingPath", rootOutputsRerun: "rollsBack", compensationHandlerFailure: "propagatesFromHandler",
  implicitCompensation: "everySubProcess", errorCatchVariables: "eventScope", multiInstanceBinding: "loopReferences",
  multiInstanceFinalBody: "modeSpecific", multiInstanceOutputs: "none", multiInstanceCounters: "cibLocals",
  multiInstanceInputFailure: "rollback", multiInstanceCount: "javaInt", multiInstanceCollection: "sequentialReread",
  localValues: "activityLocals", outputContext: "activityScope", conditionOrder: "beforeOutputs", evaluator: "juel",
  businessRuleTask: "decisionTable", scriptTask: "javascript", configuredTask: "refused", inclusiveJoinReach: "outgoingOnly",
  branchSchedule: "declarationDepthFirst", conditionalRetrigger: "eachWrite", conditionalStart: "submittedContext",
  calledElementResolution: "cibKey", compensationReferenceScope: "eventSubProcessParent", messageThrowForms: "cibForms",
  malformedTimer: "rollsBackArming", messageNames: "addresses", messageCorrelation: "apiCriteria", deliveryVariables: "installs",
  scopeStart: "required", signalNames: "addresses", signalPayload: "variables", signalDelivery: "occurrenceTargeted",
  transactionMethods: "compatibilityAsCompensate", calledBusinessKey: "evaluated", startForm: "initialMetadata",
  implementationKeys: "opaque", initiator: "installsActor", structuredParameters: "built", taskDescription: "published",
  deploymentErrors: "cibDeployment", soleConditionalOutflow: "evaluated", eventOutflow: "endsPath", levelEnd: "implicit",
  linkCatchInflow: "passesOn", gatewayFlows: "passThrough",
};
const underCib = (program: Json): Json => wired(withOptions(program, cibseven));

test("cibseven: a write of its source releases a held User Task, Call and Sub-Process under CIB's schedule", () => {
  const region = scope("R", "embedded", {}, { inputs: reads("missing") });
  const task = underCib(forked(heldTask("missing")));
  const sub = underCib(forked(region, [start("RS", null, [], "R"), activity("RT", userWork(), {}, "R"), end("RE", "none", "R")],
    [flow("r1", "RS", "RT"), flow("r2", "RT", "RE")]));
  const call = underCib(calling(activity("T", callWork({ inputs: [mapping("memo", variable("missing"), "dataAssociation")] }))));
  for (const [program, element, opened] of [[task, "T", ["T", "W"]], [sub, "R", ["RT", "W"]], [call, "T", ["CT", "W"]]] as const) {
    assert.deepEqual(run(program, []).held, 1, element);
    const { open, held, journal } = run(program, [], write("W", [["missing", str("here")]]));
    assert.deepEqual(open, opened, element);
    assert.equal(held, 0, element);
    assert.deepEqual(activated(journal), [key(element)], element);
  }
});

test("cibseven: one write's Conditional firing runs before the release it queues behind it", () => {
  // `P` forks into the held `T`, which reads `x`, the writer `W`, and the Conditional catch `C` on `flag` before the User
  // Task `CT`; one command writes `x` and `flag`.
  const flag = { condition: { payload: { condition: juel({ identifier: { name: "flag" } }), variableName: null, variableEvents: [] } } };
  const program = underCib(forked(heldTask("x"), [catchEvent("C", flag), activity("CT", userWork()), end("E3")],
    [flow("p3", "P", "C"), flow("c", "C", "CT"), flow("ct", "CT", "E3")]));
  const { open, journal } = run(program, [], write("W", [["flag", { kind: "boolean", value: true }], ["x", str("here")]]));
  assert.deepEqual(open, ["CT", "T", "W"]);
  const firing = journal.findIndex((transition) => ((transition.ended as Json[] | undefined) ?? [])
    .some((fact) => JSON.stringify(fact).includes("\"elementId\":\"C\"")));
  const release = journal.findIndex((transition) => ((transition.activated as Json[] | undefined) ?? []).length > 0);
  assert.ok(firing >= 0 && release >= 0, JSON.stringify(journal));
  assert.ok(firing < release, `firing ${firing}, release ${release}`);
});

test("a held Transaction is released by a write of its input's source and enters its children", () => {
  const region = scope("R", { transaction: { payload: { method: "compensate" } } }, {}, { inputs: reads("missing") });
  const program = forked(region, [start("RS", null, [], "R"), activity("RT", userWork(), {}, "R"), end("RE", "none", "R")],
    [flow("r1", "RS", "RT"), flow("r2", "RT", "RE")]);
  assert.equal(run(program, []).held, 1);
  const { open, held, journal } = run(program, [], write("W", [["missing", str("here")]]));
  assert.deepEqual(open, ["RT", "W"]);
  assert.equal(held, 0);
  assert.deepEqual(activated(journal), [key("R")]);
});

test("PLAN:A5b: a held Multi-Instance body stays held after a write of its collection, with no release", () => {
  const body = scope("B", "embedded", {}, { multiInstance: loop({ outputDataItem: null }) });
  const program = forked(body, [start("BS", null, [], "B"), end("BE", "none", "B")], [flow("bs", "BS", "BE")]);
  assert.equal(run(program, []).held, 1);
  const { open, held, journal } = run(program, [], write("W", [["items", { kind: "list", value: [str("a")] }]]));
  assert.deepEqual(open, ["W"]);
  assert.equal(held, 1);
  assert.deepEqual(releases(journal), []);
  assert.deepEqual(activated(journal), []);
});

test("R-24: a Conditional Event Sub-Process entered with an unavailable input source is held, and a write of its source releases it", () => {
  // The root's non-interrupting Conditional Event Sub-Process `K` on `go` reads the unset `missing` as it begins; its
  // firing reserves no start, so the hold cancels nothing (`held-event-subprocess.test.ts` covers a Message start's).
  const go = { condition: { payload: { condition: juel({ identifier: { name: "go" } }), variableName: null, variableEvents: [] } } };
  const program = wired(withOptions({
    ...base(),
    elements: [start("S"), activity("W", userWork()), end("E"),
      scope("K", eventSubProcess(go, false), {}, { inputs: reads("missing") }),
      start("KS", go, [], "K"), end("KE", "none", "K")],
    flows: [flow("f", "S", "W"), flow("w", "W", "E"), flow("k", "KS", "KE")],
  }, { ...rootWrites, evaluator: "juel" }));
  const triggered = run(program, [], write("W", [["go", { kind: "boolean", value: true }]]));
  assert.equal(triggered.held, 1);
  assert.deepEqual(activated(triggered.journal), []);
  const released = run(program, [], write("W", [["go", { kind: "boolean", value: true }]]), write("W", [["missing", str("here")]]));
  assert.equal(released.held, 0);
  assert.deepEqual(activated(released.journal), [key("K")]);
});

test("a Call's return with an unavailable output source fails the instance as a semantic failure", () => {
  // `T`'s Data Output Association reads `absent`, which the called instance never sets.
  const program = calling(activity("T", callWork({ inputs: [], outputs: [mapping("result", variable("absent"), "dataAssociation")] })));
  const decoded = decodeProgram(program);
  assert.ok(decoded.ok);
  const waits = (hostViewJson(decoded.value, run(program, []).state) as { openWaits: Array<{ id: Json; userTask: Json | null }> }).openWaits;
  const called = waits.find((wait) => (wait.id as { elementId: string }).elementId === "CT");
  assert.ok(called !== undefined, JSON.stringify(waits));
  const outcome = driveFrom(program, [], { kind: "command", occurrence: called.id, action: { kind: "completeUserTask", values: [] } });
  assert.deepEqual(JSON.parse(JSON.stringify(outcome)), { ok: false, failure: { tag: "semanticFailure", cause: "model", code: "mapping-source-unavailable" } });
});

/**
 * R-51: a held User Task's entry wrote no property (`work-user-task-properties.test.ts`), so its release, which begins it
 * again, writes each, reading the state the release finds: `W` writes `late` with the name that releases `T`, and `T`'s
 * property copies it.
 */
test("a held User Task writes its property at its release, from the state the release finds", () => {
  const held = activity("T", userWork({ properties: [taskProperty("P", mapping("copy", variable("late")))] }), { inputs: reads("missing") });
  const { open, held: stillHeld, state } = run(forked(held), [], write("W", [["late", str("now")], ["missing", str("here")]]));
  assert.deepEqual(open, ["T", "W"]);
  assert.equal(stillHeld, 0);
  assert.deepEqual(new Map(variablesOf(state.variables)).get(rootScope),
    [["copy", { tag: "string", value: "now" }], ["late", { tag: "string", value: "now" }], ["missing", { tag: "string", value: "here" }]]);
});
