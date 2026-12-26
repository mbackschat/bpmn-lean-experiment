/**
 * R-36: a boundary's `asyncAfter` and a Gateway's `asyncBefore` and `asyncAfter` stand jobs on the element's own job
 * counter, as an Activity's do: CIB creates a Gateway's before job per arriving execution
 * (`PvmAtomicOperationTransitionCreateScope.java:28-31`) and an element's after jobs one per transition
 * (`PvmAtomicOperationTransitionDestroyScope.java:96-135`), in the flows' order where the element is no scope, which no
 * boundary and no Gateway but the Event-Based one is. A boundary's jobs stand in its host's scope occurrence, the host
 * interrupted first where the boundary interrupts. A join's before job waits at the join, which an Inclusive join reads
 * as a position reaching its empty incoming flows (`InclusiveGatewayActivityBehavior.java:141-143`). Each run goes
 * through lean-paired.ts, so the Lean kernel answers it too.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { readFileSync } from "node:fs";

import { decodeProgram, definitionCapabilities, runScenario, valuesOf } from "./lean-paired.ts";
import type { Outcome } from "@bpmn-lean/kernel";

import { activity, base, boundary, duration, end, eventEnvelope, flow, gateway, simpleBoolean, start, userWork, wired, withEventEnvelope, withOptions } from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";
import { committedState, complete, driveFrom, instance } from "./compensation-support.ts";

const job = (elementId: string, activation = 1): Json => ({ processInstanceId: instance, elementId, activation, role: "job" });
/** Runs the job of `elementId`'s `activation`, due when created, the clock at `logicalTimeMs`. */
const fire = (elementId: string, activation = 1, logicalTimeMs = 0): Json =>
  ({ kind: "timerFire", logicalTimeMs, occurrence: job(elementId, activation) });
/** Fires the Timer boundary `elementId`, due at 1000. */
const fireBoundary = (elementId: string): Json =>
  ({ kind: "timerFire", logicalTimeMs: 1000, occurrence: { processInstanceId: instance, elementId, activation: 1 } });

function observed(outcome: Outcome) {
  const state = committedState(outcome);
  const waits = valuesOf(state.openItems).map((item) => `${item.element}:${item.kind.tag}`).sort();
  return { waits, status: state.status };
}

const scenario = JSON.parse(readFileSync(
  new URL("../../../scenarios/exclusive-gateway-simple-boolean/scenario.json", import.meta.url), "utf8")) as Json;

/** The open waits' job phases and flows the scenario runner publishes once `stimuli` ran against `program`. */
function published(program: Json, stimuli: Json[]): unknown[][] {
  const steps = [{ kind: "start", instanceId: instance, variables: [] }, ...stimuli].map((raw, index) => ({ commandId: `c${index}`, ...raw }));
  const trace = (runScenario(program, { ...scenario, stimuli: steps }) as { trace: Json[] }).trace;
  const waits = (trace.findLast((entry) => entry["kind"] === "state")?.["openWaits"] as Json[] | undefined) ?? [];
  return waits.map((wait) => wait["detail"] as Json).filter((detail) => "phase" in detail)
    .map((detail) => [detail["phase"], detail["flow"] ?? null]);
}

const program = (elements: Json[], flows: Json[], options: Json = {}): Json => {
  const decoded = wired(withOptions({ ...base(), elements, flows }, options));
  assert.ok(decodeProgram(decoded).ok);
  return decoded;
};

/** `S -> U -> E`, `U` a User Task with the Timer boundary `B` (`PT1S`), marked asyncAfter, flowing to each of `ends`. */
const boundaryAfter = (interrupting: boolean, ends: string[], over: Json = {}): Json => program(
  [start("S"), activity("U", userWork(), { boundaries: [boundary("B", duration("PT1S"),
    { interrupting, envelope: eventEnvelope({ asyncAfter: true }) })] }), end("E"), ...ends.map((id) => activity(id, userWork())),
  ...ends.map((id) => end(`${id}E`))],
  [flow("f1", "S", "U"), flow("f2", "U", "E"), ...ends.map((id) => flow(`b${id}`, "B", id)),
    ...ends.map((id) => flow(`${id}e`, id, `${id}E`))], over);

test("an interrupting boundary marked asyncAfter leaves one job per flow, in the flows' order, after its host ends", () => {
  const marked = boundaryAfter(true, ["A", "C"]);
  const fired = driveFrom(marked, [], fireBoundary("B"));
  assert.deepEqual(observed(fired).waits, ["B:job", "B:job"]);
  assert.deepEqual(published(marked, [fireBoundary("B")]), [["after", "bA"], ["after", "bC"]]);
  // The first job, on the boundary's own counter, stands for the first flow.
  assert.deepEqual(observed(driveFrom(marked, [], fireBoundary("B"), fire("B", 1, 1000))).waits, ["A:userTask", "B:job"]);
  assert.deepEqual(observed(driveFrom(marked, [], fireBoundary("B"), fire("B", 1, 1000), fire("B", 2, 1000))).waits,
    ["A:userTask", "C:userTask"]);
});

test("a non-interrupting boundary marked asyncAfter leaves its jobs beside its live host", () => {
  const marked = boundaryAfter(false, ["A"]);
  assert.deepEqual(observed(driveFrom(marked, [], fireBoundary("B"))).waits, ["B:job", "U:userTask"]);
  assert.deepEqual(observed(driveFrom(marked, [], fireBoundary("B"), fire("B", 1, 1000))).waits, ["A:userTask", "U:userTask"]);
});

test("a boundary marked asyncAfter with no outgoing flow stands a finish job whose run ends the path", () => {
  // CIB's reading of an Event no flow leaves (CIB-EXT-0054), which BPMN 2.0.2 §10.5.4 forbids at a boundary.
  const marked = boundaryAfter(true, [], { eventOutflow: "endsPath" });
  const fired = observed(driveFrom(marked, [], fireBoundary("B")));
  assert.deepEqual(fired.waits, ["B:job"]);
  assert.equal(fired.status, "running");
  assert.deepEqual(published(marked, [fireBoundary("B")]), [["finish", null]]);
  assert.equal(observed(driveFrom(marked, [], fireBoundary("B"), fire("B", 1, 1000))).status, "completed");
});

/** `S -> P -> {A, C}`, `P` a Parallel split whose envelope holds `over`. */
const split = (over: Json): Json => program(
  [start("S"), withEventEnvelope(gateway("P", "parallel"), over), activity("A", userWork()), activity("C", userWork()), end("AE"), end("CE")],
  [flow("f1", "S", "P"), flow("pa", "P", "A"), flow("pc", "P", "C"), flow("ae", "A", "AE"), flow("ce", "C", "CE")]);

test("a Parallel split marked asyncBefore stands one job, whose run forks", () => {
  const marked = split({ asyncBefore: true });
  assert.deepEqual(observed(driveFrom(marked, [])).waits, ["P:job"]);
  assert.deepEqual(published(marked, []), [["before", null]]);
  assert.deepEqual(observed(driveFrom(marked, [], fire("P"))).waits, ["A:userTask", "C:userTask"]);
});

test("a Parallel split marked asyncAfter leaves one job per flow, in the flows' order", () => {
  const marked = split({ asyncAfter: true });
  assert.deepEqual(published(marked, []), [["after", "pa"], ["after", "pc"]]);
  assert.deepEqual(observed(driveFrom(marked, [], fire("P", 2))).waits, ["C:userTask", "P:job"]);
});

/** `S -> F -> {J, J} -> E`: a Parallel split `F` whose both flows enter the Inclusive join `J`, marked asyncBefore. */
const joinBefore = (): Json => program(
  [start("S"), gateway("F", "parallel"), withEventEnvelope(gateway("J", { inclusive: { candidates: [], default: null } }),
    { asyncBefore: true }), activity("W", userWork()), end("E")],
  [flow("f1", "S", "F"), flow("fa", "F", "J"), flow("fb", "F", "J"), flow("jw", "J", "W"), flow("we", "W", "E")]);

test("an Inclusive join's before job waiting at the join keeps the join from firing early", () => {
  const marked = joinBefore();
  assert.deepEqual(observed(driveFrom(marked, [])).waits, ["J:job", "J:job"]);
  // The second job still stands at the join, a position that reaches its empty incoming flow, so the first run waits.
  assert.deepEqual(observed(driveFrom(marked, [], fire("J", 1))).waits, ["J:job"]);
  // The second run joins both arrivals into one continuation.
  assert.deepEqual(observed(driveFrom(marked, [], fire("J", 1), fire("J", 2))).waits, ["W:userTask"]);
});

test("a boundary's and a Gateway's marks publish as their own job definitions", () => {
  const decoded = decodeProgram(boundaryAfter(true, ["A"]));
  assert.ok(decoded.ok);
  assert.deepEqual((definitionCapabilities(decoded.value) as Json)["jobDefinitions"], [
    { elementId: "B", subject: "element", kind: "asyncAfter" },
    { elementId: "B", subject: "element", kind: "timer" },
  ]);
  const both = decodeProgram(split({ asyncBefore: true, asyncAfter: true }));
  assert.ok(both.ok);
  assert.deepEqual((definitionCapabilities(both.value) as Json)["jobDefinitions"], [
    { elementId: "P", subject: "element", kind: "asyncBefore" },
    { elementId: "P", subject: "element", kind: "asyncAfter" },
  ]);
});

/**
 * `S -> F -> {X, via}`, `F` a Parallel split; `X` an Exclusive Gateway marked asyncAfter whose candidate `xj` into the
 * Inclusive join `J` is false, so it takes its default `xs` into `Side`; `via` reaches `J` directly, or through the User
 * Task `O` when `other` holds. Review D10's witnesses (`scenarios/open-rows/event-gateway-jobs/after-reach-*`).
 */
const afterReach = (other: boolean): Json => program(
  [start("S"), gateway("F", "parallel"),
    withEventEnvelope(gateway("X", { exclusive: { candidates: ["xj"], default: "xs" } }), { asyncAfter: true }),
    activity("Side", userWork()), end("SE"), ...(other ? [activity("O", userWork())] : []),
    gateway("J", { inclusive: { candidates: [], default: null } }), activity("W", userWork()), end("E")],
  [flow("f1", "S", "F"), flow("fx", "F", "X"), ...(other ? [flow("fo", "F", "O"), flow("oj", "O", "J")] : [flow("fj", "F", "J")]),
    flow("xj", "X", "J", simpleBoolean(false)), flow("xs", "X", "Side"), flow("se", "Side", "SE"),
    flow("jw", "J", "W"), flow("we", "W", "E")]);

test("an after job reaches an Inclusive join only by the flow its element chose, in the command that left it", () => {
  // CIB agrees: within the creating command the job's execution still holds its transition (`canReachActivity`).
  assert.deepEqual(observed(driveFrom(afterReach(false), [])).waits, ["W:userTask", "X:job"]);
});

test("an after job reaches an Inclusive join only by the flow its element chose, in a later command", () => {
  // CIB waits here, reading a reloaded execution from its activity (D10's CIB-DEV candidate).
  assert.deepEqual(observed(driveFrom(afterReach(true), [], complete("O"))).waits, ["W:userTask", "X:job"]);
});
