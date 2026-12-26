/**
 * R-08 and R-09: an intermediate or End Event's `asyncBefore` and `asyncAfter` stand jobs on the Event's own job counter,
 * as an Activity's do (`Element.jobBefore`, `Element.jobAfter`): CIB creates an Event's jobs at the same operations,
 * `TRANSITION_CREATE_SCOPE` before (`PvmAtomicOperationTransitionCreateScope.java:28-31`), one per transition at
 * `TRANSITION_NOTIFY_LISTENER_TAKE` after (`PvmAtomicOperationTransitionNotifyListenerTake.java:27-28`), and an End's
 * deferred `ACTIVITY_END` (`PvmAtomicOperationActivityEnd.java:42`), its `finish` job. While a catch's `asyncBefore` job
 * waits nothing is subscribed, so a Timer's due time comes from the job's run. Each run goes through lean-paired.ts, so
 * the Lean kernel answers it too.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { readFileSync } from "node:fs";

import { decodeProgram, definitionCapabilities, runScenario, valuesOf } from "./lean-paired.ts";
import type { Outcome } from "@bpmn-lean/kernel";

import {
  activity, base, catchEvent, duration, end, flow, scope, start, throwing, userWork, wired, withEventEnvelope,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";
import { committedState, complete, driveFrom, instance } from "./compensation-support.ts";

const job = (elementId: string, activation = 1): Json => ({ processInstanceId: instance, elementId, activation, role: "job" });
/** Runs the job of `elementId`'s `activation`, due at 0 as CIB creates it, the clock at `at`. */
const fire = (elementId: string, activation = 1, at = 0): Json =>
  ({ kind: "timerFire", logicalTimeMs: 0, at, occurrence: job(elementId, activation) });
const fireTimer = (elementId: string, logicalTimeMs: number): Json =>
  ({ kind: "timerFire", logicalTimeMs, occurrence: { processInstanceId: instance, elementId, activation: 1 } });

function observed(outcome: Outcome) {
  const state = committedState(outcome);
  const waits = valuesOf(state.openItems).map((item) => `${item.element}:${item.kind.tag}`).sort();
  return { waits, status: state.status };
}

const scenario = JSON.parse(readFileSync(
  new URL("../../../scenarios/exclusive-gateway-simple-boolean/scenario.json", import.meta.url), "utf8")) as Json;

/** The open waits' details the scenario runner publishes once `stimuli` ran against `program`. */
function published(program: Json, stimuli: Json[]): Json[] {
  const steps = [{ kind: "start", instanceId: instance, variables: [] }, ...stimuli].map((raw, index) => ({ commandId: `c${index}`, ...raw }));
  const trace = (runScenario(program, { ...scenario, stimuli: steps }) as { trace: Json[] }).trace;
  const waits = (trace.findLast((entry) => entry["kind"] === "state")?.["openWaits"] as Json[] | undefined) ?? [];
  return waits.map((wait) => wait["detail"] as Json);
}

const program = (elements: Json[], flows: Json[]): Json => {
  const decoded = wired({ ...base(), elements, flows });
  assert.ok(decodeProgram(decoded).ok);
  return decoded;
};

/** `S -> X -> {A, B}`, `X` a None throw marked asyncAfter. */
const throwAfter = (): Json => program(
  [start("S"), withEventEnvelope(throwing("X", "none"), { asyncAfter: true }), activity("A", userWork()), activity("B", userWork()),
    end("EA"), end("EB")],
  [flow("f1", "S", "X"), flow("xa", "X", "A"), flow("xb", "X", "B"), flow("ae", "A", "EA"), flow("be", "B", "EB")]);

test("an intermediate throw marked asyncAfter leaves one job per outgoing flow, each run moving a token on its flow", () => {
  const thrown = throwAfter();
  assert.deepEqual(observed(driveFrom(thrown, [])).waits, ["X:job", "X:job"]);
  assert.deepEqual(published(thrown, []).map((detail) => [detail["phase"], detail["flow"]]).sort(),
    [["after", "xa"], ["after", "xb"]]);
  const both = observed(driveFrom(thrown, [], fire("X", 1), fire("X", 2)));
  assert.deepEqual(both.waits, ["A:userTask", "B:userTask"]);
});

/** `S -> C -> E`, `C` a Timer catch (`PT10S`) whose envelope `over` marks. */
const timerCatch = (over: Json): Json => program(
  [start("S"), withEventEnvelope(catchEvent("C", duration("PT10S")), over), end("E")],
  [flow("f1", "S", "C"), flow("f2", "C", "E")]);

test("a catch marked asyncBefore stands its job in place of the arrival, and its Timer stands only in the job's run", () => {
  const marked = timerCatch({ asyncBefore: true });
  assert.deepEqual(observed(driveFrom(marked, [])).waits, ["C:job"]);
  assert.deepEqual(observed(driveFrom(marked, [], fire("C", 1, 4000))).waits, ["C:timer"]);
  // The Timer's due time is the job's run plus its duration, not the arrival's.
  const due = published(marked, [fire("C", 1, 4000)]);
  assert.equal(due.length, 1);
  assert.equal(due[0]!["dueMs"] ?? due[0]!["deadlineMs"], 14000);
});

test("a catch marked with both stands its before job, then its Timer, then its after job, all on the Event's counters", () => {
  const marked = timerCatch({ asyncBefore: true, asyncAfter: true });
  const fired = driveFrom(marked, [], fire("C", 1), fireTimer("C", 10000));
  assert.deepEqual(observed(fired).waits, ["C:job"]);
  assert.deepEqual(published(marked, [fire("C", 1), fireTimer("C", 10000)]).map((detail) => [detail["phase"], detail["flow"]]),
    [["after", "f2"]]);
  // The after job is the job counter's second activation, the before job its first; it is due when created, at 10000.
  const after = { kind: "timerFire", logicalTimeMs: 10000, occurrence: job("C", 2) };
  assert.equal(observed(driveFrom(marked, [], fire("C", 1), fireTimer("C", 10000), after)).status, "completed");
});

test("an End marked asyncBefore stands its job, whose run ends the instance", () => {
  const marked = program([start("S"), withEventEnvelope(end("E"), { asyncBefore: true })], [flow("f1", "S", "E")]);
  const arrived = observed(driveFrom(marked, []));
  assert.deepEqual(arrived.waits, ["E:job"]);
  assert.equal(arrived.status, "running");
  assert.deepEqual(published(marked, []).map((detail) => [detail["phase"], detail["flow"]]), [["before", null]]);
  assert.equal(observed(driveFrom(marked, [], fire("E"))).status, "completed");
});

/** `S -> P -> E`, the Sub-Process `P` holding `PS -> U -> PE`, `PE` a None End marked asyncAfter. */
const endAfterInside = (): Json => program(
  [start("S"), scope("P", "embedded"), start("PS", null, [], "P"), activity("U", userWork(), {}, "P"),
    withEventEnvelope(end("PE", "none", "P"), { asyncAfter: true }), end("E")],
  [flow("f1", "S", "P"), flow("f2", "P", "E"), flow("pf", "PS", "U"), flow("pe", "U", "PE")]);

test("an End marked asyncAfter stands a finish job that keeps its Sub-Process open until its run ends the path", () => {
  const marked = endAfterInside();
  const completed = observed(driveFrom(marked, [], complete("U")));
  assert.deepEqual(completed.waits, ["PE:job"]);
  assert.equal(completed.status, "running");
  assert.deepEqual(published(marked, [complete("U")]).map((detail) => [detail["phase"], detail["flow"]]), [["finish", null]]);
  assert.equal(observed(driveFrom(marked, [], complete("U"), fire("PE"))).status, "completed");
});

test("an Event's marks publish as its own job definitions, as CIB declares them on the Event's activity", () => {
  const decoded = decodeProgram(timerCatch({ asyncBefore: true, asyncAfter: true }));
  assert.ok(decoded.ok);
  assert.deepEqual((definitionCapabilities(decoded.value) as Json)["jobDefinitions"], [
    { elementId: "C", subject: "element", kind: "asyncBefore" },
    { elementId: "C", subject: "element", kind: "asyncAfter" },
    { elementId: "C", subject: "element", kind: "timer" },
  ]);
});
