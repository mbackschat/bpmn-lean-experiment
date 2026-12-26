/**
 * R-03: an `asyncAfter` on an element with no outgoing flow stands one `finish` job (`JobPhase.finish`), CIB's deferred
 * `ACTIVITY_END` (`PvmAtomicOperationActivityEnd.java:41-43`): the completion commits with the job waiting, which keeps the
 * enclosing scope busy, and the job's run ends the path, so the scope's or the instance's implicit end (BPMN 2.0.2
 * §13.3.1, last paragraph; §13.3.4) happens in that run. Each run goes through lean-paired.ts, so the Lean kernel answers
 * it too.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { readFileSync } from "node:fs";

import { decodeProgram, runScenario, valuesOf } from "./lean-paired.ts";
import type { Outcome } from "@bpmn-lean/kernel";

import {
  activity, base, end, flow, gateway, literalValue, mapping, scope, start, userWork, wired, withOptions,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";
import { chain, committedState, compensateAll, complete, driveFrom, handlerTask, instance, parts, userTask } from "./compensation-support.ts";

const job = (elementId: string): Json => ({ processInstanceId: instance, elementId, activation: 1, role: "job" });
const fire = (elementId: string): Json => ({ kind: "timerFire", logicalTimeMs: 0, occurrence: job(elementId) });

function observed(program: Json, outcome: Outcome) {
  const decoded = decodeProgram(program);
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  const state = committedState(outcome);
  const waits = valuesOf(state.openItems).map((item) => `${item.element}:${item.kind.tag}`).sort();
  return { waits, status: state.status };
}

/** The CIB profiles' relation options, under which a level may end without an End Event (`levelEnd`). */
const cib = {
  unhandledError: "endsThrowingPath", rootOutputsRerun: "rollsBack", branchSchedule: "declarationDepthFirst",
  errorPathOutputs: "mapped", undeclaredWrite: "atInstanceRoot", levelEnd: "implicit", abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed",
  conditionOrder: "beforeOutputs",
};

/** `S -> P -> E`, the Sub-Process `P` holding `PS -> R`, `R` a User Task marked `asyncAfter` with no outgoing flow. */
const inside = (): Json => withOptions(wired({
  ...base(),
  elements: [
    start("S"), scope("P", "embedded"), start("PS", null, [], "P"),
    activity("R", userWork(), { asyncAfter: true }, "P"), end("E"),
  ],
  flows: [flow("f1", "S", "P"), flow("f2", "P", "E"), flow("pf", "PS", "R")],
}), cib);

const scenario = JSON.parse(readFileSync(
  new URL("../../../scenarios/exclusive-gateway-simple-boolean/scenario.json", import.meta.url), "utf8")) as Json;

/** The open waits the scenario runner publishes once `stimuli` ran against `program`. */
function publishedWaits(program: Json, stimuli: Json[]): Json[] {
  const steps = [{ kind: "start", instanceId: instance, variables: [] }, ...stimuli].map((raw, index) => ({ commandId: `c${index}`, ...raw }));
  const trace = (runScenario(program, { ...scenario, stimuli: steps }) as { trace: Json[] }).trace;
  return (trace.findLast((entry) => entry["kind"] === "state")?.["openWaits"] as Json[] | undefined) ?? [];
}

test("an asyncAfter Task with no outgoing flow completes and leaves a finish job, which keeps its Sub-Process open", () => {
  const program = inside();
  const { waits, status } = observed(program, driveFrom(program, [], complete("R")));
  assert.deepEqual(waits, ["R:job"]);
  assert.equal(status, "running");
  // CIB's `activity-end` job stores no transition (`PvmAtomicOperationActivityInstanceEnd.java:60`), so none is published.
  assert.deepEqual(publishedWaits(program, [complete("R")]).map((wait) => wait["detail"]),
    [{ kind: "job", phase: "finish", flow: null, dueMs: 0 }]);
});

test("running the finish job ends the path, so the Sub-Process completes and the instance ends", () => {
  const program = inside();
  const { waits, status } = observed(program, driveFrom(program, [], complete("R"), fire("R")));
  assert.deepEqual(waits, []);
  assert.equal(status, "completed");
});

/** `S -> F`, a Parallel Gateway forking to `A`, marked `asyncAfter` with no outgoing flow, and to `B`, with `bEnv`. */
const forked = (bEnv: Json = {}, bOutflow = true, options: Json = {}): Json => withOptions(wired({
  ...base(),
  elements: [
    start("S"), gateway("F", "parallel"), activity("A", userWork(), { asyncAfter: true }),
    activity("B", userWork(), bEnv), ...(bOutflow ? [end("E")] : []),
  ],
  flows: [flow("f1", "S", "F"), flow("fa", "F", "A"), flow("fb", "F", "B"), ...(bOutflow ? [flow("fe", "B", "E")] : [])],
}), options);

test("at the root, a branch's finish job ends only its own path while a sibling still runs", () => {
  const program = forked();
  const { waits, status } = observed(program, driveFrom(program, [], complete("A"), fire("A")));
  assert.deepEqual(waits, ["B:userTask"]);
  assert.equal(status, "running");
});

test("at the root, a finish job waiting on the last path keeps the instance running until its run ends it", () => {
  const program = forked();
  assert.deepEqual(observed(program, driveFrom(program, [], complete("A"), complete("B"))).waits, ["A:job"]);
  assert.equal(observed(program, driveFrom(program, [], complete("A"), complete("B"))).status, "running");
  assert.equal(observed(program, driveFrom(program, [], complete("A"), complete("B"), fire("A"))).status, "completed");
});

test("a root sibling with output parameters ending while the finish job waits is not the last path, so nothing reruns", () => {
  // CIB-LIM-0006 rolls back only an end of the root's last path with outputs; the finish job's execution is concurrent
  // to the sibling's in CIB, as the waiting job item keeps the kernel's root busy.
  const program = forked({ outputs: [mapping("x", literalValue({ kind: "string", value: "1" }))] }, false, cib);
  const ended = driveFrom(program, [], complete("A"), complete("B"));
  assert.ok(ended.ok, JSON.stringify(ended));
  assert.deepEqual(observed(program, ended).waits, ["A:job"]);
  assert.equal(observed(program, driveFrom(program, [], complete("A"), complete("B"), fire("A"))).status, "completed");
});

test("an in-place compensation handler marked asyncAfter completes without a job, as CIB never asks a handler's marks", () => {
  // CIB-LIM-0042: CIB ends a handler inside the compensating execution, so its `asyncAfter` stands no finish job.
  const handler = handlerTask("H");
  const marked = { activity: { ...(handler["activity"] as Json), payload: { ...((handler["activity"] as Json)["payload"] as Json),
    envelope: { ...(((handler["activity"] as Json)["payload"] as Json)["envelope"] as Json), asyncAfter: true } } } };
  const program = chain([userTask("A", "H")], compensateAll, parts({ elements: [marked], flows: [] }),
    { branchSchedule: "declarationDepthFirst" });
  const thrown = driveFrom(program, [], complete("A"));
  assert.deepEqual(observed(program, thrown).waits, ["H:userTask"]);
  const handled = observed(program, driveFrom(program, [], complete("A"), complete("H")));
  assert.deepEqual(handled.waits, []);
  assert.equal(handled.status, "completed");
});
