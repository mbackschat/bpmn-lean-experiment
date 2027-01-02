/**
 * Design D of PLAN:J: an asynchronous continuation at a job-standing position is an open item like a Timer, holding no
 * request; its job input produces fresh work in its own unit. `asyncAfter` on a Manual Task completes the occurrence at
 * completion and leaves a job wait in its scope holding the outgoing flow; firing it moves a fresh token on that flow.
 * `asyncBefore` on a Call reached by a flow leaves a job wait in place of the arrival; firing it begins the Call there,
 * arriving by that flow. Each run goes through lean-paired.ts, so the Lean kernel answers it too.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, hostViewJson, valuesOf } from "./lean-paired.ts";
import type { Outcome } from "@bpmn-lean/kernel";

import {
  activity, append, base, boundary, callWork, definitionRef, duration, end, flow, receiveWork, replace, scope, start, task,
  text, userWork, wired, withFlows,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";
import { chain, committedState, complete, driveFrom, handlerTask, instance, parts } from "./compensation-support.ts";

const job = (elementId: string, activation = 1, processInstanceId = instance): Json =>
  ({ processInstanceId, elementId, activation, role: "job" });
const fire = (elementId: string, atMs = 0): Json => ({ kind: "timerFire", logicalTimeMs: atMs, occurrence: job(elementId) });

const facts = (program: Json, outcome: Outcome) => {
  const decoded = decodeProgram(program);
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  const state = committedState(outcome);
  const journal = (hostViewJson(decoded.value, state) as { journal: Json[] }).journal;
  const started = journal.flatMap((transition) => ((transition.started as Json[] | undefined) ?? [])
    .map((fact) => `${(fact.occurrence as Json).elementId}:${(fact.occurrence as Json).role}`));
  const ended = journal.flatMap((transition) => ((transition.ended as Json[] | undefined) ?? [])
    .map((fact) => `${((fact.occurrence ?? (fact as unknown as Json[])[0]) as Json).elementId}`));
  const waits = valuesOf(state.openItems).map((item) => `${item.element}:${item.kind.tag}`).sort();
  return { state, journal, started, ended, waits, status: state.status };
};

/** `S -> T -> E`, `T` a Manual Task marked `asyncAfter`. */
const afterManual = (): Json => wired(replace(base(), "T", activity("T", "manual", { asyncAfter: true })));

test("asyncAfter on a Manual Task completes it and leaves a job wait in its scope, not the End", () => {
  const program = afterManual();
  const { started, waits, status } = facts(program, driveFrom(program, []));
  assert.deepEqual(started.filter((fact) => fact.startsWith("E")), []);
  assert.ok(started.includes("T:element"));
  assert.deepEqual(waits, ["T:job"]);
  assert.equal(status, "running");
});

test("firing an asyncAfter job moves a fresh token on its flow, which reaches the End", () => {
  const program = afterManual();
  const { started, waits, status } = facts(program, driveFrom(program, [], fire("T")));
  assert.ok(started.includes("E:element"));
  assert.deepEqual(started.filter((fact) => fact.endsWith(":job")), []);
  assert.deepEqual(waits, []);
  assert.equal(status, "completed");
});

test("the host view names the due time of a job that waits to be fired, which its firing must name", () => {
  const program = afterManual();
  const decoded = decodeProgram(program);
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  const stood = driveFrom(program, [], { kind: "command", occurrence: job("T"), action: { kind: "setVariables", values: [] }, at: 7000 });
  const { openWaits } = hostViewJson(decoded.value, committedState(stood)) as { openWaits: Json[] };
  assert.deepEqual(openWaits, [{ id: job("T"), ends: { by: "host", input: "timerFire", dueMs: 0, failures: 0, retries: null } }], "the job stood at the start, at time 0");
  const fired = driveFrom(program, [], { ...fire("T", 0), at: 7000 });
  assert.equal(committedState(fired).status, "completed");
});

/** `S -> T -> E`, `T` a Call of `Called` (`CS -> CT -> CE`, `CT` a Receive Task) marked `asyncBefore`. */
const beforeCall = (): Json => {
  const called = withFlows(
    append(task(activity("T", callWork(), { asyncBefore: true }))(base()),
      start("CS"), activity("CT", receiveWork({ messageRef: "M", name: text("M") }), { incoming: [], outgoing: [] }), end("CE")),
    flow("CS_out", "CS", "CT"), flow("CE_in", "CT", "CE"));
  return wired({
    ...called,
    processes: [{ definition: definitionRef("Called"), children: ["CS", "CT", "CE"], variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }],
  });
};

test("asyncBefore on a Call reached by a flow leaves a job wait and begins nothing", () => {
  const program = beforeCall();
  const { started, waits } = facts(program, driveFrom(program, []));
  assert.deepEqual(started, ["S:element"]);
  assert.deepEqual(waits, ["T:job"]);
});

test("firing an asyncBefore job begins the Call by its flow and the called instance", () => {
  const program = beforeCall();
  const { started, waits } = facts(program, driveFrom(program, [], fire("T")));
  // The journal holds the last command's transitions: the job's run, not the start that left it.
  assert.deepEqual(started, ["T:element", "CS:element", "CT:element"]);
  assert.deepEqual(waits, ["CT:message"]);
});

/** `S -> P -> T -> E` inside the Sub-Process `P` with an interrupting Timer boundary `B -> EB`; `T` marked asyncAfter. */
const afterInside = (): Json => wired({
  ...base(),
  elements: [
    start("S"), scope("P", "embedded", {}, { boundaries: [boundary("B", duration("PT1S"))] }),
    start("PS", null, [], "P"), activity("PT", "manual", { asyncAfter: true }, "P"), end("PE", "none", "P"),
    activity("W", userWork()), end("E"), end("EB"),
  ],
  flows: [flow("f1", "S", "P"), flow("f2", "P", "E"), flow("pf1", "PS", "PT"), flow("pf2", "PT", "PE"), flow("b", "B", "EB")],
});

test("cancelling the scope of an asyncAfter job records no cancellation of its completed occurrence", () => {
  const program = afterInside();
  const decoded = decodeProgram(program);
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  const boundaryFire: Json = { kind: "timerFire", logicalTimeMs: 1000, occurrence: { processInstanceId: instance, elementId: "B", activation: 1 } };
  const { journal, waits } = facts(program, driveFrom(program, [], boundaryFire));
  const cancelledPT = journal.flatMap((transition) => (transition.ended as Json[] | undefined) ?? [])
    .filter((fact) => JSON.stringify(fact).includes("\"PT\"") && JSON.stringify(fact).includes("cancelled"));
  assert.deepEqual(cancelledPT, []);
  assert.ok(!waits.includes("PT:job"));
});

/** `S -> A -> W -> E`: `A` a User Task compensable by `H` and marked asyncAfter, `W` a User Task. */
const compensableAfter = (): Json => chain(
  [activity("A", userWork(), { compensationHandlers: ["H"], asyncAfter: true }), activity("W", userWork())], "none",
  parts({ elements: [handlerTask("H")], flows: [] }));

test("running the asyncAfter job of a compensable Activity retains no second compensation record", () => {
  const program = compensableAfter();
  const subjects = (outcome: Outcome): string[] => valuesOf(committedState(outcome).slots.compensation.retained).map((record) => record.subject);
  assert.deepEqual(subjects(driveFrom(program, [], complete("A"))), ["A"]);
  assert.deepEqual(subjects(driveFrom(program, [], complete("A"), fire("A"))), ["A"]);
});
