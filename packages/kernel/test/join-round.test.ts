/**
 * Under `orderInvariant` the joins ready at one rest of a closure fire as one round
 * (docs/kernel/semantics/FLOW-SEMANTICS-SPEC.md, DC16): each as its slot's own unit, all of them before any signal they
 * queue runs. Table 13.1 and Table 13.3 (BPMN 2.0.2 §13.4) activate a gateway by the state and order no two that are
 * activated at once, so what commits may not follow the joins' names, the order the round fires them in. In each model
 * here the drain of one join changes what another join ready beside it would do, so firing one join and draining it
 * before the next commits two results, one per naming.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { admit, decodeProgram, step, stimulusFromJson, valuesOf } from "./lean-paired.ts";
import type { State } from "@bpmn-lean/kernel";

import { base, wired, withOptions } from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";
import { arrivalBesideRound, jobReachesJoin, writeBesideCondition } from "./join-round-witnesses.ts";

const complete = (elementId: string): Json =>
  ({ kind: "command", occurrence: { processInstanceId: "I", elementId, activation: 1 }, action: { kind: "completeUserTask", values: [] } });
const runJob = (elementId: string): Json =>
  ({ kind: "timerFire", logicalTimeMs: 0, occurrence: { processInstanceId: "I", elementId, activation: 1, role: "job" } });

/** The state after the start of `shape` and then `stimuli`. */
function after(shape: (program: Json) => Json, stimuli: Json[]): State {
  const decoded = decodeProgram({ ...wired(withOptions(shape(base()), { branchSchedule: "orderInvariant" })), variables: ["x"] });
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  assert.equal(admit(decoded.value), null);
  let state: State | null = null;
  for (const [index, stimulus] of [{ kind: "start", instanceId: "I", variables: [] }, ...stimuli].entries()) {
    const input = stimulusFromJson({ commandId: `c${index}`, ...stimulus });
    assert.ok(input.ok, input.ok ? "" : input.refusal);
    const outcome = step(decoded.value, state, input.value[1]);
    assert.ok(outcome.ok, JSON.stringify(outcome));
    state = outcome.value;
  }
  assert.ok(state !== null);
  return state;
}

const openItems = (state: State): readonly string[] => valuesOf(state.openItems).map((item) => item.element).sort();

/** The occurrences left parked, as the activation each is and the flow it arrived on. */
const parked = (state: State): readonly (readonly [unknown, string])[] => valuesOf(state.slots.parked).map((waiting) =>
  [valuesOf(state.occurrences).find((occurrence) => occurrence.id === waiting.occurrence)?.activation, waiting.flow] as const);

/** The elements of the journal's idle transitions: the joins in the order they fired, and `null` for the instance's end. */
const idleOrder = (state: State): readonly (string | null)[] =>
  state.journal.filter((transition) => transition.cause.tag === "idle" && transition.element !== "W").map((transition) => transition.element);

/** The number of transitions between the first and the second join firing of the journal. */
function betweenFirings(state: State, joins: readonly string[]): number {
  const [first, second] = state.journal.flatMap((transition, index) =>
    transition.cause.tag === "idle" && joins.includes(transition.element ?? "") ? [index] : []);
  assert.ok(first !== undefined && second !== undefined, "both joins fired");
  return second - first - 1;
}

const namings = [["J1", "J2"], ["J2", "J1"]] as const;

for (const [writes, reads] of namings) {
  test(`a join's outgoing condition reads no write another join of its round leads to (${writes} leads to it)`, () => {
    const state = after(writeBesideCondition(writes, reads), [complete("A"), complete("U")]);
    assert.equal(state.status, "completed");
    assert.deepEqual(openItems(state), []);
    assert.deepEqual(idleOrder(state), ["J1", "J2", null]);
    assert.equal(betweenFirings(state, namings[0]), 0);
  });
}

for (const [job, feeder] of namings) {
  test(`a join ready at a rest fires though another join of its round leads a second arrival to it (${job} holds the first)`, () => {
    const state = after(jobReachesJoin(job, feeder), [runJob(job), complete("U")]);
    assert.deepEqual(idleOrder(state), ["J1", "J2"]);
    assert.equal(betweenFirings(state, namings[0]), 0);
    assert.deepEqual(parked(state), []);
    assert.deepEqual(openItems(state), [job], "the second arrival waits as a job of its own");
  });
}

for (const [feeder, fed] of namings) {
  test(`a join consumes the arrivals of its rest, not one another join of its round leads to it (${feeder} leads to it)`, () => {
    const state = after(arrivalBesideRound(feeder, fed), []);
    assert.deepEqual(idleOrder(state), ["J1", "J2"]);
    assert.equal(betweenFirings(state, namings[0]), 0);
    assert.equal(parked(state).length, 1);
    const [[left, through]] = parked(state) as [readonly [number, string]];
    assert.equal(through, "m2");
    // The arrival left over parked after the round, so after both firings.
    const parkedAt = state.journal.findIndex((transition) =>
      transition.started.some((fact) => fact.occurrence.element === fed && fact.occurrence.activation === left));
    assert.ok(parkedAt > state.journal.findLastIndex((transition) => transition.cause.tag === "idle"), `it parked in transition ${parkedAt}`);
  });
}
