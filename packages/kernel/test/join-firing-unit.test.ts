/**
 * Every join under `orderInvariant` fires as its slot's own unit (DC16): an arrival only parks, and the slot fires once
 * the closure is otherwise quiescent, consuming on each flow the arrival of least order position and continuing with the
 * consumed one of greatest (DC15 (b)). Under `declarationDepthFirst` the arrival that makes a join ready fires it in
 * place, as CIB continues the arriving execution.
 *
 * The model forks to a Signal throw `X`, the Task `T` and the Parallel join `J` directly. `X` and `T` both reach `J`
 * on the flow `m` through the Task `M`, the direct branch on `p3`. The throw's completion runs as a signal before the
 * token to `T` moves, so the arrival through `X` reaches `J` before the one through `T`, though its unit is the deeper
 * one: the arrivals' run order and their position order differ. Fired in place, `J` fires when the arrival through `X`
 * completes it, before the arrival through `T` exists, and keeps that one parked; fired as its own unit, it sees both
 * on `m` and consumes the one of least position, the arrival through `T`.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { admit, decodeProgram, step, stimulusFromJson, valuesOf } from "./lean-paired.ts";
import type { Program, State } from "@bpmn-lean/kernel";

import {
  activity, base, end, eventSubProcess, flow, gateway, model, scope, signal, signalThrow, start, throwing, userWork, wired,
  withOptions,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const task = (id: string): Json => activity(id, "manual");

/** The forked model under `schedule`, its join `J` of kind `kind`. */
function forked(schedule: string, kind: Json | string): Program {
  const json = model([
    start("S"), gateway("P", "parallel"), throwing("X", signalThrow), task("T"), task("M"), gateway("J", kind),
    activity("U", userWork()), end("E"),
    scope("H", eventSubProcess(signal(), false)), start("HS", signal(), [], "H"), end("HE", "none", "H"),
  ], [
    flow("s", "S", "P"), flow("p1", "P", "X"), flow("p2", "P", "T"), flow("p3", "P", "J"), flow("x1", "X", "M"),
    flow("t1", "T", "M"), flow("m", "M", "J"), flow("j", "J", "U"), flow("u", "U", "E"), flow("h", "HS", "HE"),
  ])(base());
  const decoded = decodeProgram(wired(withOptions(json, { branchSchedule: schedule })));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  assert.equal(admit(decoded.value), null);
  return decoded.value;
}

function started(program: Program): State {
  const input = stimulusFromJson({ kind: "start", commandId: "start", instanceId: "I", variables: [] });
  assert.ok(input.ok, input.ok ? "" : input.refusal);
  const outcome = step(program, null, input.value[1]);
  assert.ok(outcome.ok, JSON.stringify(outcome));
  return outcome.value;
}

/** Per transition naming `J`: its cause, the activations of `J` it began and those it ended. */
function joinTransitions(state: State): readonly string[] {
  return state.journal.flatMap((transition) => {
    const begun = transition.started.filter((fact) => fact.occurrence.element === "J").map((fact) => fact.occurrence.activation);
    const ended = transition.ended.filter(([key]) => key.element === "J").map(([key]) => key.activation);
    return transition.element === "J" || begun.length > 0 || ended.length > 0
      ? [`${transition.cause.tag} began ${begun.join(",")} ended ${ended.join(",")}`] : [];
  });
}

/** The activations of the occurrences parked at `J`. */
function parkedAtJ(state: State): readonly number[] {
  return valuesOf(state.slots.parked).map((waiting) => valuesOf(state.occurrences).find((occurrence) => occurrence.id === waiting.occurrence))
    .map((occurrence) => typeof occurrence?.activation === "number" ? occurrence.activation : 0);
}

test("under orderInvariant a Parallel join fires as its own unit after every arrival parked, keeping the greatest", () => {
  const state = started(forked("orderInvariant", "parallel"));
  // `J` 1 arrives on `p3`, `J` 3 through `X` and `J` 2 through `T`, each only parking, their activations numbered in the
  // commit order, where the arrival through `T` comes first (KD5); the slot then fires in an idle transition of its
  // own, and the consumed occurrences' completions run as its batch, `J` 1 ending with none.
  assert.deepEqual(joinTransitions(state), [
    "arrive began 1 ended ", "arrive began 3 ended ", "arrive began 2 ended ", "idle began  ended ",
    "signal began  ended 1", "signal began  ended 2",
  ]);
  assert.deepEqual(parkedAtJ(state), [3], "the arrival through X, of greater position on m, stays parked");
});

test("under declarationDepthFirst the same Parallel join fires in place, in the arrival that completes it", () => {
  const state = started(forked("declarationDepthFirst", "parallel"));
  assert.ok(joinTransitions(state).every((line) => !line.startsWith("idle")), joinTransitions(state).join("; "));
});

test("under orderInvariant an Inclusive join fires as its own unit too", () => {
  const state = started(forked("orderInvariant", { inclusive: { candidates: [], default: null } }));
  assert.ok(joinTransitions(state).some((line) => line.startsWith("idle")), joinTransitions(state).join("; "));
});

/**
 * `S -> X`, an Exclusive split whose default `x1` enters the Inclusive join `J` and whose `x2`, never taken, enters it
 * through the User Task `Z`; `J` leads to the User Task `U`. `J` fires on the one arrival through `x1`.
 */
function single(schedule: string): Program {
  const json = model([
    start("S"), gateway("X", { exclusive: { candidates: ["x2"], default: "x1" } }), activity("Z", userWork()),
    gateway("J", { inclusive: { candidates: [], default: null } }), activity("U", userWork()), end("E"),
  ], [
    flow("s", "S", "X"), flow("x1", "X", "J"), flow("x2", "X", "Z", { simpleBoolean: { body: { literal: { value: false } } } }),
    flow("z", "Z", "J"), flow("j", "J", "U"), flow("u", "U", "E"),
  ])(base());
  const decoded = decodeProgram(wired(withOptions(json, { branchSchedule: schedule })));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  assert.equal(admit(decoded.value), null);
  return decoded.value;
}

test("under orderInvariant an Inclusive join firing on one arrival runs its completion as a unit of its own (DC22)", () => {
  // The idle firing ends nothing itself: its one completion is queued under its unit, as a firing that consumes two
  // arrivals queues each, so every firing has one unit shape.
  assert.deepEqual(joinTransitions(started(single("orderInvariant"))), ["arrive began 1 ended ", "idle began  ended ", "signal began  ended 1"]);
});

test("under declarationDepthFirst the same one-arrival Inclusive join fires in place", () => {
  assert.deepEqual(joinTransitions(started(single("declarationDepthFirst"))), ["arrive began 1 ended 1"]);
});
