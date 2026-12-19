/**
 * Under `orderInvariant` the Parallel joins ready at one rest fire in one round, in join-slot order
 * (docs/kernel/semantics/FLOW-SEMANTICS-SPEC.md, "ready joins are independent"), so neither their firing order nor the
 * committed state follows the order the model declares its elements in.
 *
 * `P` forks to `X1`, `Y1` (joined by `J1`, then `U1`) and `X2`, `Y2` (`X2` through `M`, joined by `J2`, then `U2`); both
 * joins are ready when the closure first reaches quiescence. With `feed`, `J1` also leads through `K` to `M`, so firing
 * `J1` leaves a further arrival parked at `J2`. Each declaration keeps every element's own outgoing-flow order: that
 * order is model content, the `UnitStep.token` index of each emitted token, so reversing a split's outgoing flows
 * changes the units' keys and the positions DC13 numbers from them, whatever a join does.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { admit, decodeProgram, step, stimulusFromJson } from "./lean-paired.ts";
import type { State } from "@bpmn-lean/kernel";

import { activity, base, end, flow, gateway, model, start, userWork, wired, withOptions } from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const task = (id: string): Json => activity(id, "manual");

/** How the elements are declared: as written, all reversed, or the second diamond first. */
type Declaration = "written" | "reversed" | "secondFirst";

/**
 * The committed state after the start of the two-diamond model declared as `declaration`, its joins' identifiers
 * exchanged when `swapped`.
 */
function started(feed: boolean, declaration: Declaration, swapped = false): State {
  const head = [start("S"), gateway("P", "parallel")];
  const first = [task("X1"), task("Y1"), gateway("J1", "parallel"), activity("U1", userWork()), end("E1")];
  const second = [task("X2"), task("Y2"), task("M"), gateway("J2", "parallel"), activity("U2", userWork()), end("E2")];
  const feeder = feed ? [task("K"), end("EK")] : [];
  const fan = [flow("s", "S", "P"), flow("p1", "P", "X1"), flow("p2", "P", "Y1"), flow("p3", "P", "X2"), flow("p4", "P", "Y2")];
  const firstFlows = [flow("x1", "X1", "J1"), flow("y1", "Y1", "J1"), flow("j1", "J1", "U1"), flow("u1", "U1", "E1"),
    ...(feed ? [flow("j1k", "J1", "K"), flow("km", "K", "M")] : [])];
  const secondFlows = [flow("x2", "X2", "M"), flow("a", "M", "J2"), flow("b", "Y2", "J2"), flow("j2", "J2", "U2"),
    flow("u2", "U2", "E2")];
  const elements = declaration === "secondFirst" ? [...head, ...second, ...first, ...feeder] : [...head, ...first, ...second, ...feeder];
  const flows = declaration === "secondFirst" ? [...fan, ...secondFlows, ...firstFlows] : [...fan, ...firstFlows, ...secondFlows];
  const program = wired(withOptions(model(declaration === "reversed" ? elements.reverse() : elements, flows)(base()),
    { branchSchedule: "orderInvariant" }));
  const decoded = decodeProgram(swapped ? JSON.parse(swapJoins(JSON.stringify(program))) as Json : program);
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  assert.equal(admit(decoded.value), null);
  const input = stimulusFromJson({ kind: "start", commandId: "start", instanceId: "I", variables: [] });
  assert.ok(input.ok, input.ok ? "" : input.refusal);
  const outcome = step(decoded.value, null, input.value[1]);
  assert.ok(outcome.ok, JSON.stringify(outcome));
  return outcome.value;
}

/** `text` with the quoted identifiers `"J1"` and `"J2"` exchanged, the only text that names the joins. */
const swapJoins = (text: string): string => text.replace(/"J([12])"/gu, (_, digit: string) => `"J${digit === "1" ? "2" : "1"}"`);

/**
 * The committed journal's content with the join identifiers read through `rename`, as a sorted multiset: each transition's
 * element and cause with the elements it starts and ends, without the order positions and activation numbers that the
 * slot keys, and so the identifiers, decide.
 */
function journalContent(state: State, rename: (text: string) => string): string[] {
  const named = (element: string | null): string => element === null ? "-" : JSON.parse(rename(JSON.stringify(element))) as string;
  return state.journal.map((transition) => [
    named(transition.element), transition.cause.tag,
    transition.started.map((fact) => named(fact.occurrence.element)).sort().join(","),
    transition.ended.map(([key]) => named(key.element)).sort().join(","),
  ].join("|")).sort();
}

/** The joins in the order their slot units fired, each journalled with its scope occurrence's `idle` cause. */
const firings = (state: State): (string | null)[] =>
  state.journal.filter((transition) => transition.cause.tag === "idle").map((transition) => transition.element);

for (const feed of [false, true]) {
  test(`ready Parallel joins fire in slot order and commit one state however the elements are declared${feed ? ", the first feeding the second" : ""}`, () => {
    const written = started(feed, "written");
    assert.deepEqual(firings(written), ["J1", "J2"]);
    for (const declaration of ["reversed", "secondFirst"] as const) {
      const other = started(feed, declaration);
      assert.deepEqual(firings(other), ["J1", "J2"], declaration);
      assert.equal(JSON.stringify(other), JSON.stringify(written), declaration);
    }
  });
}

for (const feed of [false, true]) {
  test(`exchanging the ready joins' identifiers changes only the order they fire in, not what commits${feed ? ", the first feeding the second" : ""}`, () => {
    const written = started(feed, "written");
    const swapped = started(feed, "written", true);
    assert.deepEqual(firings(swapped), ["J1", "J2"]);
    assert.deepEqual(journalContent(swapped, swapJoins), journalContent(written, (text) => text));
  });
}
