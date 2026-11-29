/**
 * A compensation run's readiness work under `BranchSchedule.orderInvariant` (DC30): a handler that waits for two or more
 * others begins in a readiness unit of its own, keyed by the join's index in the run's joins, and a handler that waits
 * for one other begins in that handler's completion, whichever order the closure completes the handlers in. A unit test
 * runs the one production schedule, so declaring the subjects the other way round, which begins their handlers in the
 * other order, stands in for the other schedule. Every handler but the joins is a Sub-Process that completes at once.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { base, end, flow, gateway, start, wired } from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";
import { compensateAll, complete, committedState, driveFrom, handlerScope, handlerTask, parts, userTask } from "./compensation-support.ts";
import type { Outcome } from "@bpmn-lean/kernel";

/** A Parallel gateway `id`. */
const parallel = (id: string): Json => gateway(id, "parallel");

/**
 * A program whose subjects `subjects` (User Tasks, each compensable by `H<id>`) run along `flows` from `S` to the
 * compensating End Event `E`; the handlers `joins` wait for a command, every other one completes at once.
 */
function program(subjects: string[], gateways: string[], flows: Json[], joins: string[]): Json {
  const instant = parts(...subjects.filter((id) => !joins.includes(`H${id}`)).map((id) => handlerScope(`H${id}`, [])));
  return wired({
    ...base(),
    elements: [start("S"), ...gateways.map(parallel), ...subjects.map((id) => userTask(id, `H${id}`)), end("E", compensateAll),
      ...joins.map((id) => handlerTask(id)), ...instant.elements],
    flows: [...flows, ...instant.flows],
  });
}

/** How many readiness units the journal holds. */
const readinessUnits = (outcome: Outcome): number => committedState(outcome).journal
  .filter((transition) => "name" in transition.cause && transition.cause.name === "compensationReady").length;

/**
 * The waiting handlers among `handlers` in the order of the positions the commit gave them, which under `orderInvariant`
 * it numbers in the structural order of the units that issued them, never in the order the units ran (DC13).
 */
function inPositionOrder(outcome: Outcome, handlers: string[]): string[] {
  const ordinal = (position: unknown): number => {
    assert.equal(typeof position, "number", "a committed position");
    return position as number;
  };
  const items = committedState(outcome).openItems.filter((item) => handlers.includes(item.element));
  assert.equal(items.length, handlers.length, "every handler waits");
  return items.sort((left, right) => ordinal(left.position) - ordinal(right.position)).map((item) => item.element);
}

/**
 * R1: two independent joins. `S -> F0 -> X1, X2`, `X1 -> F1 -> Y1, Z1 -> J1`, `X2 -> F2 -> Y2, Z2 -> J2`,
 * `J1, J2 -> J0 -> E`; `HX1` waits for `HY1` and `HZ1`, `HX2` for `HY2` and `HZ2`. `swapped` declares the second
 * diamond's subjects first, so its handlers complete first.
 */
function r1(swapped: boolean): Json {
  const first = ["Y1", "Z1"];
  const second = ["Y2", "Z2"];
  return program(["X1", "X2", ...(swapped ? [...second, ...first] : [...first, ...second])], ["F0", "F1", "F2", "J1", "J2", "J0"], [
    flow("s0", "S", "F0"), flow("a1", "F0", "X1"), flow("a2", "F0", "X2"), flow("b1", "X1", "F1"), flow("b2", "X2", "F2"),
    flow("c1", "F1", "Y1"), flow("c2", "F1", "Z1"), flow("c3", "F2", "Y2"), flow("c4", "F2", "Z2"),
    flow("d1", "Y1", "J1"), flow("d2", "Z1", "J1"), flow("d3", "Y2", "J2"), flow("d4", "Z2", "J2"),
    flow("e1", "J1", "J0"), flow("e2", "J2", "J0"), flow("e3", "J0", "E"),
  ], ["HX1", "HX2"]);
}

const r1Commands = ["X1", "X2", "Y1", "Z1", "Y2", "Z2"].map((id) => complete(id));

for (const swapped of [false, true]) {
  test(`R1: each of two independent joins begins in its own readiness unit, in join order${swapped ? ", subjects declared the other way" : ""}`, () => {
    const outcome = driveFrom(r1(swapped), [], ...r1Commands);
    assert.equal(readinessUnits(outcome), 2);
    assert.deepEqual(inPositionOrder(outcome, ["HX1", "HX2"]), ["HX1", "HX2"]);
  });
}

/**
 * R2: overlapping joins. `S -> F0 -> X1, X2`, `X1 -> F1 -> Y, JZ`, `X2 -> F2 -> W, JZ`, `JZ -> Z`, `Y, Z, W -> J -> E`;
 * `HX1` waits for `HY` and `HZ`, `HX2` for `HZ` and `HW`. `order` is the declaration order of `Y`, `Z` and `W`, so the
 * order their handlers complete in.
 */
function r2(order: string[]): Json {
  return program(["X1", "X2", ...order], ["F0", "F1", "F2", "JZ", "J"], [
    flow("s0", "S", "F0"), flow("a1", "F0", "X1"), flow("a2", "F0", "X2"), flow("b1", "X1", "F1"), flow("b2", "X2", "F2"),
    flow("c1", "F1", "Y"), flow("c2", "F1", "JZ"), flow("c3", "F2", "W"), flow("c4", "F2", "JZ"), flow("c5", "JZ", "Z"),
    flow("d1", "Y", "J"), flow("d2", "Z", "J"), flow("d3", "W", "J"), flow("e0", "J", "E"),
  ], ["HX1", "HX2"]);
}

const r2Commands = ["X1", "X2", "Y", "Z", "W"].map((id) => complete(id));

for (const order of [["Y", "Z", "W"], ["Z", "Y", "W"], ["W", "Z", "Y"]]) {
  test(`R2: overlapping joins each begin in their own readiness unit (handlers completing ${order.join(", ")})`, () => {
    const outcome = driveFrom(r2(order), [], ...r2Commands);
    assert.equal(readinessUnits(outcome), 2);
    assert.deepEqual(inPositionOrder(outcome, ["HX1", "HX2"]), ["HX1", "HX2"]);
  });
}

/**
 * R3: a handler that waits for one other. `S -> F0 -> X1, V`, `X1 -> F1 -> Y, JZ`, `V -> JZ -> Z`, `Y, Z -> J -> E`;
 * `HX1` waits for `HY` and `HZ`, `HV` for `HZ` alone, both wait for a command. `order` is the declaration order of `Y`
 * and `Z`. `HV` begins in `HZ`'s completion whichever completes last, never in the readiness unit that begins `HX1`, so
 * `HX1` takes the same position either way.
 */
function r3(order: string[]): Json {
  return program(["X1", "V", ...order], ["F0", "F1", "JZ", "J"], [
    flow("s0", "S", "F0"), flow("a1", "F0", "X1"), flow("a2", "F0", "V"), flow("b1", "X1", "F1"),
    flow("c1", "F1", "Y"), flow("c2", "F1", "JZ"), flow("c3", "V", "JZ"), flow("c5", "JZ", "Z"),
    flow("d1", "Y", "J"), flow("d2", "Z", "J"), flow("e0", "J", "E"),
  ], ["HX1", "HV"]);
}

const r3Commands = ["X1", "V", "Y", "Z"].map((id) => complete(id));

test("R3: a handler waiting for one other begins in that one's completion, whichever of the join's completes last", () => {
  const position = (outcome: Outcome, element: string): unknown =>
    committedState(outcome).openItems.find((item) => item.element === element)?.position;
  const [first, second] = [["Y", "Z"], ["Z", "Y"]].map((order) => driveFrom(r3(order), [], ...r3Commands)) as [Outcome, Outcome];
  assert.equal(readinessUnits(first), 1);
  assert.equal(readinessUnits(second), 1);
  assert.deepEqual(inPositionOrder(first, ["HX1", "HV"]), ["HX1", "HV"]);
  assert.equal(position(first, "HX1"), position(second, "HX1"));
});
