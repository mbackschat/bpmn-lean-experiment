/**
 * Compensation of a Multi-Instance Activity that ended while instances it had begun were still running
 * (docs/kernel/semantics/COMPENSATION-SEMANTICS-SPEC.md I9, D6, CIB-INT-0048). BPMN 2.0.2 §13.3.7: "The MI Activity is
 * compensated only if all its instances have completed successfully", and compensation invoked for any other does
 * nothing (§10.5.1). Its instances are the ones it began (Table 10.30), so a loop that began no more than completed
 * stays compensable however early it ended.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { activity, boundary, end, eventSubProcess, flow, loop, scope, start, userWork, variable } from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";
import { valuesOf } from "./lean-paired.ts";
import type { Outcome } from "@bpmn-lean/kernel";
import type { Part } from "./compensation-support.ts";
import { chain, committedState, compensateAll, complete, driveFrom, handlerTask, parts, throwing, userTask, waiting } from "./compensation-support.ts";

/** Each option value with whether a loop that cancelled running instances may still be compensated under it. */
const readings = [["notCompensable", false], ["compensable", true]] as const;

const items: Json[] = [{ name: "items", value: { kind: "list", value: ["i0", "i1", "i2"].map((value) => ({ kind: "string", value })) } }];

/** A loop over `items` ending once `condition` holds. */
const ending = (mode: string, condition: Json, outputDataItem: string | null = null): Json =>
  loop({ mode, count: { collection: { items: variable("items") } }, outputDataItem, completionCondition: { simpleBoolean: { body: condition } } });

/** Holds after the first instance. */
const atOnce: Json = { literal: { value: true } };
/** Holds once the completing instance submitted `last`. */
const onLast: Json = { stringEquals: { name: "result", value: "last" } };

const review = (activation: number, result = "r"): Json => complete("A", activation, [["result", { kind: "string", value: result }]]);

const finished = (outcome: Outcome): void => {
  assert.equal(committedState(outcome).status, "completed");
  assert.deepEqual(valuesOf(committedState(outcome).slots.compensation.retained), []);
};

/** `S -> A -> X -> E`, where `A` is a Multi-Instance User Task compensable by `HA` and `E` compensates everything. */
const task = (looping: Json, compensation: string): Json =>
  chain([activity("A", userWork(), { compensationHandlers: ["HA"], multiInstance: looping }), userTask("X")], compensateAll,
    parts({ elements: [handlerTask("HA")], flows: [] }), { cancelledInstanceCompensation: compensation });

for (const [compensation, compensates] of readings) {
  test(`a parallel Task loop that cancelled running instances ${compensates ? "runs its handler" : "is not compensated"} (${compensation})`, () => {
    const thrown = driveFrom(task(ending("parallel", atOnce, "result"), compensation), items, review(2), complete("X"));
    if (compensates) assert.deepEqual(waiting(thrown), ["HA"]);
    else finished(thrown);
  });

  test(`a sequential Task loop that stopped early began no instance it cancelled, so its handler runs (${compensation})`, () => {
    const program = task(ending("sequential", atOnce, "result"), compensation);
    assert.deepEqual(waiting(driveFrom(program, items, review(1), complete("X"))), ["HA"]);
  });

  test(`a parallel Task loop whose condition turns true with its last instance runs its handler (${compensation})`, () => {
    const program = task(ending("parallel", onLast, "result"), compensation);
    assert.deepEqual(waiting(driveFrom(program, items, review(2, "last"))), ["X"], "the condition alone ends the loop");
    assert.deepEqual(waiting(driveFrom(program, items, review(3), review(1), review(2, "last"), complete("X"))), ["HA"]);
  });
}

/** The Sub-Process `A` looping by `looping` over `AS -> T -> AE`, `T` compensable by `HT`, with `extra` inside it. */
const region = (looping: Json, env: Json = {}, extra: Part = parts(), parent: string | null = null): Part => parts({
  elements: [
    scope("A", "embedded", {}, { multiInstance: looping, ...env }, parent),
    start("AS", null, [], "A"), userTask("T", "HT", "A"), end("AE", "none", "A"), handlerTask("HT", "A"),
  ],
  flows: [flow("a0", "AS", "T"), flow("a1", "T", "AE")],
}, extra);

/** `S -> A -> X -> E` for the loop `looped`, whose Sub-Process `A` is its first element. */
const regions = (looped: Part, options: Json): Json =>
  chain([looped.elements[0] as Json, userTask("X")], compensateAll, { elements: looped.elements.slice(1), flows: looped.flows }, options);

/** A Compensation Event Sub-Process `C` in `A` compensating what its instance retained. */
const rethrowing: Part = {
  elements: [scope("C", eventSubProcess("compensation", true), {}, { incoming: [], outgoing: [] }, "A"), start("CS", "compensation", [], "C"),
    throwing("CT", compensateAll, "C"), end("CE", "none", "C")],
  flows: [flow("c0", "CS", "CT"), flow("c1", "CT", "CE")],
};

for (const [compensation, compensates] of readings) {
  for (const [held, looped, options, handler] of [
    ["its boundary handler", region(ending("parallel", atOnce), { compensationHandlers: ["HA"] },
      { elements: [handlerTask("HA")], flows: [] }), {}, "HA"],
    ["its Compensation Event Sub-Process", region(ending("parallel", atOnce), { compensationHandlers: ["C"] }, rethrowing), {}, "HT"],
    ["its group", region(ending("parallel", atOnce)), { implicitCompensation: "everySubProcess" }, "HT"],
  ] as const) {
    test(`a parallel Sub-Process loop that cancelled running instances ${compensates ? "runs" : "drops"} ${held} (${compensation})`, () => {
      const program = regions(looped, { ...options, cancelledInstanceCompensation: compensation });
      const thrown = driveFrom(program, items, complete("T", 2), complete("X"));
      if (compensates) assert.deepEqual(waiting(thrown), [handler]);
      else finished(thrown);
    });
  }

  test(`a sequential Sub-Process loop that stopped early is compensated (${compensation})`, () => {
    const program = regions(region(ending("sequential", atOnce)), { implicitCompensation: "everySubProcess", cancelledInstanceCompensation: compensation });
    assert.deepEqual(waiting(driveFrom(program, items, complete("T"), complete("X"))), ["HT"]);
  });

  // §10.5.1 compensates a cancelled Transaction's "successfully completed Activities", which the loop is not.
  test(`a cancelled Transaction ${compensates ? "compensates" : "leaves"} a loop in it that cancelled running instances (${compensation})`, () => {
    const transaction = { transaction: { payload: { method: "compensate" } } };
    const program = chain([scope("L", transaction, {}, { boundaries: [boundary("B", "cancel")] }), userTask("Done")], "none", parts({
      elements: [
        start("LS", null, [], "L"), activity("A", userWork(), { compensationHandlers: ["HA"], multiInstance: ending("parallel", atOnce, "result") }, "L"),
        end("LC", "cancel", "L"), handlerTask("HA", "L"), userTask("Cancelled"), end("EC"),
      ],
      flows: [flow("l0", "LS", "A"), flow("l1", "A", "LC"), flow("b0", "B", "Cancelled"), flow("b1", "Cancelled", "EC")],
    }), { cancelledInstanceCompensation: compensation });
    assert.deepEqual(waiting(driveFrom(program, items, review(1))), compensates ? ["HA"] : ["Cancelled"]);
  });
}
