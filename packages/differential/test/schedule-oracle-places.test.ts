/**
 * The place check (`schedule-oracle-places.ts`) over the handler runs the witnesses of `schedule-oracle-catchers.test.ts` do not have:
 * those an Error exit begins, whose throw is gone, and those of a loop's group, which stands between the throw and its handlers.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { boundary, end, errorTrigger, eventSubProcess, flow, literalValue, loop, scope, start } from "../../kernel/test/admission-refusal-support.ts";
import type { Json } from "../../kernel/test/admission-refusal-support.ts";
import { chain, committedState, compensateAll, complete, drive, handlerTask, parts, raiseError, userTask, waiting } from "../../kernel/test/compensation-support.ts";
import { valuesOf } from "../../kernel/test/lean-paired.ts";
import { Action, classify, failureOf } from "./schedule-oracle-gate.ts";
import { misplacedIn, placesOf, type Places } from "./schedule-oracle-places.ts";
import { checkModel, programOf, RaceTier } from "./schedule-oracle.ts";

/** The Error of the End `X`, in the Error Event Sub-Process `Q` of `P`, leaves `Q` and then `P`, each with a record. */
const exits = chain([scope("P", "embedded", {}, { boundaries: [boundary("BE", errorTrigger({ code: "E1" }))] })], "none", parts({
  elements: [
    start("PS", null, [], "P"), userTask("T", "HT", "P"), end("X0", raiseError("E0"), "P"), handlerTask("HT", "P"),
    scope("Q", eventSubProcess(errorTrigger({ code: "E0" }), true), {}, {}, "P"), start("QS", errorTrigger({ code: "E0" }), [], "Q"),
    userTask("A", "HA", "Q"), end("X", raiseError("E1"), "Q"), handlerTask("HA", "Q"), userTask("Caught"), end("EC"),
  ],
  flows: [flow("p0", "PS", "T"), flow("p1", "T", "X0"), flow("q0", "QS", "A"), flow("q1", "A", "X"), flow("c0", "BE", "Caught"), flow("c1", "Caught", "EC")],
}), { errorExitCompensation: "compensatesContained" });

/** Both instances of `M` leave a record of `T`, and the End compensates them. */
const grouped = chain([scope("M", "embedded", {}, { multiInstance: loop({ mode: "parallel", inputDataItem: null, outputDataItem: null, count: { cardinality: { count: literalValue({ kind: "integer", value: 2 }) } } }) })],
  compensateAll, parts({
    elements: [start("MS", null, [], "M"), userTask("T", "HT", "M"), end("Me", "none", "M"), handlerTask("HT", "M")],
    flows: [flow("m0", "MS", "T"), flow("m1", "T", "Me")],
  }), { implicitCompensation: "everySubProcess" });

/** `places` with `id` standing in `around` alone. */
const moved = (places: Places, id: string, around: readonly string[]): Places => new Map([...places, [id, { handles: places.get(id)!.handles, around }]]);

const rows: ReadonlyArray<readonly [name: string, program: Json, stimuli: Json[], waits: string[], handler: string]> = [
  ["the inner Scope an Error leaves", exits, [complete("T"), complete("A")], ["HA"], "HA"],
  ["the outer Scope an Error leaves", exits, [complete("T"), complete("A"), complete("HA")], ["HT"], "HT"],
  ["a loop's group", grouped, [complete("T", 1), complete("T", 2)], ["HT"], "HT"],
];

for (const [name, json, stimuli, waits, handler] of rows) {
  test(`schedule oracle places: a handler of ${name} stands beside its throw, and nowhere else`, () => {
    const outcome = drive(json, ...stimuli);
    assert.deepEqual(waiting(outcome), waits);
    const { runs } = committedState(outcome).slots.compensation;
    assert.equal(valuesOf(runs).some((run) => String(run.onEnd.tag) === "group"), json === grouped);
    const program = programOf(json), places = placesOf(program);
    assert.deepEqual(misplacedIn(program, places, committedState(outcome)), []);
    const wrong = misplacedIn(program, moved(places, handler, []), committedState(outcome));
    assert.ok(wrong.length > 0 && wrong.every((breach) => breach.startsWith(`the handler ${handler} `)), wrong.join("; "));
  });
}

test("schedule oracle places: a breach fails the lane without a race, of an admitted and of a refused model", () => {
  const verdict = checkModel(grouped, { depth: 0, cap: 10, total: 10 });
  assert.deepEqual([verdict.tier, verdict.misplaced], [RaceTier.None, null]);
  const breached = { ...verdict, misplaced: "start(): the handler V stands in P" };
  for (const code of [null, "flow.concurrentWrite"]) assert.equal(classify(grouped, { code, refusals: [] }, breached).action, Action.Fail);
  assert.equal(failureOf(breached), "misplaced on start(): the handler V stands in P");
});
