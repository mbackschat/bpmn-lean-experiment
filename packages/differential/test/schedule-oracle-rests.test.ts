/**
 * The generator of `schedule-oracle-rests.ts`, one drawn model at a time: of each kind an admitted one all of whose orders ran and agree, in which a choice
 * of orders bears on the place the kind is named for, and a refused one whose orders race there. The draws are scripted, so each model is
 * one the hosted hunt may draw and none depends on a seed.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { Drawing } from "./schedule-oracle-occurrences.ts";
import { Action, admissionOf, checkedCodes, classify } from "./schedule-oracle-gate.ts";
import { Reached, runReach } from "./schedule-oracle-reach.ts";
import { restKinds, rests, type RestKind, type RestShape } from "./schedule-oracle-rests.ts";
import { checkModel, programOf, RaceTier, type ModelVerdict } from "./schedule-oracle.ts";

/** The model of `kind` at the root, or in a Sub-Process, whose further draws are `draws`, and then the first option of each. */
function drawn(kind: RestKind, inside: boolean, ...draws: readonly number[]): RestShape {
  const script = [restKinds.indexOf(kind), inside ? 1 : 0, ...draws];
  let next = 0;
  return rests(new Drawing((options) => { const picked = script[next] ?? 0; next += 1; assert.ok(picked < options); return picked; }));
}
const searched = (shape: RestShape): ModelVerdict => checkModel(shape.json, { depth: 0, cap: 300, total: 1_200 }, shape.scripted, runReach);
const choiceAt = (shape: RestShape, verdict: ModelVerdict, kind: Reached): number | null | undefined => verdict.prefixes.find(({ inputs }) => inputs === shape.scripted![0]!.length)?.reach?.reached.get(kind)?.choice;

/** Two lines of the drawn model that write one name. */
const racing: Readonly<Record<RestKind, readonly number[]>> = {
  [Reached.Fed]: [0, 2, 2], [Reached.Freed]: [0, 2, 2], [Reached.Outstanding]: [2, 2], [Reached.Failed]: [3],
  [Reached.Holders]: [2, 2], [Reached.Round]: [0, 2],
};

test("schedule oracle rests: a join whose lines part and meet in one closure fires in both instances at one rest, with a choice of orders, all of which agree", () => {
  const shape = drawn(Reached.Round, false, 1);
  assert.equal(admissionOf(programOf(shape.json)).code, null);
  const verdict = searched(shape);
  assert.deepEqual([verdict.tier, verdict.truncated, verdict.apart], [RaceTier.None, false, null], verdict.racing ?? "");
  // Both arrivals of each instance come in the closure that fires the join, each picked among up to four units.
  assert.equal(choiceAt(shape, verdict, Reached.Round), 4);
});

for (const kind of restKinds) {
  for (const inside of [false, true]) {
    test(`schedule oracle rests: ${inside ? "a Sub-Process" : "the root"} reaches ${kind} with a choice of orders, all of which agree`, () => {
      const shape = drawn(kind, inside);
      assert.equal(admissionOf(programOf(shape.json)).code, null);
      const verdict = searched(shape);
      assert.deepEqual([verdict.tier, verdict.truncated, verdict.apart], [RaceTier.None, false, null], verdict.racing ?? "");
      assert.ok((choiceAt(shape, verdict, kind) ?? 0) > 1, `${kind}: ${String(choiceAt(shape, verdict, kind))}`);
    });
  }
}

for (const kind of restKinds) {
  test(`schedule oracle rests: a refused model reaches ${kind} and its orders race`, () => {
    const shape = drawn(kind, false, ...racing[kind]);
    const admission = admissionOf(programOf(shape.json));
    const verdict = searched(shape);
    if (kind === Reached.Round) {
      // Both instances run the write behind the join, which admission refuses with a code the hunt leaves out.
      assert.equal(admission.code, "multiInstance.concurrentInstances");
      assert.ok(verdict.tier === RaceTier.Data || verdict.tier === RaceTier.Journal, verdict.tier);
    } else {
      assert.ok(checkedCodes.includes(admission.code ?? ""), admission.code ?? "admitted");
      assert.equal(classify(shape.json, admission, verdict).action, Action.Agree);
    }
    assert.notEqual(choiceAt(shape, verdict, kind), undefined);
  });
}
