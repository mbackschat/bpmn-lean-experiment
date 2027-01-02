/**
 * The races behind `record-race-witnesses.ts`, run rather than read: every queue order of the inputs of a refused model commits
 * two results, and those of its twin one, which admission refuses too where it finds no order for it (`races: false`). The shapes of `schedule-oracle-records.ts` draw their subjects at random; these
 * are the fixed ones.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { boundary, compensationTrigger, end, gateway, literalValue, mapping, scope, start, throwing, variable } from "../../kernel/test/admission-refusal-support.ts";
import { along, begun, done, modelOf, user } from "../../kernel/test/occurrence-race-witnesses.ts";
import { recordWitnesses, toldPairs } from "../../kernel/test/record-race-witnesses.ts";
import { undoing } from "./schedule-oracle-chains.ts";
import { RaceTier, everyOrder, programOf, waitsAfter } from "./schedule-oracle.ts";

/** Bounds the queue orders of one model; a race shows within the first, and a control's are counted in full. */
const orders = 1500;

for (const { name, program, stimuli, refused, races = refused !== null } of recordWitnesses) {
  test(`${races ? "two results" : "one result"}: ${name}`, () => {
    const { tier, misplaced } = everyOrder(programOf(program), stimuli, orders);
    assert.deepEqual([tier, misplaced], [races ? RaceTier.Data : RaceTier.None, null]);
  });
}

// Every order runs these alike, so only the handlers a run begins show what the refusal prevents.
for (const { name, program, stimuli, refusals, open, conservative = false } of toldPairs) {
  test(`${refusals.length === 0 || conservative ? "the later handler first" : "a handler too early"}: ${name}`, () => {
    assert.equal(everyOrder(programOf(program), stimuli, orders).tier, RaceTier.None);
    assert.deepEqual(waitsAfter(program, stimuli).map(({ id }) => id.elementId).filter((id) => id.endsWith("h")).sort(), open);
  });
}

// `U` lets `P` complete a second time once the throw has begun `Ah`. What `P` read then says nothing of the run being undone.
test("the data tell the handlers' order by what each Activity read before the throw, though one completes again since", () => {
  const telling = (id: string) => [
    scope(id, "embedded", {}, {
      compensationHandlers: [`${id}h`], boundaries: [boundary(`${id}b`, compensationTrigger, { interrupting: false })],
      outputs: [mapping(`before${id}`, variable("last")), mapping("last", literalValue({ kind: "string", value: id }))],
    }), start(`${id}s`, null, [], id), end(`${id}x`, "none", id), user(`${id}h`, null, { forCompensation: true, incoming: [], outgoing: [] })];
  const model = modelOf([start("S"), ...["B", "P", "A"].flatMap(telling), gateway("F", "parallel"), ...["T", "U", "W", "V"].map((id) => user(id)),
    gateway("X", { exclusive: { candidates: ["X_P"], default: null } }), gateway("J", "parallel"),
    throwing("Q", { compensation: { payload: { activity: null, waitForCompletion: true } } }), end("E")],
  along("S>B B>F F>T F>U F>W T>X U>X X>P P>J W>J J>A A>V V>Q Q>E Bs>Bx Ps>Px As>Ax"), ["last", "beforeA", "beforeB", "beforeP"]);
  const first = { ...begun, variables: [{ name: "last", value: { kind: "string", value: "none" } }] };
  assert.deepEqual(undoing(model, [first, ...["W", "T", "V", "U", "Ah", "Ph"].map((id) => done(id))]), { begun: 3, wrong: null });
});
