/**
 * The checks of `schedule-oracle-together.ts` on states whose answer is known: the kernel's own claims hold there, and each claim made
 * false for one element is found.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { end, gateway, scope, start, type Json } from "../../kernel/test/admission-refusal-support.ts";
import { entryWitnesses } from "../../kernel/test/entry-witnesses.ts";
import { along, begun, modelOf, user } from "../../kernel/test/occurrence-race-witnesses.ts";
import { apartIn, begunUnnamed, claimsOf, type Claims, type Together } from "./schedule-oracle-together.ts";
import { programOf, stateAfter } from "./schedule-oracle.ts";

const inside = [scope("P", "embedded"), start("Ps", null, [], "P"), user("B", "P"), end("Pe", "none", "P"), end("Pz")];
/** `A` waits beside `B` in `P`. */
const parted = modelOf([start("S"), gateway("F", "parallel"), user("A"), end("Ae"), ...inside], along("S>F F>A A>Ae F>P Ps>B B>Pe P>Pz"), []);
/** Two tokens wait at `B`, each in a `P` of its own. */
const entered = modelOf([start("S"), gateway("F", "parallel"), user("A"), user("C"), ...inside], along("S>F F>A F>C A>P C>P Ps>B B>Pe P>Pz"), []);
/** `A`'s token is parked at `J` while `B` waits. */
const joined = modelOf([start("S"), gateway("F", "parallel"), user("A"), user("B"), gateway("J", "parallel"), end("Je")], along("S>F F>A F>B A>J B>J J>Je"), []);
/** One token at a time. */
const single = modelOf([start("S"), user("A"), ...inside], along("S>A A>P Ps>B B>Pe P>Pz"), []);
/** Two instances of `P`, one of which its Event Sub-Process `N` interrupts as it is entered. */
const looped = entryWitnesses[0]!;

const complete = (elementId: string): Json => ({ kind: "command", occurrence: { processInstanceId: "I", elementId, activation: 1 }, action: { kind: "completeUserTask", values: [] }, conditionChoices: [] });
const falsified = (claims: Claims, id: string, wrong: Partial<Together>): Claims => (asked) => {
  const told = claims(asked);
  return asked === id && told !== null ? { ...told, ...wrong } : told;
};
const without = (names: ReadonlySet<string>, name: string): ReadonlySet<string> => new Set([...names].filter((other) => other !== name));

const rows: ReadonlyArray<readonly [name: string, program: Json, stimuli: readonly Json[], id: string, wrong: (told: Together) => Partial<Together>, breach: string | null]> = [
  ["two tokens of a split beside each other", parted, [begun], "A", ({ beside }) => ({ beside: without(beside, "B") }), "stand beside each other, the rule says never"],
  ["a second token in the level", parted, [begun], "A", () => ({ alone: true }), "stand, the rule says one of them stands alone in its level"],
  ["an element two tokens begin", entered, [begun, complete("A"), complete("C")], "B", () => ({ once: true }), "stand, the rule says once"],
  ["an arrival parked at a join", joined, [begun, complete("A")], "J", () => ({ once: true, beside: new Set() }), null],
  ["an arrival parked at a join in the level of a second token", joined, [begun, complete("A")], "J", () => ({ alone: true }), "stand, the rule says one of them stands alone in its level"],
  ["a Scope and what runs in it", single, [begun, complete("A")], "P", () => ({ beside: new Set() }), null],
  ["the instances of a loop in their body", looped.program, looped.stimuli, "P", () => ({ beside: new Set() }), null],
];

const read = (program: Json, stimuli: readonly Json[]): Readonly<{ claims: Claims; state: NonNullable<ReturnType<typeof stateAfter>> }> => ({ claims: claimsOf(programOf(program)), state: stateAfter(programOf(program), stimuli)! });

for (const [name, program, stimuli, id, wrong, breach] of rows) {
  test(`schedule oracle together: ${name}`, () => {
    const { claims, state } = read(program, stimuli);
    assert.deepEqual(apartIn(programOf(program), claims, state), []);
    const found = apartIn(programOf(program), falsified(claims, id, wrong(claims(id)!)), state);
    if (breach === null) assert.deepEqual(found, []);
    else assert.ok(found.length > 0 && found.every((told) => told.endsWith(breach)), found.join("; "));
  });
}

test("schedule oracle together: an entry that begins what its rule leaves out", () => {
  const { claims, state } = read(looped.program, looped.stimuli);
  const program = programOf(looped.program);
  assert.deepEqual(begunUnnamed(program, claims, state), []);
  assert.deepEqual(begunUnnamed(program, falsified(claims, "P", { begins: without(claims("P")!.begins, "N") }), state), ["N began in P, whose entry the rule says does not begin it"]);
});
