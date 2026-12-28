/**
 * The races behind `sure-catcher-witnesses.ts` and `handler-place-witnesses.ts`, run rather than read: the queue orders of the
 * inputs of a refused model commit two results, and every one of a control's the same.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { Json } from "../../kernel/test/admission-refusal-support.ts";
import { handlerPlaceWitnesses } from "../../kernel/test/handler-place-witnesses.ts";
import { sureCatcherWitnesses } from "../../kernel/test/sure-catcher-witnesses.ts";
import { placesOf, type Places } from "./schedule-oracle-places.ts";
import { RaceTier, everyOrder, misplacedAlong, programOf } from "./schedule-oracle.ts";

for (const { name, program, stimuli, refused, races = refused !== null } of [...sureCatcherWitnesses, ...handlerPlaceWitnesses]) {
  test(`${races ? "two results" : "one result"}: ${name}`, () => {
    const { tier, truncated, misplaced } = everyOrder(programOf(program), stimuli, 1000);
    assert.equal(misplaced, null);
    assert.equal(tier, races ? RaceTier.Data : RaceTier.None);
    if (!races) assert.equal(truncated, false);
  });
}

/**
 * The rule as the order check read it until 2026-12-28, that a compensation handler runs in the Sub-Process that declares it: of the
 * throws that may begin it only those in that Sub-Process.
 */
function declaredPlaces(json: Json): Places {
  const places = placesOf(programOf(json));
  const parents = new Map((json.elements as Json[]).map((element) => {
    const { id, parent } = (Object.values(element)[0] as Json).header as Readonly<{ id: string; parent: string | null }>;
    return [id, parent] as const;
  }));
  const liesIn = (id: string, scope: string | null): boolean => {
    for (let at = parents.get(id) ?? null; ; at = parents.get(at) ?? null) { if (at === scope) return true; if (at === null) return false; }
  };
  return new Map([...places].map(([id, place]) =>
    [id, place.handles ? { handles: true, around: place.around?.filter((thrower) => liesIn(thrower, parents.get(id) ?? null)) ?? null } : place] as const));
}

/** The one handler whose throw does stand in the Scope that declares it. */
const beginsInside = "a handler that wakes a catch of the Scope its throw stands in, before what follows that Scope";

for (const { name, program, stimuli } of handlerPlaceWitnesses) {
  test(`one order tells whether the handler runs where it is declared: ${name}`, () => {
    const decoded = programOf(program);
    const wrong = misplacedAlong(decoded, stimuli, declaredPlaces(program));
    assert.equal(wrong.length === 0, name === beginsInside, wrong.join("; "));
    assert.ok(wrong.every((breach) => breach.startsWith("the handler V that Q began")), wrong.join("; "));
    assert.deepEqual(misplacedAlong(decoded, stimuli, placesOf(decoded)), []);
  });
}
