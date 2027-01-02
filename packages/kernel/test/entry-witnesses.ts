/**
 * Models whose race lies in what the entry of an instance begins, an Event Sub-Process on a condition that holds already among
 * it: the instances of a parallel loop begin different work, and which of them runs first is no input's to say (review of
 * 2026-12-28). Each control lets the instances meet nowhere. `admission-entries.test.ts` holds the refusals, and
 * `packages/differential/test/schedule-oracle-entries.test.ts` that each refused model races.
 */
import {
  boundary, catchEvent, duration, end, eventSubProcess, gateway, hears, loop, scope, start, throwing, throws,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";
import { along, begun, modelOf, says, user, type OccurrenceWitness } from "./occurrence-race-witnesses.ts";

const concurrent = "multiInstance.concurrentInstances";
const listed: Json = { ...begun, variables: [{ name: "items", value: { kind: "list", value: ["go", "stay"].map((value) => ({ kind: "string", value })) } }] };
const looped = (over: Json = {}): Json => ({ multiInstance: loop({ outputDataItem: null, ...over }) });

/** The Event Sub-Process `N` of `P`, which interrupts the instance whose item is `go` as it is entered, around `inner`. */
const onGo = (...inner: Json[]): Json[] => {
  const goes = says("item", "go");
  return [scope("N", eventSubProcess(goes, true), {}, {}, "P"), start("NS", goes, [], "N"), ...inner];
};

const thrown = (mode: string): OccurrenceWitness => ({
  name: `an instance's Conditional Event Sub-Process, which throws the Signal a sibling of the ${mode} loop hears`,
  program: modelOf([
    start("S"), scope("P", "embedded", {}, looped({ mode })), end("E"),
    start("Ps", null, [], "P"), user("U", "P", { boundaries: [boundary("b", hears("Go"), { interrupting: false })] }), end("Pe", "none", "P"), user("B", "P"), end("Be", "none", "P"),
    ...onGo(throwing("NT", throws("Go"), "N"), user("NU", "N"), end("Ne", "none", "N")),
  ], along("S>P P>E Ps>U U>Pe b>B B>Be NS>NT NT>NU NU>Ne"), ["items"]),
  stimuli: [listed], refused: mode === "parallel" ? concurrent : null,
});

/**
 * The instance `go` completes in `N`, which ends the loop, before or after `stay` throws `Go`. The start of `N`, open once per
 * instance, is held against itself wherever `N` may complete one, so that check refuses the model too.
 */
const completing: OccurrenceWitness = {
  name: "an instance that its Conditional Event Sub-Process completes as it is entered, under a completion condition",
  program: modelOf([
    start("S"), gateway("F", "parallel"), catchEvent("K", hears("Go")), user("KU"), end("Ke"),
    scope("P", "embedded", {}, looped({ completionCondition: { simpleBoolean: { body: { isPresent: { name: "items" } } } } })), end("E"),
    start("Ps", null, [], "P"), throwing("T", throws("Go"), "P"), catchEvent("U", duration("PT1H"), [], "P"), end("Pe", "none", "P"), ...onGo(end("Ne", "none", "N")),
  ], along("S>F F>K K>KU KU>Ke F>P P>E Ps>T T>U U>Pe NS>Ne"), ["items"]),
  stimuli: [listed], refused: "flow.concurrentInterference",
};

export const entryWitnesses: readonly OccurrenceWitness[] = [thrown("parallel"), thrown("sequential"), completing];
