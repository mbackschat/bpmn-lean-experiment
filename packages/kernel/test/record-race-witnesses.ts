/**
 * Models in which one input completes two compensable Activities and a later Compensation throw begins both handlers, each with
 * the inputs that reach it and with the twin in which no input completes both (external review of 2026-12-24). A path leads from
 * either Activity to the other, which orders two records of different closures; those of one closure only the program's structure
 * orders. `admission-refusals-compensation-order.test.ts` holds the refusals, and
 * `packages/differential/test/schedule-oracle-records.test.ts` that each refused model races.
 */
import {
  activity, boundary, catchEvent, compensationTrigger, end, flow, gateway, hears, scope, start, throwing, throws,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";
import { compensateAll } from "./compensation-support.ts";
import { along, begun, callOf, done, modelOf, present, processOf, user, writes, type OccurrenceWitness } from "./occurrence-race-witnesses.ts";

const marked: Json = { forCompensation: true, incoming: [], outgoing: [] };
const compensable = (id: string): Json => ({ compensationHandlers: [`${id}h`], boundaries: [boundary(`${id}b`, compensationTrigger, { interrupting: false })] });

/** `Ah` throws the Signal a boundary in `Bh` hears, so it finds that boundary only where `Bh` began first. */
const handlers: Json[] = [
  scope("Ah", "embedded", {}, marked), start("AhS", null, [], "Ah"), throwing("Y", throws("Told"), "Ah"), user("H", "Ah"), end("AhE", "none", "Ah"),
  scope("Bh", "embedded", {}, marked), start("BhS", null, [], "Bh"), user("C", "Bh", { boundaries: [boundary("N", hears("Told"), { interrupting: false })] }),
  user("D", "Bh"), end("BhE", "none", "Bh"),
];

/**
 * `S` forks into `U`, whose way on ends in the Compensation throw `Q`, and into whatever `begins` names of `A` and `B`; each leads
 * through a Gateway to the other, on a condition that never holds, or ends.
 */
const mutual = (name: string, refused: string | null, parts: Json[], flows: string, begins: string, stimuli: Json[], processes: Json[] = []): OccurrenceWitness => {
  const never: Json = { simpleBoolean: { body: { isPresent: { name: "never" } } } };
  const choice = (id: string, other: string): Json => gateway(`${id}g`, { exclusive: { candidates: [`${id}g_${other}`], default: `${id}g_${id}e` } });
  return {
    name, refused, stimuli,
    program: modelOf([start("S"), gateway("F", "parallel"), user("U"), user("V"), throwing("Q", compensateAll), end("E"), ...parts, choice("A", "B"), end("Ae"), choice("B", "A"), end("Be"), ...handlers],
      [...along(`S>F F>U V>Q Q>E ${begins} A>Ag Ag>Ae B>Bg Bg>Be AhS>Y Y>H H>AhE BhS>C C>BhE N>D D>BhE ${flows}`), flow("Ag_B", "Ag", "B", never), flow("Bg_A", "Bg", "A", never)],
      ["go", "never"], processes),
  };
};
const held = (id: string, waits: Json, before = ""): readonly [Json[], string] => [
  [scope(id, "embedded", {}, compensable(id)), start(`${id}s`, null, [], id), ...(before === "" ? [] : [user(before, id)]), waits, end(`${id}x`, "none", id)],
  before === "" ? `${id}s>${id}w ${id}w>${id}x` : `${id}s>${before} ${before}>${id}w ${id}w>${id}x`,
];
const unordered = "compensation.unorderedDependency";

/** One Signal resumes the catch that `A` and, where `both`, `B` wait at, so one closure completes the two. */
const signalled = (both: boolean): OccurrenceWitness => {
  const [a, aFlows] = held("A", catchEvent("Aw", hears("Go"), [], "A"));
  const [b, bFlows] = held("B", both ? catchEvent("Bw", hears("Go"), [], "B") : user("Bw", "B"));
  return mutual(`two dependent Sub-Processes of which one Signal ends ${both ? "both" : "one"}`, both ? unordered : null, [throwing("X", throws("Go")), ...a, ...b],
    `U>X X>V ${aFlows} ${bFlows}`, "F>A F>B", [begun, ...(both ? [] : [done("Bw")]), done("U"), done("V")]);
};

/** One variable command makes true the Conditional that `A` and, where `both`, `B` wait at. */
const written = (both: boolean): OccurrenceWitness => {
  const [a, aFlows] = held("A", catchEvent("Aw", present("go"), [], "A"), "Ap");
  const [b, bFlows] = held("B", both ? catchEvent("Bw", present("go"), [], "B") : user("Bw", "B"), "Bp");
  return mutual(`two dependent Sub-Processes of which one variable command ends ${both ? "both" : "one"}`, both ? unordered : null, [...a, ...b],
    `U>V ${aFlows} ${bFlows}`, "F>A F>B", [begun, done("Ap"), done("Bp"), writes("U", ["go"]), ...(both ? [] : [done("Bw")]), done("U"), done("V")]);
};

/** The User Task that ends `A` leads on to `B`, which runs through: as a Sub-Process `A` surely waits again, a Call's process no structure shows. */
const continued = (called: boolean): OccurrenceWitness => {
  const process = processOf("L", [start("LS"), user("LU"), end("LE")], "LS>LU LU>LE");
  const [scoped, scopedFlows] = held("A", user("Aw", "A"));
  const [b, bFlows] = held("B", activity("Bw", "manual", {}, "B"));
  const name = `a ${called ? "Call" : "Sub-Process"} whose completion leads to a Sub-Process that runs through`;
  const [a, aFlows] = called ? [[callOf("A", "L", compensable("A")), ...process.elements], process.flows] : [scoped, scopedFlows];
  const taken = mutual(name, called ? unordered : null, [...a, ...b], `U>V ${aFlows} ${bFlows}`, "F>A", [begun, called ? { ...done("LU"), occurrence: { processInstanceId: "call:1:I:1:A:1", elementId: "LU", activation: 1 } } : done("Aw"), done("U"), done("V")], called ? [process.process] : []);
  // This run takes the way from `A` to `B`.
  const program = taken.program as { flows: Array<Json & { id: string }> };
  return { ...taken, program: { ...program, flows: program.flows.map((each) => each.id === "Ag_B" ? flow("Ag_B", "Ag", "B", { simpleBoolean: { body: { literal: { value: true } } } }) : each) } };
};

/**
 * One Signal or, where `byWrite`, one variable command ends `both` open occurrences of `B`, whose handler throws the Signal its own
 * boundary hears. A loop leads from `B` back to it, which orders one occurrence after another and never two open at once.
 */
const reopened = (byWrite: boolean) => (both: boolean): OccurrenceWitness => {
  const never: Json = { simpleBoolean: { body: { isPresent: { name: "never" } } } };
  return {
    name: `two occurrences of one looping Sub-Process of which one ${byWrite ? "variable command" : "Signal"} ends ${both ? "both" : "the only one"}`,
    refused: both ? "flow.concurrentInterference" : null,
    stimuli: [begun, done("P"), done("Bp"), ...(both ? [done("Bp", 2)] : []), ...(byWrite ? [writes("U", ["go"])] : []), done("U"), done("V")],
    program: modelOf([
      start("S"), gateway("F", "parallel"), user("U"), user("V"), user("P"), ...(both ? [] : [end("Pe")]),
      ...(byWrite ? [] : [throwing("X", throws("Go"))]), throwing("Q", compensateAll), end("E"),
      scope("B", "embedded", {}, compensable("B")), start("Bs", null, [], "B"), user("Bp", "B"), catchEvent("Bw", byWrite ? present("go") : hears("Go"), [], "B"), end("Bx", "none", "B"),
      gateway("Bg", { exclusive: { candidates: ["Bg_B"], default: "Bg_Be" } }), end("Be"),
      scope("Bh", "embedded", {}, marked), start("BhS", null, [], "Bh"), throwing("Y", throws("Told"), "Bh"),
      user("C", "Bh", { boundaries: [boundary("N", hears("Told"), { interrupting: false })] }), user("D", "Bh"), end("BhE", "none", "Bh"),
    ], [...along(`S>F F>U F>P F>B ${both ? "P>B" : "P>Pe"} ${byWrite ? "U>V" : "U>X X>V"} V>Q Q>E Bs>Bp Bp>Bw Bw>Bx B>Bg Bg>Be BhS>Y Y>C C>BhE N>D D>BhE`), flow("Bg_B", "Bg", "B", never)], ["go", "never"]),
  };
};

export const recordWitnesses: readonly OccurrenceWitness[] =
  [signalled, written, continued, reopened(false), reopened(true)].flatMap((witness) => [witness(true), witness(false)]);
