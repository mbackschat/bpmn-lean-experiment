/**
 * Models in which one input completes two compensable Activities and a later Compensation throw begins both handlers, each with
 * the inputs that reach it and with the twin in which no input completes both (external review of 2026-12-24). A path leads from
 * either Activity to the other, which orders two records of different closures; those of one closure only the program's structure
 * orders. Or the records of one throw stand in several compensation runs, or one input completes several Activities a walk from that
 * input does not show (the review's second answer). `admission-refusals-compensation-order.test.ts` holds the refusals, and
 * `packages/differential/test/schedule-oracle-records.test.ts` that each refused model races, but those marked `races: false`.
 */
import {
  activity, boundary, catchEvent, compensationTrigger, end, eventSubProcess, flow, gateway, hears, loop, scope, start, throwing, throws, writer,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";
import { compensateAll } from "./compensation-support.ts";
import { along, begun, callOf, done, modelOf, present, processOf, user, writes, type OccurrenceWitness } from "./occurrence-race-witnesses.ts";

/** A condition no input makes true: nothing writes the name it reads. */
const never: Json = { simpleBoolean: { body: { isPresent: { name: "never" } } } };
const marked: Json = { forCompensation: true, incoming: [], outgoing: [] };
const compensable = (id: string): Json => ({ compensationHandlers: [`${id}h`], boundaries: [boundary(`${id}b`, compensationTrigger, { interrupting: false })] });

/** `Ah` throws the Signal a boundary in `Bh` hears, so it finds that boundary only where `Bh` began first. */
const crossed = (around: string | null = null): Json[] => [
  scope("Ah", "embedded", {}, marked, around), start("AhS", null, [], "Ah"), throwing("Y", throws("Told"), "Ah"), user("H", "Ah"), end("AhE", "none", "Ah"),
  scope("Bh", "embedded", {}, marked, around), start("BhS", null, [], "Bh"), user("C", "Bh", { boundaries: [boundary("N", hears("Told"), { interrupting: false })] }),
  user("D", "Bh"), end("BhE", "none", "Bh"),
];
const crossedFlows = "AhS>Y Y>H H>AhE BhS>C C>BhE N>D D>BhE";

/** `Bh` throws the Signal its own boundary hears, so two runs of it, and only two, meet each other's boundary. */
const meeting = (around: string | null = null): Json[] => [
  scope("Bh", "embedded", {}, marked, around), start("BhS", null, [], "Bh"), throwing("Y", throws("Told"), "Bh"),
  user("C", "Bh", { boundaries: [boundary("N", hears("Told"), { interrupting: false })] }), user("D", "Bh"), end("BhE", "none", "Bh"),
];
const meetingFlows = "BhS>Y Y>C C>BhE N>D D>BhE";

/**
 * `S` forks into `U`, whose way on ends in the Compensation throw `Q`, and into whatever `begins` names of `A` and `B`; each leads
 * through a Gateway to the other, on a condition that never holds, or ends.
 */
const mutual = (name: string, races: boolean, parts: Json[], flows: string, begins: string, stimuli: Json[], processes: Json[] = []): OccurrenceWitness => {
  const choice = (id: string, other: string): Json => gateway(`${id}g`, { exclusive: { candidates: [`${id}g_${other}`], default: `${id}g_${id}e` } });
  return {
    name, refused, ...(races ? {} : { races }), stimuli,
    program: modelOf([start("S"), gateway("F", "parallel"), user("U"), user("V"), throwing("Q", compensateAll), end("E"), ...parts, choice("A", "B"), end("Ae"), choice("B", "A"), end("Be"), ...crossed()],
      [...along(`S>F F>U V>Q Q>E ${begins} A>Ag Ag>Ae B>Bg Bg>Be ${crossedFlows} ${flows}`), flow("Ag_B", "Ag", "B", never), flow("Bg_A", "Bg", "A", never)],
      ["go", "never"], processes),
  };
};
const held = (id: string, waits: Json, before = ""): readonly [Json[], string] => [
  [scope(id, "embedded", {}, compensable(id)), start(`${id}s`, null, [], id), ...(before === "" ? [] : [user(before, id)]), waits, end(`${id}x`, "none", id)],
  before === "" ? `${id}s>${id}w ${id}w>${id}x` : `${id}s>${before} ${before}>${id}w ${id}w>${id}x`,
];
/** Both where one input completes the two, and where none does: a second token moves on their level, so admission trusts no order. */
const refused = "flow.concurrentInterference";

/** One Signal resumes the catch that `A` and, where `both`, `B` wait at, so one closure completes the two. */
const signalled = (both: boolean): OccurrenceWitness => {
  const [a, aFlows] = held("A", catchEvent("Aw", hears("Go"), [], "A"));
  const [b, bFlows] = held("B", both ? catchEvent("Bw", hears("Go"), [], "B") : user("Bw", "B"));
  return mutual(`two dependent Sub-Processes of which one Signal ends ${both ? "both" : "one"}`, both, [throwing("X", throws("Go")), ...a, ...b],
    `U>X X>V ${aFlows} ${bFlows}`, "F>A F>B", [begun, ...(both ? [] : [done("Bw")]), done("U"), done("V")]);
};

/** One variable command makes true the Conditional that `A` and, where `both`, `B` wait at. */
const written = (both: boolean): OccurrenceWitness => {
  const [a, aFlows] = held("A", catchEvent("Aw", present("go"), [], "A"), "Ap");
  const [b, bFlows] = held("B", both ? catchEvent("Bw", present("go"), [], "B") : user("Bw", "B"), "Bp");
  return mutual(`two dependent Sub-Processes of which one variable command ends ${both ? "both" : "one"}`, both, [...a, ...b],
    `U>V ${aFlows} ${bFlows}`, "F>A F>B", [begun, done("Ap"), done("Bp"), writes("U", ["go"]), ...(both ? [] : [done("Bw")]), done("U"), done("V")]);
};

/** The User Task that ends `A` leads on to `B`, which runs through: as a Sub-Process `A` surely waits again, a Call's process no structure shows. */
const continued = (called: boolean): OccurrenceWitness => {
  const process = processOf("L", [start("LS"), user("LU"), end("LE")], "LS>LU LU>LE");
  const [scoped, scopedFlows] = held("A", user("Aw", "A"));
  const [b, bFlows] = held("B", activity("Bw", "manual", {}, "B"));
  const name = `a ${called ? "Call" : "Sub-Process"} whose completion leads to a Sub-Process that runs through`;
  const [a, aFlows] = called ? [[callOf("A", "L", compensable("A")), ...process.elements], process.flows] : [scoped, scopedFlows];
  const taken = mutual(name, called, [...a, ...b], `U>V ${aFlows} ${bFlows}`, "F>A", [begun, called ? { ...done("LU"), occurrence: { processInstanceId: "call:1:I:1:A:1", elementId: "LU", activation: 1 } } : done("Aw"), done("U"), done("V")], called ? [process.process] : []);
  // This run takes the way from `A` to `B`.
  const program = taken.program as { flows: Array<Json & { id: string }> };
  return { ...taken, program: { ...program, flows: program.flows.map((each) => each.id === "Ag_B" ? flow("Ag_B", "Ag", "B", { simpleBoolean: { body: { literal: { value: true } } } }) : each) } };
};

/**
 * One Signal or, where `byWrite`, one variable command ends `both` open occurrences of `B`, whose handler throws the Signal its own
 * boundary hears. A loop leads from `B` back to it, which orders one occurrence after another and never two open at once.
 */
const reopened = (byWrite: boolean) => (both: boolean): OccurrenceWitness => {
  return {
    name: `two occurrences of one looping Sub-Process of which one ${byWrite ? "variable command" : "Signal"} ends ${both ? "both" : "the only one"}`,
    refused, ...(both ? {} : { races: both }),
    stimuli: [begun, done("P"), done("Bp"), ...(both ? [done("Bp", 2)] : []), ...(byWrite ? [writes("U", ["go"])] : []), done("U"), done("V")],
    program: modelOf([
      start("S"), gateway("F", "parallel"), user("U"), user("V"), user("P"), ...(both ? [] : [end("Pe")]),
      ...(byWrite ? [] : [throwing("X", throws("Go"))]), throwing("Q", compensateAll), end("E"),
      scope("B", "embedded", {}, compensable("B")), start("Bs", null, [], "B"), user("Bp", "B"), catchEvent("Bw", byWrite ? present("go") : hears("Go"), [], "B"), end("Bx", "none", "B"),
      gateway("Bg", { exclusive: { candidates: ["Bg_B"], default: "Bg_Be" } }), end("Be"),
      ...meeting(),
    ], [...along(`S>F F>U F>P F>B ${both ? "P>B" : "P>Pe"} ${byWrite ? "U>V" : "U>X X>V"} V>Q Q>E Bs>Bp Bp>Bw Bw>Bx B>Bg Bg>Be ${meetingFlows}`), flow("Bg_B", "Bg", "B", never)], ["go", "never"]),
  };
};

const through = (id: string): Json[] => [scope(id, "embedded", {}, compensable(id)), start(`${id}s`, null, [], id), end(`${id}x`, "none", id)];
const items = { name: "items", value: { kind: "list", value: ["i0", "i1"].map((value) => ({ kind: "string", value })) } };
const each = (mode = "parallel"): Json => ({ multiInstance: loop({ mode, outputDataItem: null }) });

/**
 * A token waits at the Inclusive join `J` until `T` completes, which takes the other token through `A` past `J`: `J` then fires with
 * no arrival, so that one input completes `A` and `B`. Or `A` leads to `B` on one token's path, which orders the two.
 */
const parked = (races: boolean): OccurrenceWitness => {
  const untaken: Json = { simpleBoolean: { body: { literal: { value: false } } } };
  const name = races ? "two Sub-Processes of which a parked Inclusive join begins one as the other completes" : "two Sub-Processes one token completes one after the other";
  const ends = [start("S"), user("T"), user("V"), throwing("Q", compensateAll), end("E"), ...through("A"), ...through("B"), ...crossed()];
  if (!races) return { name, refused: null, stimuli: [begun, done("T"), done("V")], program: modelOf(ends, along(`S>T T>A A>B B>V V>Q Q>E As>Ax Bs>Bx ${crossedFlows}`), []) };
  return {
    name, refused, stimuli: [begun, done("T"), done("V")],
    program: modelOf([...ends, gateway("F", "parallel"), gateway("J", { inclusive: { candidates: [], default: null } }), user("L"), end("Az"), end("Bz"),
      gateway("X", { exclusive: { candidates: ["X_L"], default: "X_A" } }), gateway("Ag", { exclusive: { candidates: ["Ag_B"], default: "Ag_Az" } }), gateway("Bg", { exclusive: { candidates: ["Bg_A"], default: "Bg_Bz" } })],
      [...along(`S>F F>J F>T F>V V>Q Q>E T>X X>A L>J J>B A>Ag Ag>Az B>Bg Bg>Bz As>Ax Bs>Bx ${crossedFlows}`), flow("X_L", "X", "L", untaken), flow("Ag_B", "Ag", "B", untaken), flow("Bg_A", "Bg", "A", untaken)], []),
  };
};

/** One variable command ends every instance of `B` after its User Task, or each instance ends at a User Task of its own. */
const resumed = (races: boolean): OccurrenceWitness => ({
  name: `the instances of a parallel Sub-Process that ${races ? "one variable command ends" : "each end at a User Task"} after their first wait`, refused: races ? refused : null,
  stimuli: [{ ...begun, variables: [items] }, done("Bp"), done("Bp", 2), ...(races ? [writes("Bw", ["go"])] : [done("Bw"), done("Bw", 2)]), done("V")],
  program: modelOf([start("S"), scope("B", "embedded", {}, { ...compensable("B"), ...each() }), start("Bs", null, [], "B"), user("Bp", "B"),
    races ? catchEvent("Bw", present("go"), [], "B") : user("Bw", "B"), end("Bx", "none", "B"), user("V"), throwing("Q", compensateAll), end("E"), ...meeting()],
    along(`S>B B>V V>Q Q>E Bs>Bp Bp>Bw Bw>Bx ${meetingFlows}`), ["go", "items"]),
});

/** `inside` in the Sub-Process `M`, parallel where `parallel`, which the Compensation Event Sub-Process of the Scope `O` around it compensates. */
const within = (parallel: boolean, inside: Json[], ways: Json[], processes: Json[] = []): Json =>
  modelOf([start("S"), scope("O", "embedded", {}, { compensationHandlers: ["OH"] }), start("Os", null, [], "O"), end("Oe", "none", "O"),
    scope("M", "embedded", {}, parallel ? each() : {}, "O"), start("Ms", null, [], "M"), ...inside, end("Me", "none", "M"),
    scope("OH", eventSubProcess(compensationTrigger, true), {}, {}, "O"), start("OHs", compensationTrigger, [], "OH"), throwing("OQ", compensateAll, "OH"), end("OHe", "none", "OH"),
    user("V"), throwing("Q", compensateAll), end("E")],
    [...ways, ...along("S>O Os>M M>Oe O>V V>Q Q>E OHs>OQ OQ>OHe")], ["go", "item", "items"], processes);

/**
 * `O`'s Compensation Event Sub-Process compensates `M`, whose instances one variable command ends: each instance's records are a group
 * with a run of its own, so nothing orders `A` of the first instance and `B` of the second, which a path joins both ways, or `B` of
 * both. A plain `M` leaves its records in one run.
 */
const grouped = (two: boolean) => (races: boolean): OccurrenceWitness => {
  const names = two ? ["A", "B"] : ["B"];
  const choice = (id: string, other: string, taken: Json): Json[] => [gateway(`${id}g`, { exclusive: { candidates: [`${id}g_${other}`], default: `${id}g_W` } }, {}, "M"),
    flow(`${id}g_${other}`, `${id}g`, other, taken), ...along(`${id}>${id}g ${id}g>W`)];
  const value = (body: Json): Json => ({ simpleBoolean: { body } });
  // A plain `M` takes the way from `A` to `B`; an instance takes `A` for the first item, `B` for the other.
  const routed = [...choice("A", "B", value({ literal: { value: !races } })), ...choice("B", "A", value({ literal: { value: false } })),
    ...(races ? [gateway("G", { exclusive: { candidates: ["G_A"], default: "G_B" } }, {}, "M"), flow("G_A", "G", "A", value({ stringEquals: { name: "item", value: "i0" } })), ...along("Ms>G G>B")] : along("Ms>A"))];
  const [gates, ways] = two ? [routed.filter((part) => !("source" in part)), routed.filter((part) => "source" in part)] : [[], along("Ms>B B>W")];
  const inside = [...names.map((id) => user(id, "M", compensable(id))), ...gates];
  return {
    name: `the User Task${two ? "s" : ""} of a ${races ? "parallel" : "plain"} Sub-Process ${two ? "that a path joins both ways" : "alone"}, compensated in ${races ? "a run per instance" : "one run"}`,
    refused: races ? refused : null,
    stimuli: [{ ...begun, variables: [items] }, ...names.flatMap((id) => (races && !two ? [done(id), done(id, 2)] : [done(id)])), writes("W", ["go"]), done("V")],
    program: within(races, [...inside, catchEvent("W", present("go"), [], "M"), ...(two ? crossed("M") : meeting("M"))],
      [...ways, ...along(`W>Me ${two ? crossedFlows : meetingFlows}`)]),
  };
};

/**
 * Each instance of `M` calls the process `L`: the first called instance waits for `Go`, which the second throws as it ends, so one
 * closure completes both instances of `M`.
 */
const groupedCalls = (races: boolean): OccurrenceWitness => {
  const called = (index: number): Json => ({ processInstanceId: `call:1:I:1:K:${String(index)}`, elementId: "LU", activation: 1 });
  const go = (index: number): Json[] => [{ ...writes("LU", ["go"]), occurrence: called(index) }, { ...done("LU"), occurrence: called(index) }];
  const process = processOf("L", [start("LS"), user("LU"), gateway("LG", { exclusive: { candidates: ["LG_LT"], default: "LG_LW" } }), catchEvent("LW", hears("Go")), throwing("LT", throws("Go")), end("Lw"), end("Lt")], "");
  return {
    name: `the User Task of a ${races ? "parallel" : "plain"} Sub-Process whose ${races ? "instances wait" : "one run waits"} in a called process`, refused: races ? refused : null,
    stimuli: [{ ...begun, variables: [items] }, done("B"), ...(races ? [done("B", 2), { ...done("LU"), occurrence: called(1) }, ...go(2)] : go(1)), done("V")],
    program: within(races, [user("B", "M", compensable("B")), callOf("K", "L", {}, "M"), ...meeting("M"), ...process.elements],
      [...along(`Ms>B B>K K>Me ${meetingFlows} LS>LU LU>LG LG>LW LW>Lw LT>Lt`), flow("LG_LT", "LG", "LT", { simpleBoolean: { body: { isPresent: { name: "go" } } } })],
      [{ ...process.process, variables: ["go"] }]),
  };
};

/**
 * `B`, a Multi-Instance User Task without an item, completes as it begins, and `W` sends the one token back to it once, so the start
 * completes it twice. Where a User Task stands on the way back, each completion takes an input.
 */
const revisited = (mode: string) => (races: boolean): OccurrenceWitness => {
  const [written, inner] = writer("W", "go", "W");
  return {
    name: `a ${mode} Multi-Instance User Task without an item one token visits twice ${races ? "in one closure" : "with a wait between"}`, refused: races ? refused : null,
    stimuli: [{ ...begun, variables: [{ name: "items", value: { kind: "list", value: [] } }] }, ...(races ? [] : [done("P")]), done("V")],
    program: modelOf([start("S"), user("B", null, { ...compensable("B"), multiInstance: loop({ mode }) }), gateway("G", { exclusive: { candidates: ["G_V"], default: "G_W" } }),
      ...written, ...(races ? [] : [user("P")]), user("V"), throwing("Q", compensateAll), end("E"), ...meeting()],
      [...along(`S>B B>G G>W ${races ? "W>B" : "W>P P>B"} V>Q Q>E ${meetingFlows}`), ...inner, flow("G_V", "G", "V", { simpleBoolean: { body: { isPresent: { name: "go" } } } })], ["go", "items"]),
  };
};

export const recordWitnesses: readonly OccurrenceWitness[] =
  [signalled, written, continued, reopened(false), reopened(true), parked, resumed, grouped(true), grouped(false), groupedCalls, revisited("parallel"), revisited("sequential")].flatMap((witness) => [witness(true), witness(false)]);

/**
 * A model with every refusal of its admission: one input completes `A` and then `B`, whose handlers conflict, so their order rests
 * on the program's structure alone.
 */
export interface ClosurePair {
  readonly name: string;
  readonly program: Json;
  readonly refusals: ReadonlyArray<readonly [string, string]>;
}

/** `A` before the Multi-Instance User Task `B`, whose wait the structural order does not pass, though without an item it is none. */
const untold = (mode: string) => (races: boolean): ClosurePair => ({
  name: `a Sub-Process and a ${mode} Multi-Instance User Task after it${races ? "" : ", a Signal between them"}`,
  refusals: races ? [[refused, "Q"]] : [],
  program: modelOf([start("S"), ...through("A"), ...(races ? [] : [catchEvent("P", hears("Go"))]), user("B", null, { ...compensable("B"), multiInstance: loop({ mode }) }),
    user("V"), throwing("Q", compensateAll), end("E"), ...crossed()], along(`S>A As>Ax ${races ? "A>B" : "A>P P>B"} B>V V>Q Q>E ${crossedFlows}`), ["items"]),
});

/** `A`, whose `asyncBefore` job's run completes both, before `B`: no walk starts at a job, the walk from the start passes it. */
const deferred: ClosurePair = {
  name: "a Sub-Process marked asyncBefore and a Multi-Instance User Task after it",
  refusals: [[refused, "Q"]],
  program: modelOf([start("S"), scope("A", "embedded", {}, { ...compensable("A"), asyncBefore: true }), start("As", null, [], "A"), end("Ax", "none", "A"),
    user("B", null, { ...compensable("B"), multiInstance: loop() }), user("V"), throwing("Q", compensateAll), end("E"), ...crossed()],
    along(`S>A As>Ax A>B B>V V>Q Q>E ${crossedFlows}`), ["items"]),
};

/** `first` before `second`, the only way back through a wait: paths lead both ways, and the structure orders them one way. */
const returning = (first: string, second: string): ClosurePair => ({
  name: `${first} before ${second}, which only a wait leads back from`,
  refusals: [],
  program: modelOf([start("S"), ...through("A"), ...through("B"), gateway("G", { exclusive: { candidates: ["G_P"], default: "G_V" } }), catchEvent("P", hears("Go")),
    user("V"), throwing("Q", compensateAll), end("E"), ...crossed()],
    [...along(`S>${first} As>Ax Bs>Bx ${first}>${second} ${second}>G G>V P>${first} V>Q Q>E ${crossedFlows}`), flow("G_P", "G", "P", never)], ["never"]),
});

/**
 * An Inclusive join `J` holds the token from `F` until `A`'s path ends at `AE` instead of leading to `L`, which only then lets
 * `J` go on to `B` in the same closure, though no token arrives. `back` gives `B` an untaken way back to `A` through a Manual
 * Task, so the program's structure puts `B` first, though no dependency leads that way.
 */
const released = (back: boolean) => (waits: boolean): ClosurePair => ({
  name: `an Activity whose end releases a parked Inclusive join${back ? ", with a way back," : ""} and the Sub-Process after the join${waits ? ", a Signal between them" : ""}`,
  refusals: waits ? [] : [[back ? "compensation.repeatsInClosure" : "compensation.unorderedDependency", "A"]],
  program: modelOf([start("S"), gateway("F", "parallel"), gateway("J", { inclusive: { candidates: [], default: null } }), user("T"), ...through("A"),
    gateway("X", { exclusive: { candidates: ["X_L"], default: "X_AE" } }), end("AE"), catchEvent("L", hears("Go")), ...(waits ? [catchEvent("P", hears("Go"))] : []), ...through("B"),
    ...(back ? [gateway("G", { exclusive: { candidates: ["G_M"], default: "G_V" } }), activity("M", "manual")] : []), user("V"), throwing("Q", compensateAll), end("E"),
    user("Ah", null, marked), user("Bh", null, marked)],
    [...along(`S>F F>J F>T T>A As>Ax A>X X>AE L>J ${waits ? "J>P P>B" : "J>B"} Bs>Bx ${back ? "B>G G>V M>A" : "B>V"} V>Q Q>E`), flow("X_L", "X", "L", never),
      ...(back ? [flow("G_M", "G", "M", never)] : [])], ["never"]),
});

export const closurePairs: readonly ClosurePair[] =
  [...["parallel", "sequential"].flatMap((mode) => [untold(mode)(true), untold(mode)(false)]), deferred, returning("A", "B"), returning("B", "A"),
    ...[false, true].flatMap((back) => [released(back)(false), released(back)(true)])];
