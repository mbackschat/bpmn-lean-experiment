/**
 * Models in which one input completes two compensable Activities and a later Compensation throw begins both handlers, each with
 * the inputs that reach it and with the twin in which no input completes both (external review of 2026-12-24). A path leads from
 * either Activity to the other, which orders two records of different closures; those of one closure only the program's structure
 * orders. Or the records of one throw stand in several compensation runs, or one input completes several Activities a walk from that
 * input does not show (the review's second answer). `admission-refusals-compensation-order.test.ts` holds the refusals, and
 * `packages/differential/test/schedule-oracle-records.test.ts` that each refused model races, but those marked `races: false`.
 */
import {
  activity, boundary, catchEvent, compensationTrigger, end, eventBased, eventSubProcess, flow, gateway, hears, literalValue, loop, mapping, scope, start, throwing, throws, variable, writer,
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

/** A pair whose data tell the order its Activities completed in, with the inputs up to the throw and the handlers open then. */
export interface ToldPair extends ClosurePair {
  readonly stimuli: Json[];
  /** The later Activity's alone where the pair is admitted; of a refused one both at once, or the earlier one's first. */
  readonly open: readonly string[];
  /** A pair refused though its run undoes it in order: admission cannot tell that from the refused twin. */
  readonly conservative?: true;
}

const yes: Json = { kind: "string", value: "yes" };
/** A compensable Sub-Process that runs through `inside`: `writes` the name `x`, or keeps in `saved` what `x` held. */
const telling = (id: string, writing: boolean, inside: Json[] = []): Json[] => [
  scope(id, "embedded", {}, { ...compensable(id), outputs: [writing ? mapping("x", literalValue(yes)) : mapping("saved", variable("x"))] }),
  start(`${id}s`, null, [], id), ...inside, end(`${id}x`, "none", id)];
const throwAfter = (id: string): readonly [Json[], string] => [[user("V"), throwing("Q", compensateAll), end("E")], `${id}>V V>Q Q>E`];
const undoing = (...ids: string[]): Json[] => ids.map((id) => user(`${id}h`, null, marked));
/** The Gateway `gate`, whose way to `other` is never taken. */
const aside = (gate: string, other: string, usual: string): readonly [Json, Json[]] => [
  gateway(gate, { exclusive: { candidates: [`${gate}_${other}`], default: `${gate}_${usual}` } }), [flow(`${gate}_${other}`, gate, other, never), ...along(`${gate}>${usual}`)]];
const joining = gateway("J", { inclusive: { candidates: [], default: null } });
/** Where the program's structure puts `B` before `A`: a way back that is never taken, straight or through a Manual Task. */
const wayBack = (manual: boolean): readonly [Json[], Json[]] => {
  const [gate, ways] = aside("G", manual ? "M" : "A", "V");
  return [[gate, ...(manual ? [activity("M", "manual")] : [])], [...ways, ...along(`B>G${manual ? " M>A" : ""}`)]];
};

/**
 * The end of `T` leads the token past `J`, which lets `J` go on to `B`, and then through `A`: no way leads from `A` to `B`, yet a
 * join goes on only once the closure rests, so `B` always runs after `A` and reads what it wrote.
 */
const upstream = (manual: boolean) => (waits: boolean): ToldPair => {
  const [back, backWays] = wayBack(manual), [split, splitWays] = aside("X", "L", "A"), [thrower, throwWays] = throwAfter("G");
  return {
    name: `a Sub-Process on the way of a token that releases a parked Inclusive join and the one after the join, a ${manual ? "Manual Task on the" : "straight"} way back${waits ? ", a wait before it" : ""}`,
    refusals: waits ? [] : [["compensation.repeatsInClosure", "A"]], open: waits ? ["Bh"] : manual ? ["Ah", "Bh"] : ["Ah"],
    stimuli: [begun, done("T"), ...(waits ? [done("P")] : []), done("V")],
    program: modelOf([start("S"), gateway("F", "parallel"), joining, user("T"), user("L"), end("Az"), ...telling("A", true), ...telling("B", false), ...(waits ? [user("P")] : []),
      split, ...back, ...thrower, ...undoing("A", "B")],
      [...along(`S>F F>J F>T T>X L>J A>Az ${waits ? "J>P P>B" : "J>B"} As>Ax Bs>Bx ${throwWays}`).filter((each) => each.id !== "G_V"), ...splitWays, ...backWays], ["never", "saved", "x"]),
  };
};

/** `A`, once its User Task `T` completes, writes the name that the Conditional in the open `B` waits for, so `B` ends in the same closure. */
const woken = (manual: boolean) => (waits: boolean): ToldPair => {
  const [back, backWays] = wayBack(manual), [thrower, throwWays] = throwAfter("G");
  const [skip, skipWays] = [gateway("Z", { exclusive: { candidates: ["Z_Ax"], default: "Z_T" } }, {}, "A"), [flow("Z_Ax", "Z", "Ax", never), ...along("Z>T")]];
  return {
    name: `a Sub-Process whose own output ends the one that waits for it, a ${manual ? "Manual Task on the" : "straight"} way back${waits ? ", a wait after the Conditional" : ""}`,
    refusals: waits ? [] : [["compensation.repeatsInClosure", "A"]], open: waits ? ["Bh"] : manual ? ["Ah", "Bh"] : ["Ah"],
    stimuli: [begun, done("U"), done("W"), done("T"), ...(waits ? [done("P")] : []), done("V")],
    program: modelOf([start("S"), gateway("F", "parallel"), user("U"), user("W"), end("Az"), ...telling("A", true, [skip, user("T", "A")]),
      ...telling("B", false, [catchEvent("Bw", present("x"), [], "B"), ...(waits ? [user("P", "B")] : [])]), ...back, ...thrower, ...undoing("A", "B")],
      [...along(`S>F F>U F>W U>A W>B A>Az As>Z T>Ax Bs>Bw ${waits ? "Bw>P P>Bx" : "Bw>Bx"} ${throwWays}`).filter((each) => each.id !== "G_V"), ...skipWays, ...backWays], ["never", "saved", "x"]),
  };
};

/** What `A` writes ends the wait of the token that keeps `J` from going on, a Conditional or an activity held for its input, and `J` leads to `A` again. */
const wokenAgain = (held: boolean) => (waits: boolean): ToldPair => {
  const [split, splitWays] = aside("X", "L", "Hz"), [thrower, throwWays] = throwAfter("A");
  const waiter = held ? [scope("H", "embedded", {}, { inputs: [mapping("input", variable("x"), "dataAssociation")] }), start("Hs", null, [], "H"), end("Hx", "none", "H")] : [catchEvent("H", present("x"))];
  return {
    name: `a Sub-Process whose own output ends ${held ? "the wait of an activity for its input" : "a Conditional"} and so releases a join that leads to it again${waits ? ", a wait between them" : ""}`,
    refusals: waits ? [] : [["compensation.repeatsInClosure", "A"]], open: waits ? ["Ah"] : ["Ah", "Ah"],
    stimuli: [begun, done("W"), done("T"), ...(waits ? [done("P")] : []), done("V")],
    program: modelOf([start("S"), gateway("F", "parallel"), joining, user("T"), user("W"), ...telling("A", true), ...waiter, split, catchEvent("L", hears("Go")), end("Hz"),
      ...(waits ? [user("P")] : []), ...thrower, ...undoing("A")],
      [...along(`S>F F>J F>W F>T W>H T>A H>X L>J ${waits ? "J>P P>A" : "J>A"} As>Ax ${held ? "Hs>Hx " : ""}${throwWays}`), ...splitWays], ["input", "never", "x"]),
  };
};

/** What `J` leads to, through the User Task `P` where `waits`: `ids`, one after the other, and then the throw. */
const beyond = (waits: boolean, ...ids: string[]): string => ["J", ...(waits ? ["P"] : []), ...ids].map((id, index, all) => `${id}>${all[index + 1] ?? "V"}`).join(" ");

/**
 * Two tokens rest on one flow into `J`, which takes one of them each time it goes on: once `W` completes, `J` goes on twice in one
 * closure, and what follows it completes twice, the second time after the first. The second token rests there from an input
 * before, as `T`'s does, or arrives with `W`'s (`arriving`). `C` writes what `B` reads where `follows`.
 */
const doubled = (arriving: boolean, follows: boolean) => (waits: boolean): ToldPair => {
  const [thrower] = throwAfter("B"), [split, splitWays] = aside("X", "J", "M");
  const ran = follows ? ["B", "C"] : ["B"], last = `${ran.at(-1)!}h`;
  return {
    name: `an Inclusive join that goes on twice for two tokens on one flow, ${arriving ? "one there before" : "both there before"}, and ${follows ? "two Sub-Processes" : "the Sub-Process"} after it${waits ? ", a wait between them" : ""}`,
    refusals: waits ? [] : [["compensation.repeatsInClosure", "B"]], open: waits ? [last] : [last, last],
    stimuli: [{ ...begun, variables: [{ name: "x", value: yes }] }, done("T"), ...(arriving ? [] : [done("U")]), done("W"), ...(waits ? [done("P"), done("P", 2)] : []), done("V")],
    program: modelOf([start("S"), gateway("F", "parallel"), user("T"), ...(arriving ? [split] : [user("U")]), user("W"), gateway("M", { exclusive: { candidates: ["M_J"], default: null } }), joining,
      ...(waits ? [user("P")] : []), ...telling("B", !follows), ...(follows ? telling("C", true) : []), ...thrower, ...undoing(...ran)],
      [...along(`S>F F>T F>W T>M M>J ${arriving ? "W>X" : "F>U U>M W>J"} ${beyond(waits, ...ran)} Bs>Bx ${follows ? "Cs>Cx " : ""}V>Q Q>E`), ...(arriving ? splitWays : [])], ["never", "saved", "x"]),
  };
};

/** `J` sends one token on through `B` and one through `D` back to itself, until `D` has written `y`: so `B` completes twice, the second time after `D`. */
const cameBack = (waits: boolean): ToldPair => ({
  name: `an Inclusive join a token it sent on comes back to, and the Sub-Process its other token runs${waits ? ", a wait before it" : ""}`,
  refusals: waits ? [] : [["compensation.repeatsInClosure", "B"]], open: waits ? ["Bh"] : ["Bh", "Bh"],
  stimuli: [begun, done("T"), done("U"), ...(waits ? [done("P"), done("P", 2)] : []), done("V")],
  program: modelOf([start("S"), gateway("F", "parallel"), user("T"), user("U"), joining, gateway("Y", "parallel"), gateway("G", { exclusive: { candidates: ["G_Gz"], default: "G_D" } }), end("Gz"),
    scope("D", "embedded", {}, { outputs: [mapping("y", literalValue(yes))] }), start("Ds", null, [], "D"), end("Dx", "none", "D"), ...(waits ? [user("P")] : []),
    scope("B", "embedded", {}, compensable("B")), start("Bs", null, [], "B"), end("Bx", "none", "B"), ...throwAfter("B")[0], ...undoing("B")],
    [...along(`S>F F>T F>U T>J U>J J>Y Y>G G>D D>J Ds>Dx ${waits ? "Y>P P>B" : "Y>B"} Bs>Bx B>V V>Q Q>E`), flow("G_Gz", "G", "Gz", { simpleBoolean: { body: { isPresent: { name: "y" } } } })], ["y"]),
});

/** A way back leads from `B` to `J` until `D` has written `y`, once round: `B` completes twice, in two closures where `W` waits on that way. */
const rounds = (waits: boolean): ToldPair => ({
  name: `a Sub-Process after an Inclusive join a way back enters again${waits ? ", a wait on that way" : ""}`,
  refusals: waits ? [] : [["compensation.repeatsInClosure", "B"]], open: waits ? ["Bh"] : ["Bh", "Bh"],
  stimuli: [begun, done("T"), done("U"), ...(waits ? [done("W")] : []), done("V")],
  program: modelOf([start("S"), gateway("F", "parallel"), user("T"), user("U"), joining, gateway("G", { exclusive: { candidates: ["G_V"], default: waits ? "G_W" : "G_D" } }), ...(waits ? [user("W")] : []),
    scope("D", "embedded", {}, { outputs: [mapping("y", literalValue(yes))] }), start("Ds", null, [], "D"), end("Dx", "none", "D"),
    scope("B", "embedded", {}, compensable("B")), start("Bs", null, [], "B"), end("Bx", "none", "B"), ...throwAfter("B")[0], ...undoing("B")],
    [...along(`S>F F>T F>U T>J U>J J>B B>G ${waits ? "G>W W>D" : "G>D"} D>J Ds>Dx Bs>Bx V>Q Q>E`), flow("G_V", "G", "V", { simpleBoolean: { body: { isPresent: { name: "y" } } } })], ["y"]),
});

/** Two splits, each closed by an Inclusive join before the next step: a join waits for every token of its split, so none follows the first and `B` runs once. */
const successive = (waits: boolean): ToldPair => ({
  name: `a Sub-Process after two splits, each closed by an Inclusive join${waits ? ", a wait between them" : ""}`,
  refusals: [], open: ["Bh"], stimuli: [begun, done("T"), done("U"), done("K"), done("L"), ...(waits ? [done("P")] : []), done("V")],
  program: modelOf([start("S"), gateway("F", "parallel"), user("T"), user("U"), gateway("I", { inclusive: { candidates: [], default: null } }), gateway("Y", "parallel"), user("K"), user("L"), joining,
    ...(waits ? [user("P")] : []), ...telling("B", true), ...throwAfter("B")[0], ...undoing("B")],
    along(`S>F F>T F>U T>I U>I I>Y Y>K Y>L K>J L>J ${beyond(waits, "B")} Bs>Bx V>Q Q>E`), ["x"]),
});

/** A Parallel or an Inclusive join, or none: what leads into it leads on. */
type Joined = "Parallel" | "Inclusive" | null;
const joins = (joined: Joined): Json[] => joined === null ? [] : [joined === "Parallel" ? gateway("J", "parallel") : joining];

/**
 * Two tokens arrive on each flow into `J`, which takes one of each every time it goes on: `T` and `U` bring those of the one flow, and
 * `W`'s completion those of the other, through a split or by a Signal (`bySignal`) two catches hear. So `A` completes twice, the
 * second time because `J` went on again once all that followed the first had come to rest.
 */
const bothFlows = (joined: Joined, bySignal: boolean) => (waits: boolean): ToldPair => ({
  name: `a Sub-Process after ${joined === "Parallel" ? "a" : "an"} ${joined!} join that goes on twice for two tokens ${bySignal ? "a Signal" : "a split"} sends to each flow${waits ? ", a wait between them" : ""}`,
  refusals: waits ? [] : [["compensation.repeatsInClosure", "A"]], open: waits ? ["Ah"] : ["Ah", "Ah"],
  stimuli: [begun, done("T"), done("U"), done("W"), ...(waits ? [done("P"), done("P", 2)] : []), done("V")],
  program: modelOf([start("S"), gateway("F", "parallel"), user("T"), user("U"), user("W"), ...["M", "N"].map((id) => gateway(id, { exclusive: { candidates: [`${id}_J`], default: null } })), ...joins(joined),
    ...(bySignal ? [throwing("K", throws("Go")), end("Kz"), catchEvent("K1", hears("Go")), catchEvent("K2", hears("Go"))] : [gateway("K", "parallel"), activity("K1", "manual")]),
    ...(waits ? [user("P")] : []), ...through("A"), ...throwAfter("A")[0], ...undoing("A")],
    along(`S>F F>T F>U F>W T>M U>M M>J N>J W>K ${bySignal ? "K>Kz F>K1 F>K2 K1>N K2>N" : "K>N K>K1 K1>N"} ${waits ? "J>P P>A" : "J>A"} As>Ax A>V V>Q Q>E`), []),
});

/** `X` writes `x` inside and throws `Go` before it completes: `Y`, on another token's path, hears it, and `X` ends only once `T`, or no wait where `skip` holds, let it. */
const settingOff = (skip: Json): readonly [Json[], Json[]] => [
  [scope("X", "embedded", {}, compensable("X")), start("Xs", null, [], "X"), gateway("H", { exclusive: { candidates: ["H_Xx"], default: "H_T" } }, {}, "X"), user("T", "X"),
    scope("R", "embedded", {}, { outputs: [mapping("x", literalValue(yes))] }, "X"), start("Rs", null, [], "R"), end("Rx", "none", "R"), throwing("Z", throws("Go"), "X"), end("Xx", "none", "X")],
  [...along("Xs>H H>T T>R Rs>Rx R>Z Z>Xx"), flow("H_Xx", "H", "Xx", skip)]];

/**
 * What `X` throws from inside leads through `C`, and `J` where there is one, to `Y`, which reads what `X` wrote and may complete before
 * `X` does. An untaken way back from `Y` to `X`, straight or through a Manual Task, puts `Y` first in the program's structure.
 */
const copied = (joined: Joined, manual: boolean) => (waits: boolean): ToldPair => {
  const [x, xFlows] = settingOff(never), [gate, ways] = aside("G", manual ? "M" : "X", "V"), [thrower] = throwAfter("G"), before = joined === null ? "C" : "J";
  return {
    name: `a Sub-Process whose own work, still running, sets off the one that reads what it wrote${joined === null ? "" : `, through ${joined === "Parallel" ? "a" : "an"} ${joined} join`}, a ${manual ? "Manual Task on the" : "straight"} way back${waits ? ", a wait before it" : ""}`,
    refusals: waits ? [] : [["compensation.repeatsInClosure", "X"]], open: waits ? ["Yh"] : manual ? ["Xh", "Yh"] : ["Xh"],
    stimuli: [begun, done("U"), done("T"), ...(waits ? [done("P")] : []), done("V")],
    program: modelOf([start("S"), gateway("F", "parallel"), user("U"), ...joins(joined), catchEvent("C", hears("Go")), ...x, end("Xz"), ...(waits ? [user("P")] : []), ...telling("Y", false),
      gate, ...(manual ? [activity("M", "manual")] : []), ...thrower, ...undoing("X", "Y")],
      [...along(`S>F F>U U>X X>Xz F>C ${joined === null ? "" : "F>J C>J"} ${waits ? `${before}>P P>Y` : `${before}>Y`} Ys>Yx Y>G V>Q Q>E ${manual ? "M>X" : ""}`.replace(/ +/g, " ").trim()), ...xFlows, ...ways], ["never", "saved", "x"]),
  };
};

/** The same, where `Y` leads on to `X`, which its second time runs through: so one closure completes `X` twice, the second time after `Y`. */
const cameRound = (joined: Joined) => (waits: boolean): ToldPair => {
  const [x, xFlows] = settingOff({ simpleBoolean: { body: { isPresent: { name: "saved" } } } }), before = joined === null ? "C" : "J";
  return {
    name: `a Sub-Process whose own work, still running, sets off another that leads back to it${joined === null ? "" : `, through ${joined === "Parallel" ? "a" : "an"} ${joined} join`}${waits ? ", a wait between them" : ""}`,
    refusals: waits ? [] : [["compensation.repeatsInClosure", "X"]], open: waits ? ["Xh"] : ["Xh", "Xh"],
    stimuli: [begun, done("U"), done("T"), ...(waits ? [done("P")] : []), done("V")],
    program: modelOf([start("S"), gateway("F", "parallel"), user("U"), ...joins(joined), catchEvent("C", hears("Go")), ...x, ...(waits ? [user("P")] : []), ...telling("Y", false), ...throwAfter("X")[0], ...undoing("X", "Y")],
      [...along(`S>F F>U U>X X>V F>C ${joined === null ? "" : "F>J C>J "}${waits ? `${before}>P P>Y` : `${before}>Y`} Ys>Yx Y>X V>Q Q>E`), ...xFlows], ["saved", "x"]),
  };
};

/** The ways one Signal, or one write of `go`, ends the wait at `Xw` inside `X`: the elements, their flows on from `Xw`, and a called process. */
type Ending = Readonly<{ by: string; write?: true; elements: Json[]; flows: string; called?: ReturnType<typeof processOf> }>;
const nested = (id: string, inside: Json[]): Json[] => [scope(id, "embedded", {}, {}, "X"), start(`${id}s`, null, [], id), ...inside, end(`${id}x`, "none", id)];
const beside = (trigger: Json, parent: string): Json[] =>
  [scope("K", eventSubProcess(trigger, true), {}, {}, parent), start("Ks", trigger, [], "K"), end("Kx", "none", "K")];
const onward = "Xw>Xx";
const endings: readonly Ending[] = [
  { by: "a catch", elements: [catchEvent("Xw", hears("Go"), [], "X")], flows: onward },
  { by: "a Conditional catch", write: true, elements: [catchEvent("Xw", present("go"), [], "X")], flows: onward },
  { by: "a boundary Event", elements: [user("Xw", "X", { boundaries: [boundary("Xg", hears("Go"), { outgoing: ["Xg_Xx"] })] })], flows: `${onward} Xg>Xx` },
  { by: "an arm of an Event-Based Gateway", elements: [gateway("Xw", eventBased(), {}, "X"), catchEvent("Xg", hears("Go"), [], "X"), catchEvent("Xo", hears("Other"), [], "X")], flows: "Xw>Xg Xw>Xo Xg>Xx Xo>Xx" },
  { by: "a catch in a Sub-Process inside it", elements: nested("Xw", [catchEvent("Xg", hears("Go"), [], "Xw")]), flows: `${onward} Xws>Xg Xg>Xwx` },
  { by: "a catch in a process it calls", elements: [callOf("Xw", "L", {}, "X")], flows: onward, called: processOf("L", [start("Ls"), catchEvent("Lw", hears("Go")), end("Lx")], "Ls>Lw Lw>Lx") },
  { by: "an Event Sub-Process", elements: [user("Xw", "X"), ...beside(hears("Go"), "X")], flows: `${onward} Ks>Kx` },
  { by: "a Conditional Event Sub-Process", write: true, elements: [user("Xw", "X"), ...beside(present("go"), "X")], flows: `${onward} Ks>Kx` },
  { by: "an Event Sub-Process of a Sub-Process inside it", elements: [...nested("Xw", [user("Xg", "Xw")]), ...beside(hears("Go"), "Xw")], flows: `${onward} Xws>Xg Xg>Xwx Ks>Kx` },
];

/**
 * `X` writes `x` in one closure and stays open at `Xw`. `T` ends `Y`, which reads `x`, and what `Y` leads to ends `X` (`ending`) in the
 * same closure, which holds the read alone and no race. An untaken way back puts `Y` first in the program's structure. With `waits`, `Y`
 * itself ends `X` and completes only after `P`.
 */
const leftOpen = (ending: Ending) => (waits: boolean): ToldPair => {
  const [gate, ways] = aside("G", "X", waits ? "V" : "Z"), [thrower] = throwAfter("G"), parent = waits ? "Y" : null;
  const [tells, tellsFlows] = ending.write === true ? writer("Z", "go", "yes", parent) : [[throwing("Z", throws("Go"), parent)], []];
  return {
    name: `a Sub-Process that wrote before one input ends it, by ${ending.by}, and the one that read it${waits ? ", a wait in that one after the end" : ""}`,
    refusals: [["compensation.dependency.whileOpen", "X"]], ...(waits ? { conservative: true as const } : {}), open: waits ? ["Yh"] : ["Xh"],
    stimuli: [begun, done("U"), done("T"), ...(waits ? [done("P")] : []), done("V")],
    program: modelOf([start("S"), gateway("F", "parallel"), user("U"), ...tells, end("Xz"),
      scope("X", "embedded", {}, compensable("X")), start("Xs", null, [], "X"), gateway("H", { exclusive: { candidates: ["H_Xx"], default: "H_R" } }, {}, "X"),
      scope("R", "embedded", {}, { outputs: [mapping("x", literalValue(yes))] }, "X"), start("Rs", null, [], "R"), end("Rx", "none", "R"), ...ending.elements, end("Xx", "none", "X"), ...(ending.called?.elements ?? []),
      ...telling("Y", false, [user("T", "Y"), ...(waits ? [user("P", "Y")] : [])]), gate, ...thrower, ...undoing("X", "Y")],
      [...along(`S>F F>U F>Y U>X X>Xz Xs>H H>R Rs>Rx R>Xw ${ending.flows} Ys>T ${waits ? "T>Z Z>P P>Yx" : "T>Yx Z>V"} Y>G V>Q Q>E${ending.called === undefined ? "" : ` ${ending.called.flows}`}`), flow("H_Xx", "H", "Xx", never), ...ways, ...tellsFlows],
    ["go", "never", "saved", "x"], ending.called === undefined ? [] : [ending.called.process]),
  };
};

/** The one token has passed `W`, or `U` and its boundary, when `X`, from inside, does what that waited for: nothing waits there any more, so `X` runs once. */
const passedWait = (byName: boolean): ToldPair => {
  const [x, xFlows] = settingOff(never), wait = byName ? present("x") : hears("Go");
  return {
    name: `a Sub-Process whose own work ${byName ? "writes the name" : "throws the Signal"} the wait before it, already over, was for`,
    refusals: [], open: ["Xh"], stimuli: [{ ...begun, variables: [{ name: "x", value: yes }] }, ...(byName ? [] : [done("U")]), done("T"), done("V")],
    program: modelOf([start("S"), ...(byName ? [catchEvent("W", wait)] : [user("U", null, { boundaries: [boundary("Ub", wait, { outgoing: ["Ub_X"] })] })]), ...x, ...throwAfter("X")[0], ...undoing("X")],
      [...along(`${byName ? "S>W W>X" : "S>U U>X Ub>X"} X>V V>Q Q>E`), ...xFlows], ["never", "x"]),
  };
};

export const toldPairs: readonly ToldPair[] = [upstream(true), upstream(false), woken(true), woken(false), wokenAgain(true), wokenAgain(false),
  doubled(false, false), doubled(true, false), doubled(false, true), doubled(true, true), cameBack, rounds, successive,
  bothFlows("Parallel", false), bothFlows("Parallel", true), bothFlows("Inclusive", false), bothFlows("Inclusive", true), copied("Parallel", false), copied("Parallel", true), copied("Inclusive", false), copied(null, false),
  cameRound("Parallel"), cameRound("Inclusive"), cameRound(null), ...endings.filter(({ write }) => write !== true).map(leftOpen), passedWait].flatMap((pair) => [pair(false), pair(true)]).concat(endings.filter(({ write }) => write === true).map((ending) => leftOpen(ending)(false)));
