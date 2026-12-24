/**
 * Models whose race lies between two open occurrences of one element, or between two joins one round fires, each with the
 * inputs that reach it and with the twin in which the same elements cannot meet (external review of 2026-12-24). Admission
 * compares elements, so what ends, contests or encloses another element does so for the other's occurrence only where one
 * occurrence stands. `admission-occurrences.test.ts` holds the refusals, and
 * `packages/differential/test/schedule-oracle-occurrences.test.ts` that each refused model races.
 */
import {
  activity, base, boundary, callWork, catchEvent, definitionRef, end, eventBased, eventSubProcess, flow, gateway, literalValue, mapping, qName, scope,
  signal, signalThrow, start, text, throwing, userWork, wired, withOptions, writer,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

export type OccurrenceWitness = Readonly<{
  name: string;
  program: Json;
  /** The inputs that reach the race, and the control's same inputs. */
  stimuli: readonly Json[];
  /** Admission's code, and `null` for a control. */
  refused: string | null;
}>;

const interference = "flow.concurrentInterference";
const along = (pairs: string): Json[] => pairs.split(" ").map((pair) => {
  const [source, target] = pair.split(">") as [string, string];
  return flow(`${source}_${target}`, source, target);
});
const asked = (body: Json): Json => ({ condition: { payload: { condition: { simpleBoolean: { body } }, variableName: null, variableEvents: [] } } });
const present = (name: string): Json => asked({ isPresent: { name } });
const says = (name: string, value: string): Json => asked({ stringEquals: { name, value } });
const hears = (name: string): Json => ({ signal: { payload: { ...(signal().signal as { payload: Json }).payload, signalRef: qName(name), name: text(name) } } });
const throws = (name: string): Json => ({ signal: { payload: { ...(signalThrow.signal as { payload: Json }).payload, signalRef: qName(name), name: text(name) } } });
const user = (id: string, parent: string | null = null, env: Json = {}): Json => activity(id, userWork(), env, parent);
const given = (name: string, value = "yes"): Json => ({ name, value: { kind: "string", value } });
const modelOf = (elements: Json[], flows: Json[], variables: string[], processes: Json[] = []): Json =>
  wired(withOptions({ ...base(), elements, flows, variables, processes }, {
    branchSchedule: "orderInvariant", abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed",
  }));

const begun: Json = { kind: "start", commandId: "s", instanceId: "I", variables: [] };
const command = (elementId: string, action: Json, activation = 1, ranked: string[] = []): Json => ({
  kind: "command", commandId: `${elementId}${String(activation)}-${String(action.kind)}`, occurrence: { processInstanceId: "I", elementId, activation }, action,
  conditionChoices: ranked.map((id) => ({ elementId: id })),
});
const done = (elementId: string, activation = 1): Json => command(elementId, { kind: "completeUserTask", values: [] }, activation);
const writes = (elementId: string, names: string[], ranked: string[] = []): Json =>
  command(elementId, { kind: "setVariables", values: names.map((name) => given(name)) }, 1, ranked);
const removes = (elementId: string, name: string): Json => command(elementId, { kind: "removeVariables", names: [name] });

/**
 * `S` forks into the User Task `V`, whose write reaches every occurrence, and one User Task per copy, each entering the
 * Sub-Process `R` around `inner`.
 */
const copied = (copies: 1 | 2, inner: Json[], flows: string, input: Json[], after: Json[] = [end("E")], onward = "R>E"): Json => {
  const gates = ["W1", "W2"].slice(0, copies);
  return modelOf([start("S"), gateway("F", "parallel"), ...gates.map((id) => user(id)), user("V"), end("VE"), scope("R", "embedded", {}, { inputs: input }), ...inner, ...after],
    along(`S>F F>V V>VE ${gates.map((id) => `F>${id} ${id}>R`).join(" ")} ${flows} ${onward}`), ["x", "y"]);
};

/** `R` with its own `x`, which `waiting`'s first occurrence loses, so one write of `x` and `y` fires `A` in one copy and `B` in the other. */
const parted = (name: string, copies: 1 | 2, waiting: string, inner: Json[], flows: string): OccurrenceWitness => ({
  name: `${name}, ${copies === 2 ? "two copies" : "one copy"}`,
  program: copied(copies, inner, flows, [mapping("x", literalValue({ kind: "string", value: "no" }))]),
  stimuli: [begun, done("W1"), ...(copies === 2 ? [done("W2")] : []), removes(waiting, "x"), writes("V", ["x", "y"], ["A", "B"])],
  refused: copies === 2 ? interference : null,
});

/** `C`, which a Signal's non-interrupting boundary `N` watches, before `D`: whoever throws the Signal races its opening. */
const listening = (parent: string | null): Json[] => [user("C", parent, { boundaries: [boundary("N", hears("Told"), { interrupting: false })] }), user("D", parent)];

/** The start `A` of the interrupting Event Sub-Process `K` ends `R`, and so the way on of the boundary `B`, in its own copy alone. */
const removal = (copies: 1 | 2) => parted("an interrupting Event Sub-Process and a boundary inside its Scope", copies, "H",
  [start("RS", null, [], "R"), user("H", "R", { boundaries: [boundary("B", present("y"))] }), end("RE", "none", "R"), ...listening("R"),
    scope("K", eventSubProcess(says("x", "yes"), true), {}, {}, "R"), start("A", says("x", "yes"), [], "K"), end("Y", throws("Told"), "K")],
  "RS>H H>RE B>C N>D A>Y");

/** Two interrupting boundaries of one host, of which one fires in each copy. */
const rivals = (copies: 1 | 2) => parted("two interrupting boundaries of one host", copies, "H",
  [start("RS", null, [], "R"), user("H", "R", { boundaries: [boundary("A", says("x", "yes")), boundary("B", present("y"))] }), end("RE", "none", "R"),
    ...listening("R"), end("Y", throws("Told"), "R")],
  "RS>H H>RE A>C N>D B>Y");

/** Two arms of one Event-Based Gateway, of which one fires in each copy. */
const arms = (copies: 1 | 2) => parted("two arms of one Event-Based Gateway", copies, "A",
  [start("RS", null, [], "R"), gateway("H", eventBased(), {}, "R"), catchEvent("A", says("x", "yes"), [], "R"), catchEvent("B", present("y"), [], "R"),
    ...listening("R"), end("Y", throws("Told"), "R")],
  "RS>H H>A H>B A>C N>D B>Y");

/** One write ends the first copy of `R`, whose way on throws, while it opens the second copy's `C`. */
const completion = (copies: 1 | 2): OccurrenceWitness => ({
  name: `a Scope's completion and a wake inside it, ${copies === 2 ? "two copies" : "one copy"}`,
  program: copied(copies, [start("RS", null, [], "R"), gateway("P", "parallel", {}, "R"), user("A0", "R"), catchEvent("A", present("x"), [], "R"), end("AE", "none", "R"),
    catchEvent("B", present("x"), [], "R"), ...listening("R"), end("CE", "none", "R"), end("DE", "none", "R")],
  "RS>P P>A0 A0>A A>AE P>B B>C C>CE N>D D>DE", [], [throwing("T", throws("Told")), end("E")], "R>T T>E"),
  stimuli: [begun, done("W1"), writes("V", ["x"]), removes("V", "x"), done("C"), done("A0"), ...(copies === 2 ? [done("W2")] : []), writes("V", ["x"])],
  refused: copies === 2 ? interference : null,
});

/** `J` closes the block of `F`, in which `K` joins two tokens more; one write completes both. `then` follows each join. */
const joins = (name: string, then: "writers" | "tasks"): OccurrenceWitness => {
  const [first, firstFlows] = writer("W1", "x", "A");
  const [second, secondFlows] = writer("W2", "x", "B");
  const written = then === "writers";
  return {
    name,
    program: modelOf([start("S"), gateway("F", "parallel"), gateway("P", "parallel"), user("U"), user("M"), catchEvent("C1", present("go")), catchEvent("C2", present("go")),
      gateway("J", "parallel"), gateway("K", "parallel"), ...(written ? [...first, ...second] : [user("W1"), user("W2")]), end("E1"), end("E2")],
    [...along("S>F F>P F>C2 P>U P>M P>C1 U>J C2>J M>K C1>K K>W1 W1>E1 J>W2 W2>E2"), ...(written ? [...firstFlows, ...secondFlows] : [])], ["x", "go"]),
    stimuli: [begun, done("M"), done("U"), writes("C1", ["go"])],
    refused: written ? "flow.concurrentWrite" : null,
  };
};

/**
 * `J` closes the block of `F` and `K` lies outside it, in the other branch of `F0`. The throw of `Go` fills `J` through `C2` and, by the
 * throw of `Told` that `C1` goes on to, `K` through `C9`, so one round fires both.
 */
const apart = (name: string, then: "writers" | "tasks"): OccurrenceWitness => {
  const [first, firstFlows] = writer("W1", "x", "A");
  const [second, secondFlows] = writer("W2", "x", "B");
  const written = then === "writers";
  return {
    name,
    program: modelOf([start("S"), gateway("F0", "parallel"), gateway("F", "parallel"), gateway("P", "parallel"), user("U"), catchEvent("C1", hears("Go")), throwing("T", throws("Told")), end("TE"),
      catchEvent("C2", hears("Go")), gateway("J", "parallel"), gateway("G", "parallel"), user("U2"), catchEvent("C9", hears("Told")), gateway("K", "parallel"), user("V"),
      throwing("T0", throws("Go")), end("VE"), ...(written ? [...first, ...second] : [user("W1"), user("W2")]), end("E1"), end("E2")],
    [...along("S>F0 F0>F F0>G F0>V V>T0 T0>VE F>P F>C2 P>U P>C1 U>J C1>T T>TE C2>J J>W2 W2>E2 G>U2 G>C9 U2>K C9>K K>W1 W1>E1"),
      ...(written ? [...firstFlows, ...secondFlows] : [])], ["x"]),
    stimuli: [begun, done("U"), done("U2"), done("V")],
    refused: written ? "flow.concurrentWrite" : null,
  };
};

/** A process that Calls call under `key`, with its elements and flows. */
const processOf = (key: string, elements: Json[], flows: string) => ({ elements, flows,
  process: { definition: definitionRef(key), children: elements.map((element) => ((Object.values(element)[0] as Json).header as Json).id), variables: [], executable: true, declarations: [],
    priorities: { job: null, task: null }, listeners: [] } });
const callOf = (id: string, key: string, env: Json = {}, parent: string | null = null): Json => activity(id, callWork({ calledElement: text(key), outputs: [] }), env, parent);
/** The completion of the User Task `LU` in the instance the root process's `call` started. */
const calledDone = (call: string): Json => ({ ...done("LU"), occurrence: { processInstanceId: `call:1:I:2:${call}:1`, elementId: "LU", activation: 1 } });

/**
 * `A1` in the Sub-Process `R` and `A2` call the process `L`, whose boundary `LB` leads to `C`. The throw of `Go` fires `LB` in the
 * instance of `A2` and ends `R`, whose way on throws `Told`. With `outside`, `A2` lies beside `R`, which then holds one of `L`'s two
 * callers and does not wait for the other's instance; without, both lie in `R`. With `joined`, a Parallel join stands before `C`
 * and one before `R`'s End, which one round fires.
 */
const callers = (outside: boolean, joined: boolean): OccurrenceWitness => {
  const parent = outside ? null : "R";
  const block = (split: string, ways: [string, string], join: string, around: string | null): Json[] =>
    joined ? [gateway(split, "parallel", {}, around), ...ways.map((id) => activity(id, "manual", {}, around)), gateway(join, "parallel", {}, around)] : [];
  const through = (source: string, split: string, ways: [string, string], join: string, target: string): string =>
    joined ? `${source}>${split} ${ways.map((id) => `${split}>${id} ${id}>${join}`).join(" ")} ${join}>${target}` : `${source}>${target}`;
  const called = processOf("L", [start("LS"), user("LU", null, { boundaries: [boundary("LB", hears("Go"))] }), ...block("P", ["P1", "P2"], "J", null), ...listening(null),
    end("LE"), end("CE"), end("DE")], `LS>LU LU>LE ${through("LB", "P", ["P1", "P2"], "J", "C")} C>CE N>D D>DE`);
  return {
    name: `a Scope that holds ${outside ? "one caller" : "both callers"} of the process ${joined ? "a join" : "a wake"} lies in`,
    program: modelOf([start("S"), gateway("F", "parallel"), user("V"), throwing("VT", throws("Go")), end("VE"), scope("R", "embedded", {}), start("RS", null, [], "R"),
      callOf("A1", "L", {}, "R"), catchEvent("B", hears("Go"), [], "R"), ...block("Q", ["Q1", "Q2"], "K", "R"), end("RE", "none", "R"), throwing("Y", throws("Told")), end("E"),
      user("T", parent), callOf("A2", "L", {}, parent), end("TE", "none", parent), ...(outside ? [] : [gateway("G", "parallel", {}, "R")]), ...called.elements],
    along(`S>F F>V V>VT VT>VE F>R R>Y Y>E ${outside ? "RS>A1 F>T" : "RS>G G>A1 G>T"} A1>B ${through("B", "Q", ["Q1", "Q2"], "K", "RE")} T>A2 A2>TE ${called.flows}`), [], [called.process]),
    stimuli: [begun, calledDone("A1"), done("T"), done("V")],
    refused: outside ? interference : null,
  };
};

/** Two Calls of the process `L`, whose throw of `End` interrupts the first Call and whose throw of `Told` then reaches its boundary's way on. */
const calls = (shared: boolean): OccurrenceWitness => {
  const quiet = processOf("Q", [start("QS"), user("QU"), end("QE")], "QS>QU QU>QE");
  const thrower = processOf("L", [start("LS"), user("LU"), throwing("LT", throws("End")), throwing("LO", throws("Told")), end("LE")], "LS>LU LU>LT LT>LO LO>LE");
  const called = shared ? [thrower] : [thrower, quiet];
  return {
    name: shared ? "a thrower in the process of two Calls, one of which its throw interrupts" : "a thrower in the process of the one Call its throw interrupts",
    program: modelOf([start("S"), gateway("F", "parallel"), callOf("A1", "L", { boundaries: [boundary("B1", hears("End"))] }), callOf("A2", shared ? "L" : "Q"), ...listening(null),
      end("E1"), end("E2"), end("E3"), end("E4"), ...called.flatMap(({ elements }) => elements)],
    along(`S>F F>A1 F>A2 A1>E1 A2>E2 B1>C C>E3 N>D D>E4 ${called.map(({ flows }) => flows).join(" ")}`), [], called.map((each) => each.process)),
    stimuli: [begun, calledDone(shared ? "A2" : "A1")],
    refused: shared ? interference : null,
  };
};

export const occurrenceWitnesses: readonly OccurrenceWitness[] = [
  ...[removal, rivals, arms, completion].flatMap((witness) => [witness(2), witness(1)]),
  joins("two joins of one block before two writers", "writers"),
  joins("two joins of one block before two User Tasks", "tasks"),
  apart("two joins of separate branches before two writers", "writers"),
  apart("two joins of separate branches before two User Tasks", "tasks"),
  calls(true),
  calls(false),
  ...[false, true].flatMap((joined) => [callers(true, joined), callers(false, joined)]),
];
