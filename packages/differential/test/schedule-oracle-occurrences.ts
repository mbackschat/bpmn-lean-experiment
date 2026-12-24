/**
 * The schedule oracle's shapes whose race needs two open occurrences of one element, or two joins one round fires, each with
 * the inputs that reach it. `schedule-oracle-shapes.ts` draws neither: its two copies of a Scope hold equal variables, so one
 * write fires the same handler in both, and no input of its command search fills two joins at once (ledger C25).
 *
 * - **Copies**: a Sub-Process `R` with its own `x`, entered once or twice, around two Conditional items `A` and `B`: two
 *   boundaries of one host, a boundary beside an Event Sub-Process, two arms of an Event-Based Gateway, or two catches of a split
 *   of which one waits behind a User Task. The inputs remove `x` in one copy or advance that copy alone, and then write both
 *   names in the process, under either ranking.
 * - **Calls**: a process whose User Task leads to one or two Signal throws, called twice or once, the first Call with a boundary
 *   one of them fires. The inputs complete the User Task of each called instance first.
 * - **Callers**: a process with a Signal boundary, called in a Sub-Process `R` and once more beside `R` or in it, and a throw of that
 *   Signal, which `R` may wait for too, so the boundary's path and `R`'s way on run in one closure though `R` holds one caller.
 * - **Joins**: two joins of two lanes each and at times a stray lane, under one split or nested ones. A lane waits at a User Task, at
 *   a Conditional or at a Signal. The inputs complete the User Tasks and write the name the Conditionals read, in either order.
 *
 * What follows an item or a join writes a name, throws the Signal, opens a boundary that hears it, waits or ends, so that what
 * two units go on to may meet.
 */
import {
  activity, base, boundary, callWork, catchEvent, definitionRef, end, eventBased, eventSubProcess, flow, gateway, literalValue, mapping, scope, signal, signalThrow,
  start, text, throwing, userWork, wired, withOptions, writer,
} from "../../kernel/test/admission-refusal-support.ts";

import { seededPick } from "./schedule-agreement.ts";
import type { Shape } from "./schedule-oracle-shapes.ts";
import { declaringAll, waitsAfter, type Bounds, type Stimulus, type Wait } from "./schedule-oracle.ts";

type Json = Record<string, unknown>;

/** The inputs are scripted, so the search adds none of its own but the starts. */
export const occurrenceBounds: Bounds = { depth: 0, cap: 300, total: 1200 };

const given = (names: readonly string[]): Json[] => names.map((name) => ({ name, value: { kind: "string", value: "yes" } }));
const condition = (body: Json): Json => ({ condition: { payload: { condition: { simpleBoolean: { body } }, variableName: null, variableEvents: [] } } });
const present = (name: string): Json => condition({ isPresent: { name } });
const says = (name: string): Json => condition({ stringEquals: { name, value: "yes" } });
const begun: Stimulus = { kind: "start", instanceId: "I", variables: [] };
const command = (occurrence: unknown, action: Json, ranked: readonly string[] = []): Stimulus =>
  ({ kind: "command", occurrence, action, conditionChoices: ranked.map((elementId) => ({ elementId })) });
const completed = (wait: Wait): Stimulus => command(wait.id, { kind: "completeUserTask", values: [] });

/** `stimuli` and then the completion of each User Task `of` names, one after the other as they open. */
function completing(json: Json, stimuli: readonly Stimulus[], of: (elementId: string) => boolean): Stimulus[] {
  const sequence = [...stimuli];
  const done = new Set<string>();
  for (;;) {
    const next = waitsAfter(json, sequence).find((wait) => wait.userTask !== undefined && of(wait.id.elementId) && !done.has(JSON.stringify(wait.id)));
    if (next === undefined) return sequence;
    done.add(JSON.stringify(next.id));
    sequence.push(completed(next));
  }
}

/** The elements and flows of one drawn model, and the draws that extend them. */
class Drawing {
  readonly elements: Json[] = [];
  readonly flows: Json[] = [];
  readonly #pick: (options: number, round: number) => number;

  constructor(pick: (options: number, round: number) => number) { this.#pick = pick; }

  rand(options: number): number { return this.#pick(options, 0); }

  lead(source: string, target: string): void { this.flows.push(flow(`${source}_${target}`, source, target)); }

  /** What follows `from` in the level `around`, up to its End, without a throw where one would fire `from` again for ever. */
  path(from: string, around: string | null, again = false): string {
    const next = `${from}t`;
    const done = `${from}e`;
    this.elements.push(end(done, "none", around));
    // A throw and a boundary that hears it are drawn most, since a pair of them is what an order decides.
    const drawn = (["write", "throw", "throw", "listen", "listen", "wait", "end"] as const)[this.rand(7)]!;
    const kind = again && drawn === "throw" ? "wait" : drawn;
    if (kind === "end") { this.lead(from, done); return "-"; }
    if (kind === "write") { const [parts, inner] = writer(next, "o", next, around); this.elements.push(...parts); this.flows.push(...inner); }
    if (kind === "throw") this.elements.push(throwing(next, signalThrow, around));
    if (kind === "listen") {
      this.elements.push(activity(next, userWork(), { boundaries: [boundary(`${next}n`, signal(), { interrupting: false })] }, around), activity(`${next}d`, userWork(), {}, around));
      this.lead(`${next}n`, `${next}d`); this.lead(`${next}d`, done);
    }
    if (kind === "wait") this.elements.push(activity(next, userWork(), {}, around));
    this.lead(from, next); this.lead(next, done);
    return { write: "W", throw: "throw", listen: "U(non Signal->U)", wait: "U" }[kind];
  }

  json(processes: Json[] = []): Json {
    return wired(withOptions(declaringAll({ ...base(), elements: this.elements, flows: this.flows, processes }), {
      branchSchedule: "orderInvariant", abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed",
    }));
  }
}

function copies(draw: Drawing): Shape {
  const { elements } = draw;
  const count = draw.rand(4) === 0 ? 1 : 2;
  const gates = ["G1", "G2"].slice(0, count);
  elements.push(start("S"), gateway("F", "parallel"), activity("V", userWork()), end("Ve"), scope("R", "embedded", {}, { inputs: [mapping("x", literalValue({ kind: "string", value: "no" }))] }),
    start("Rs", null, [], "R"), end("Rx", "none", "R"), ...gates.map((id) => activity(id, userWork())));
  draw.lead("S", "F"); draw.lead("F", "V"); draw.lead("V", "Ve");
  for (const id of gates) { draw.lead("F", id); draw.lead(id, "R"); }
  const kind = draw.rand(4);
  const [first, second] = [[says("x"), "x="], [present("y"), "y?"]] as const;
  const interrupts = [draw.rand(3) !== 0, draw.rand(3) !== 0];
  const how = (index: 0 | 1): string => (interrupts[index] ? "int" : "non");
  let host = "H";
  let tag = "";
  if (kind <= 1) {
    const inside = kind === 1;
    elements.push(activity("H", userWork(), { boundaries: [...(inside ? [] : [boundary("A", first[0], { interrupting: interrupts[0]! })]), boundary("B", second[0], { interrupting: interrupts[1]! })] }, "R"));
    draw.lead("Rs", "H"); draw.lead("H", "Rx");
    if (inside) elements.push(scope("K", eventSubProcess(first[0], interrupts[0]!), {}, {}, "R"), start("A", first[0], [], "K"));
    tag = `${inside ? "ESP" : "bound"}(${how(0)} ${first[1]}->${draw.path("A", inside ? "K" : "R")}), bound(${how(1)} ${second[1]}->${draw.path("B", "R")})`;
  } else {
    host = "A";
    elements.push(gateway("H", kind === 2 ? eventBased() : "parallel", {}, "R"), catchEvent("A", first[0], [], "R"), catchEvent("B", second[0], [], "R"));
    draw.lead("Rs", "H"); draw.lead("H", "A");
    if (kind === 2) draw.lead("H", "B"); else { elements.push(activity("U", userWork(), {}, "R")); draw.lead("H", "U"); draw.lead("U", "B"); }
    tag = `${kind === 2 ? "Event" : "Split"}(${first[1]}->${draw.path("A", "R")} | ${kind === 2 ? "" : "U->"}${second[1]}->${draw.path("B", "R")})`;
  }
  tag = `copies ${String(count)} [${tag}]->${draw.path("R", null)}`;
  const json = draw.json();
  const open = completing(json, [begun], (id) => gates.includes(id));
  const at = (elementId: string, activation: number): Json => ({ processInstanceId: "I", elementId, activation });
  const removed = Array.from({ length: count }, (_, index) => [...open, command(at(host, index + 1), { kind: "removeVariables", names: ["x"] })]);
  const ahead = kind === 3 ? [...removed.map((sequence) => [...sequence, command(at("U", 1), { kind: "completeUserTask", values: [] })]), [...open, command(at("U", 1), { kind: "completeUserTask", values: [] })]] : [];
  const scripted = [...removed, ...ahead].flatMap((sequence) => [["A", "B"], ["B", "A"]]
    .map((ranked) => [...sequence, command(at("V", 1), { kind: "setVariables", values: given(["x", "y"]) }, ranked)]));
  return { json, tag, nodes: elements.length, scripted };
}

const processOf = (key: string, children: string[]): Json =>
  ({ definition: definitionRef(key), children, variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] });

function calls(draw: Drawing): Shape {
  const { elements } = draw;
  const count = draw.rand(4) === 0 ? 1 : 2;
  const throws = 1 + draw.rand(2);
  const interrupting = draw.rand(3) !== 0;
  const called = ["Ls", "Lu", ...["L1", "L2"].slice(0, throws), "Le"];
  elements.push(start("Ls"), activity("Lu", userWork()), ...called.slice(2, -1).map((id) => throwing(id, signalThrow)), end("Le"));
  for (const [index, id] of called.slice(1).entries()) draw.lead(called[index]!, id);
  const process = processOf("L", called);
  const hosts = ["C1", "C2"].slice(0, count);
  elements.push(start("S"), gateway("F", "parallel"), activity("V", userWork()), end("Ve"), ...hosts.map((id, index) =>
    activity(id, callWork({ calledElement: text("L"), outputs: [] }), index === 0 ? { boundaries: [boundary("B", signal(), { interrupting })] } : {})));
  draw.lead("S", "F"); draw.lead("F", "V"); draw.lead("V", "Ve");
  for (const id of hosts) draw.lead("F", id);
  const tag = `calls ${String(count)} {U->${"throw->".repeat(throws)}E}(${interrupting ? "int" : "non"} Signal->${draw.path("B", null, !interrupting)})${hosts.map((id) => `->${draw.path(id, null)}`).join(", ")}`;
  const json = draw.json([process]);
  const waiting = waitsAfter(json, [begun]).filter((wait) => wait.id.elementId === "Lu");
  return { json, tag, nodes: elements.length, scripted: waiting.map((wait) => [begun, completed(wait)]) };
}

function callers(draw: Drawing): Shape {
  const { elements } = draw;
  const outside = draw.rand(4) !== 0;
  const waits = draw.rand(4) !== 0;
  const parent = outside ? null : "R";
  elements.push(start("Ls"), activity("Lu", userWork(), { boundaries: [boundary("Lb", signal())] }), end("Le"));
  draw.lead("Ls", "Lu"); draw.lead("Lu", "Le");
  const boundaryPath = draw.path("Lb", null);
  const process = processOf("L", elements.map((element) => (Object.values(element)[0] as Json).header as Json).filter((header) => header.parent === null).map((header) => header.id as string));
  const call = (id: string, around: string | null): Json => activity(id, callWork({ calledElement: text("L"), outputs: [] }), {}, around);
  elements.push(start("S"), gateway("F", "parallel"), activity("V", userWork()), throwing("Vt", signalThrow), end("Ve"), scope("R", "embedded", {}), start("Rs", null, [], "R"),
    call("A1", "R"), end("Rx", "none", "R"), activity("T", userWork(), {}, parent), call("A2", parent), end("Te", "none", parent));
  for (const [source, target] of [["S", "F"], ["F", "V"], ["V", "Vt"], ["Vt", "Ve"], ["F", "R"], ["T", "A2"], ["A2", "Te"]] as const) draw.lead(source, target);
  if (outside) { draw.lead("Rs", "A1"); draw.lead("F", "T"); } else { elements.push(gateway("G", "parallel", {}, "R")); draw.lead("Rs", "G"); draw.lead("G", "A1"); draw.lead("G", "T"); }
  if (waits) { elements.push(catchEvent("B", signal(), [], "R")); draw.lead("A1", "B"); draw.lead("B", "Rx"); } else draw.lead("A1", "Rx");
  const tag = `callers R{A1${waits ? "->catch" : ""}${outside ? "}" : " || U->A2}"}->${draw.path("R", null)}${outside ? " || U->A2" : ""}, L{U(int Signal->${boundaryPath})}`;
  const json = draw.json([process]);
  const at = (elementId: string): Stimulus => command({ processInstanceId: "I", elementId, activation: 1 }, { kind: "completeUserTask", values: [] });
  const inFirst = waitsAfter(json, [begun]).filter((wait) => wait.id.elementId === "Lu").map(completed);
  return { json, tag, nodes: elements.length, scripted: [[begun, ...inFirst, at("T"), at("V")], [begun, at("T"), at("V")]] };
}

function joins(draw: Drawing): Shape {
  const { elements } = draw;
  elements.push(start("S"), gateway("F", "parallel"), gateway("J1", "parallel"), gateway("J2", "parallel"), activity("V", userWork()), end("Ve"));
  draw.lead("S", "F"); draw.lead("F", "V"); draw.lead("V", "Ve");
  const lanes = ["J1", "J1", "J2", "J2", ...(draw.rand(2) === 0 ? ["stray"] : [])].map((target, index) => ({ id: `L${String(index + 1)}`, target, group: draw.rand(3) }));
  const groups = [0, 1, 2].map((group) => lanes.filter((lane) => lane.group === group)).filter((group) => group.length > 0);
  const tags = groups.map((group, index) => {
    const split = `P${String(index + 1)}`;
    // A split of one lane would be no split: the lane hangs on `F` itself.
    const from = group.length > 1 ? split : "F";
    if (group.length > 1) { elements.push(gateway(split, "parallel")); draw.lead("F", split); }
    return `(${group.map(({ id, target }) => {
      const waits = target === "stray" ? 1 : draw.rand(3);
      elements.push(waits === 0 ? activity(id, userWork()) : catchEvent(id, waits === 1 ? present("y") : signal()));
      draw.lead(from, id);
      const source = ["U", "y?", "Signal"][waits]!;
      if (target !== "stray") { draw.lead(id, target); return `${source}->${target}`; }
      elements.push(throwing(`${id}t`, signalThrow), end(`${id}e`)); draw.lead(id, `${id}t`); draw.lead(`${id}t`, `${id}e`);
      return `${source}->throw`;
    }).join(" || ")})`;
  });
  const tag = `joins ${tags.join(" ")} J1->${draw.path("J1", null)} J2->${draw.path("J2", null)}`;
  const json = draw.json();
  const lane = (id: string): boolean => /^L\d$/u.test(id);
  const written = command({ processInstanceId: "I", elementId: "V", activation: 1 }, { kind: "setVariables", values: given(["y"]) });
  return { json, tag, nodes: elements.length, scripted: [[...completing(json, [begun], lane), written], completing(json, [begun, written], lane)] };
}

/** `count` distinct models of `seed`, two in five of copies and one each of Calls, callers and joins. */
export function occurrenceShapes(seed: number, count: number, attempts = count * 20): Shape[] {
  const seen = new Set<string>();
  const found: Shape[] = [];
  for (let drawn = 0; drawn < attempts && found.length < count; drawn += 1) {
    const draw = new Drawing(seededPick(seed * 65_537 + drawn));
    const shape = [copies, copies, calls, callers, joins][draw.rand(5)]!(draw);
    if (seen.has(shape.tag)) continue;
    seen.add(shape.tag);
    found.push(shape);
  }
  return found;
}
