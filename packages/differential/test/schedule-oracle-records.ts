/**
 * The schedule oracle's shapes in which one closure completes two compensable Activities, each with the inputs that reach it, and
 * a later Compensation throw meets both records. `schedule-oracle-shapes.ts` completes the subjects it compensates one input at a
 * time (ledger C27).
 *
 * The subjects `A` and `B` are Sub-Processes or Calls beside each other, or one after the other. Each runs through at once or
 * waits at a User Task, a Signal or a Conditional, itself or one Sub-Process deeper, for what a third path or an Event
 * Sub-Process throws or writes, or for a variable command. An Exclusive Gateway may lead from either to the other or back to
 * itself, whether a run takes that way or not, since a path orders the two handlers, and a second token may enter either while its
 * first occurrence is open, so that one input ends both. The handlers write one name, or one throws
 * the Signal a boundary in the other hears, so that beginning them in either order may commit two results, or one throws the Signal
 * its own boundary hears, which only two runs of it show, or they only wait, `A`'s at times in a process it calls.
 */
import {
  activity, boundary, callWork, catchEvent, compensationTrigger, end, eventSubProcess, flow, gateway, hears, scope, start, text, throwing, throws, userWork, writer,
} from "../../kernel/test/admission-refusal-support.ts";

import { seededPick } from "./schedule-agreement.ts";
import { Drawing, begun, command, completed, given, present, processOf } from "./schedule-oracle-occurrences.ts";
import type { Shape } from "./schedule-oracle-shapes.ts";
import { waitsAfter, type Stimulus } from "./schedule-oracle.ts";

type Json = Record<string, unknown>;

const compensateAll: Json = { compensation: { payload: { activity: null, waitForCompletion: true } } };
const at = (elementId: string, action: Json = { kind: "completeUserTask", values: [] }): Stimulus =>
  command({ processInstanceId: "I", elementId, activation: 1 }, action);

/** What a subject's work waits at; the last two wait for `W`'s Signal and write. */
const bodies = ["-", "U", "Signal", "y?"] as const;

function records(draw: Drawing): Shape {
  const { elements } = draw;
  const writes = draw.rand(2) === 0;
  const add = (...drawn: Json[]): void => { elements.push(...drawn); };
  const path = (pairs: string): void => { for (const pair of pairs.split(" ")) { const [source, target] = pair.split(">") as [string, string]; draw.lead(source, target); } };
  const written = (id: string, name: string, around: string | null, env: Json = {}): void => {
    const [parts, inner] = writer(id, name, id, around, env); add(...parts); draw.flows.push(...inner);
  };
  const processes: Json[] = [];
  const compensable = (id: string): Json => ({ compensationHandlers: [`${id}h`], boundaries: [boundary(`${id}b`, compensationTrigger, { interrupting: false })] });
  const subject = (id: string): string => {
    const [called, deeper, picked] = [draw.rand(4) === 0, draw.rand(4) === 0, draw.rand(6)];
    const body = picked < 2 ? bodies[picked]! : writes ? "y?" : "Signal";
    const level = called ? null : id;
    const around = deeper ? `${id}i` : level;
    add(start(`${id}s`, null, [], level), end(`${id}x`, "none", level));
    add(body === "-" ? activity(`${id}w`, "manual", {}, around) : body === "U" ? activity(`${id}w`, userWork(), {}, around)
      : catchEvent(`${id}w`, body === "Signal" ? hears("Go") : present("y"), [], around));
    if (deeper) {
      add(scope(`${id}i`, "embedded", {}, {}, level), start(`${id}is`, null, [], `${id}i`), end(`${id}ix`, "none", `${id}i`));
      path(`${id}s>${id}i ${id}i>${id}x ${id}is>${id}w ${id}w>${id}ix`);
    } else path(`${id}s>${id}w ${id}w>${id}x`);
    if (called) processes.push(processOf(`${id}P`, [`${id}s`, `${id}x`, deeper ? `${id}i` : `${id}w`]));
    add(called ? activity(id, callWork({ calledElement: text(`${id}P`), outputs: [] }), compensable(id)) : scope(id, "embedded", {}, compensable(id)));
    return `${called ? "Call" : ""}{${deeper ? "{" : ""}${body}${deeper ? "}" : ""}}`;
  };
  add(start("S"), gateway("F", "parallel"), activity("U", userWork()), activity("V", userWork()), throwing("Q", compensateAll), end("E"));
  const inner = [subject("A"), subject("B")];
  const [chained, aside] = [draw.rand(3) === 0, draw.rand(3) === 0];
  // Where `W` throws or writes: on `U`'s way to `V`, or in an Event Sub-Process, which moves no token of the level's own.
  const waker = (around: string | null): void => { if (writes) written("W", "y", around); else add(throwing("W", throws("Go"), around)); };
  if (aside) {
    add(scope("K", eventSubProcess(hears("Wake"), false)), start("Ks", hears("Wake"), [], "K"), end("Ke", "none", "K")); waker("K"); path("Ks>W W>Ke");
    add(throwing("X", throws("Wake"))); path("U>X X>V");
  } else { waker(null); path("U>W W>V"); }
  path("S>F F>U F>A V>Q Q>E");
  if (!chained) path("F>B");
  // The subject a second token enters once `P` completes: two occurrences open at once, which a way back to it does not order.
  const twice = draw.rand(3) === 0 ? (draw.rand(2) === 0 ? "A" : "B") : null;
  if (twice !== null) { add(activity("P", userWork())); path(`F>P P>${twice}`); }
  // The ways out of the two subjects: at most one of them is taken, whatever a start writes, so that no run loops for ever.
  const taken = draw.rand(4);
  const routes = (["A", "B"] as const).map((from, index) => {
    const other = from === "A" ? "B" : "A";
    const on: Array<readonly [string, string]> = [];
    if (from === "A" && chained) draw.lead("A", "B");
    else {
      if (draw.rand(4) !== 0) on.push([other, "other"]);
      if (draw.rand(6) === 0 || (twice === from && draw.rand(2) === 0)) on.push([from, "again"]);
      add(end(`${from}e`));
      if (on.length === 0) draw.lead(from, `${from}e`);
      else {
        const names = on.map(([target]) => `${from}g_${target}`);
        add(gateway(`${from}g`, { exclusive: { candidates: names, default: `${from}g_${from}e` } }));
        path(`${from}>${from}g ${from}g>${from}e`);
        for (const [target, how] of on) draw.flows.push(flow(`${from}g_${target}`, `${from}g`, target, { simpleBoolean: { body: how === "other" && taken === index + 1 ? { isPresent: { name: "on" } } : { literal: { value: false } } } }));
      }
    }
    return `${from}${inner[index]!}${from === "A" && chained ? "->B" : on.map(([, how]) => `(${how}${how === "other" && taken === index + 1 ? "!" : ""})`).join("")}`;
  });
  const marked: Json = { incoming: [], outgoing: [], forCompensation: true };
  const handlers = (["write || write", "wait || wait", "throw || hear", "throw and hear || wait"] as const)[draw.rand(4)]!;
  if (handlers === "wait || wait") for (const id of ["Ah", "Bh"]) add(activity(id, userWork(), marked));
  else if (handlers === "write || write") for (const id of ["Ah", "Bh"]) written(id, "o", null, marked);
  else if (handlers === "throw and hear || wait") {
    const [both, waiting] = (twice ?? "A") === "A" ? ["Ah", "Bh"] : ["Bh", "Ah"];
    add(scope(both, "embedded", {}, marked), start("Hs", null, [], both), throwing("T", throws("Told"), both), activity("H", userWork(), { boundaries: [boundary("Hn", hears("Told"), { interrupting: false })] }, both),
      activity("Hd", userWork(), {}, both), end("He", "none", both), activity(waiting, userWork(), marked));
    path("Hs>T T>H H>He Hn>Hd Hd>He");
  } else {
    const [thrower, hearer] = draw.rand(2) === 0 ? ["Ah", "Bh"] : ["Bh", "Ah"];
    add(scope(thrower, "embedded", {}, marked), start("Ts", null, [], thrower), throwing("T", throws("Told"), thrower), activity("Tu", userWork(), {}, thrower), end("Te", "none", thrower));
    path("Ts>T T>Tu Tu>Te");
    add(scope(hearer, "embedded", {}, marked), start("Hs", null, [], hearer), activity("H", userWork(), { boundaries: [boundary("Hn", hears("Told"), { interrupting: false })] }, hearer),
      activity("Hd", userWork(), {}, hearer), end("He", "none", hearer));
    path("Hs>H H>He Hn>Hd Hd>He");
  }
  const calls = handlers === "wait || wait" && draw.seldom(2);
  if (calls) {
    elements.splice(elements.findIndex((each) => ((each.activity as Json | undefined)?.header as Json | undefined)?.id === "Ah"), 1,
      activity("Ah", callWork({ calledElement: text("AhP"), outputs: [] }), marked), start("Cs"), activity("Cw", userWork()), end("Cx"));
    path("Cs>Cw Cw>Cx");
    processes.push(processOf("AhP", ["Cs", "Cw", "Cx"]));
  }
  const tag = `records ${chained ? "chain" : "fork"} ${routes.join(" ")} ${aside ? "aside " : ""}${twice === null ? "" : `twice ${twice} `}${writes ? "write" : "throw"}, ${handlers}${calls ? " in a Call" : ""}`;
  const json = draw.json(processes);
  const first = { ...begun, variables: given(["on"]) } as Stimulus;
  const inside = (after: readonly Stimulus[]): Stimulus[] => waitsAfter(json, after).filter((wait) => /^[AB]w$/u.test(wait.id.elementId) && wait.userTask !== undefined).map(completed);
  const opened = twice === null ? [first] : [first, at("P")];
  const early = [...opened, ...inside(opened)];
  const late = [...opened, at("U")];
  const commanded = [...early, at("U", { kind: "setVariables", values: given(["y"]) })];
  return { json, tag, nodes: elements.length, scripted: [[...early, at("U"), at("V")], [...late, ...inside(late), at("V")], ...(writes ? [[...commanded, at("U"), at("V")]] : [])] };
}

/** `count` distinct models of `seed`. */
export function recordShapes(seed: number, count: number, attempts = count * 20, wide = false): Shape[] {
  const seen = new Set<string>();
  const found: Shape[] = [];
  for (let drawn = 0; drawn < attempts && found.length < count; drawn += 1) {
    const shape = records(new Drawing(seededPick(seed * 65_537 + drawn), wide));
    if (seen.has(shape.tag)) continue;
    seen.add(shape.tag);
    found.push(shape);
  }
  return found;
}
