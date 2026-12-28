/**
 * The schedule oracle's shapes in which a compensation handler runs on after the Sub-Process that declares it has completed, which no
 * other generator draws: elsewhere the throw stands in that Scope or nothing waits in the handler. `P` completes, the throw `Q` beside
 * it begins `P`'s Compensation Event Sub-Process `V`, and `V` waits at a User Task until one input brings its work beside work at
 * `P` or behind it. The places differ in what a check that takes `V` to stand in `P` would excuse: an interruption of a later round of
 * `P`, that round's completion, the boundary of `P` that contests a condition with a catch in `V`, an Activity held behind `P` beside a
 * split in `V`, a join behind `P` beside one in `V`, and a held later round of `P` beside a catch in `V` on the name that releases it.
 *
 * What follows on either side writes the name both share or one of its own, asks for the shared one, or waits. The Signal is thrown by
 * `V` itself or beside it, and a round is not always drawn, so that some models of each place keep one result.
 */
import {
  activity, boundary, catchEvent, compensationTrigger, end, eventSubProcess, flow, gateway, hears, mapping, scope, start, throwing, throws, userWork, variable, writer,
} from "../../kernel/test/admission-refusal-support.ts";

import { Drawing, begun, command, completed, given, present } from "./schedule-oracle-occurrences.ts";
import { distinctShapes } from "./schedule-oracle-results.ts";
import type { Shape } from "./schedule-oracle-shapes.ts";
import { waitsAfter, type Stimulus } from "./schedule-oracle.ts";

type Json = Record<string, unknown>;

/** What a handler taken to stand in `P` would excuse, and the User Tasks that lead there, one after the other. */
const places = {
  interrupted: ["A", "U2", "VU", "U3"], completing: ["A", "U3", "A", "U2", "VU", "U3"], contesting: ["A", "U2", "VU", "U3"],
  releasing: ["A", "U2", "VU"], joining: ["A", "U2", "VU", "VB", "U3"], holding: ["A", "U2", "VU", "U3"],
} as const;
type Place = keyof typeof places;
export const outlivingPlaces = Object.keys(places) as readonly Place[];

const compensateAll: Json = { compensation: { payload: { activity: null, waitForCompletion: true } } };
const awaitsD: Json = { inputs: [mapping("in", variable("d"), "dataAssociation")] };
const asks = (name: string): Json => ({ simpleBoolean: { body: { isPresent: { name } } } });

function outliving(draw: Drawing): Shape {
  const { elements } = draw;
  const add = (...drawn: Json[]): void => { elements.push(...drawn); };
  const path = (pairs: string): void => { for (const pair of pairs.split(" ")) { const [source, target] = pair.split(">") as [string, string]; draw.lead(source, target); } };
  const one = <T>(...of: readonly T[]): T => of[draw.rand(of.length)]!;
  const place = one(...outlivingPlaces);
  const writes = (id: string, name: string, around: string | null, over: Json = {}): void => {
    const [parts, flows] = writer(id, name, id, around, over);
    add(...parts);
    draw.flows.push(...flows);
  };
  /**
   * One step between `from` and `to` in the level `around`: `V` asks for the shared name most, and what stands beside it writes that name
   * most, since such a pair is what an order decides; where a first round has written it, `V` writes it most too.
   */
  const work = (id: string, from: string, to: string, around: string | null): string => {
    const most = around === "V" && place !== "completing" ? "asks x" : "writes x";
    const kind = one("writes x", "asks x", most, most, `writes ${id}`, "waits");
    path(`${from}>${id}`);
    if (kind === "asks x") {
      add(gateway(id, { exclusive: { candidates: [`${id}_${id}1`], default: `${id}_${id}0` } }, {}, around), activity(`${id}1`, userWork(), {}, around), activity(`${id}0`, userWork(), {}, around));
      draw.flows.push(flow(`${id}_${id}1`, id, `${id}1`, asks("x")));
      path(`${id}>${id}0 ${id}0>${to} ${id}1>${to}`);
      return kind;
    }
    if (kind === "waits") add(activity(id, userWork(), {}, around));
    else writes(id, kind === "writes x" ? "x" : `o${id}`, around);
    path(`${id}>${to}`);
    return kind;
  };
  /** The User Task `U3` beside everything, and what it leads to. */
  const beside = (next: Json | string): void => {
    add(activity("U3", userWork()), end("Ye"));
    if (typeof next === "string") writes("Y", next, null); else add(next);
    path("F>U3 U3>Y Y>Ye");
  };
  const calls = (): void => beside(throwing("Y", throws("Go")));

  add(start("S"), gateway("F", "parallel"), activity("U2", userWork()), throwing("Q", compensateAll), end("Qe"), end("Z"));
  path("S>F F>U2 U2>Q Q>Qe");
  // A later round of `P` stands at `A`; without one, nothing of `P` is left when `V` runs on.
  const rounds = place !== "joining" && place !== "releasing" && draw.rand(6) !== 0;
  const after = rounds ? "D" : "Z";
  if (rounds) {
    add(gateway("M", { exclusive: { candidates: [], default: "M_P" } }), gateway("D", { exclusive: { candidates: ["D_Z"], default: "D_M" } }));
    path("F>M M>P D>M");
    draw.flows.push(flow("D_Z", "D", "Z", asks("stop")));
  } else if (place !== "joining") path("F>P");

  const interrupting = draw.rand(4) !== 0;
  const bound = place === "interrupted" ? hears("Go") : place === "contesting" ? present("y") : null;
  add(scope("P", "embedded", {}, { compensationHandlers: ["V"], ...(bound === null ? {} : { boundaries: [boundary("Bs", bound, { interrupting })] }), ...(place === "holding" ? awaitsD : {}) }),
    start("Ps", null, [], "P"), activity("A", userWork(), {}, "P"), end("Pe", "none", "P"),
    scope("V", eventSubProcess(compensationTrigger, true), {}, {}, "P"), start("Vs", compensationTrigger, [], "V"), activity("VU", userWork(), {}, "V"), end("Ve", "none", "V"));
  path("Vs>VU");

  let behind: string;
  if (place === "completing") { add(catchEvent("K2", hears("Go"), [], "P")); path("Ps>A A>K2 K2>Pe"); }
  else if (place === "holding") { path("A>Pe"); } else path("Ps>A A>Pe");
  if (bound !== null) { add(end("We")); behind = `${interrupting ? "int" : "non"} ${work("W", "Bs", "We", null)}`; path(`P>${after}`); }
  else if (place === "completing") behind = work("W", "P", after, null);
  else if (place === "holding") { behind = work("W", "Ps", "A", "P"); path(`P>${after}`); }
  else if (place === "releasing") { const name = one("x", "x", "oX"); writes("X", name, null, awaitsD); path("P>X X>Z"); behind = `held, writes ${name}`; }
  else {
    add(gateway("G", "parallel"), catchEvent("K2", hears("Go")), gateway("J", "parallel"));
    path("F>G G>P G>K2 P>J K2>J");
    behind = work("W", "J", "Z", null);
  }

  let inside: string;
  if (place === "releasing") {
    add(gateway("G2", "parallel", {}, "V"), end("Va", "none", "V"));
    writes("VD", "d", "V");
    path("VU>G2 G2>VD VD>Va");
    inside = `writes d || ${work("VW", "G2", "Ve", "V")}`;
  } else if (place === "joining") {
    add(gateway("G2", "parallel", {}, "V"), catchEvent("K1", hears("Go"), [], "V"), activity("VB", userWork(), {}, "V"), gateway("J2", "parallel", {}, "V"));
    path("VU>G2 G2>K1 G2>VB K1>J2 VB>J2");
    calls();
    inside = `join, ${work("VW", "J2", "Ve", "V")}`;
  } else if (place === "contesting" || place === "holding") {
    const name = place === "holding" ? "d" : "y";
    add(catchEvent("K1", present(name), [], "V"));
    path("VU>K1");
    beside(name);
    inside = `catch ${name}, ${work("VW", "K1", "Ve", "V")}`;
  } else {
    // A first round of `P` takes the one Signal from beside `V`.
    const own = place === "completing" || draw.rand(2) === 0;
    add(own ? throwing("K1", throws("Go"), "V") : catchEvent("K1", hears("Go"), [], "V"));
    path("VU>K1");
    if (!own || place === "completing") calls();
    inside = `${own ? "throw" : "catch"}, ${work("VW", "K1", "Ve", "V")}`;
  }

  const json = draw.json();
  const held = place === "holding";
  let stimuli: Stimulus[] = [held ? { ...begun, variables: given(["d"]) } : begun];
  if (held) for (const wait of waitsAfter(json, stimuli).filter(({ id }) => id.elementId === "A")) stimuli = [...stimuli, command(wait.id, { kind: "removeVariables", names: ["d", "x"] })];
  for (const id of places[place]) {
    const next = waitsAfter(json, stimuli).findLast((wait) => wait.userTask !== undefined && wait.id.elementId === id);
    if (next !== undefined) stimuli = [...stimuli, completed(next)];
  }
  return { json, nodes: elements.length, scripted: [stimuli], tag: `outliving ${place}: V{${inside}} || P${rounds ? " in rounds" : ""}->${behind}` };
}

/** `count` distinct models of `seed`. */
export const outlivingShapes = (seed: number, count: number, attempts = count * 20): Shape[] => distinctShapes(outliving, seed, count, attempts);
