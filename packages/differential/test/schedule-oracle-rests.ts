/**
 * The schedule oracle's shapes that reach, in one closure and beside other live work, six places of `Reached` the other families reach
 * without a choice of orders that bears on them, or in no admitted model (as of 2026-12-28):
 *
 * - **fed**: a join `J` stands through the rest at which the join `K` fires, and a line `K` leads to brings its last token while another
 *   line of `K`'s still runs;
 * - **freed**: the Inclusive join `J` holds a token of an earlier input, and a Gateway's choice, made while two other lines run, takes the last way to it;
 * - **outstanding**: two lines open a wait each, so either may open first;
 * - **failed**: two lines meet at a join, which an uncaught Error End follows. A line still live where an instance fails would run in some
 *   orders and not in others, which their journals show, so an admitted model has its choices before the failure alone;
 * - **holders**: a join in a sequential loop fires in one instance after the other;
 * - **round**: a join in a parallel loop fires in both instances at one rest, fed by one Signal that a catch in each hears. Of its two arrivals one stands
 *   since the input before, or both come from the catch, so that the lines part and meet in the closure.
 *
 * The User Task `U` starts the closure, for `round` after `T` has entered the loop, at the root or in a Sub-Process. Each line writes one
 * of two names or passes, so that some models race, and at times the lines of `failed` do not meet, which races whatever they do. A loop
 * holds nothing but the join's lines and what follows them: admission refuses a write, or a throw some catch hears, that instances side by
 * side both run, and each of the three looped joins `merges` draws from seed 626685765 has one.
 */
import { activity, catchEvent, end, flow, gateway, hears, loop, scope, start, throws, userWork, writer } from "../../kernel/test/admission-refusal-support.ts";

import { Drawing, begun, command } from "./schedule-oracle-occurrences.ts";
import { Reached } from "./schedule-oracle-reach.ts";
import { distinctShapes } from "./schedule-oracle-results.ts";
import type { Shape } from "./schedule-oracle-shapes.ts";

type Json = Record<string, unknown>;

export const restKinds = [Reached.Fed, Reached.Freed, Reached.Outstanding, Reached.Failed, Reached.Holders, Reached.Round] as const;
export type RestKind = typeof restKinds[number];
export type RestShape = Shape & Readonly<{ kind: RestKind }>;

const raise: Json = { error: { payload: { code: "E", message: null } } };

/** One model, of the draws in order: the kind, whether a Sub-Process holds it, for `failed` whether its lines meet, for `round` whether they part in the closure, and what each line does. */
export function rests(draw: Drawing): RestShape {
  const { elements } = draw;
  const add = (...drawn: Json[]): void => { elements.push(...drawn); };
  const path = (...ids: string[]): void => { for (const [index, id] of ids.slice(1).entries()) draw.lead(ids[index]!, id); };
  const kind = restKinds[draw.rand(restKinds.length)]!;
  const level = draw.rand(2) === 0 ? null : "O";
  const told: string[] = [];
  /** Lines `ids` in `around` that begin beside each other after `from`, each a write or a pass. */
  const linesIn = (around: string | null, from: string, ...ids: string[]): void => {
    for (const id of ids) {
      const name = [null, null, "x", "y"][draw.rand(4)]!;
      if (name === null) add(activity(id, "manual", {}, around));
      else { const [parts, inner] = writer(id, name, id, around); add(...parts); draw.flows.push(...inner); }
      path(from, id);
      told.push(name === null ? id : `${id}(${name})`);
    }
  };
  const lines = (from: string, ...ids: string[]): void => linesIn(level, from, ...ids);
  /** A loop `P` over two items around `inner`. */
  const repeated = (mode: string, ...inner: Json[]): void =>
    add(scope("P", "embedded", {}, { multiInstance: loop({ outputDataItem: null, mode }) }, level), start("Ps", null, [], "P"), gateway("J", "parallel", {}, "P"), end("Pe", "none", "P"), ...inner);
  const parallel = (...ids: string[]): void => add(...ids.map((id) => gateway(id, "parallel", {}, level)));
  const ends = (...ids: string[]): void => add(...ids.map((id) => end(id, "none", level)));

  const first = level === null ? "S" : "Os";
  add(start("S"), activity("U", userWork(), {}, level));
  if (level !== null) { add(scope("O", "embedded"), start("Os", null, [], "O"), end("E")); path("S", "O", "E"); }
  const looped = kind === Reached.Holders || kind === Reached.Round;
  if (!looped) { parallel("F"); path("U", "F"); }
  if (kind === Reached.Freed || kind === Reached.Round) { parallel("F0"); path(first, "F0", "U"); } else path(first, "U");
  switch (kind) {
    case Reached.Fed:
      parallel("K", "K2", "J"); ends("Je", "De");
      lines("F", "A"); path("A", "K", "K2"); path("F", "K"); path("F", "J", "Je");
      lines("K2", "L", "D"); path("L", "J"); path("D", "De");
      break;
    case Reached.Freed:
      add(gateway("J", { inclusive: { candidates: [], default: null } }, {}, level), gateway("G", { exclusive: { candidates: ["G_J"], default: "G_Ge" } }, {}, level));
      ends("Je", "Ge", "De", "Be");
      lines("F0", "M"); path("M", "J", "Je");
      path("F", "G", "Ge"); draw.flows.push(flow("G_J", "G", "J", { simpleBoolean: { body: { isPresent: { name: "way" } } } }));
      lines("F", "D", "B"); path("D", "De"); path("B", "Be");
      break;
    case Reached.Outstanding:
      add(...["V", "W"].map((id) => activity(id, userWork(), {}, level))); ends("Ve", "We");
      lines("F", "A", "B"); path("A", "V", "Ve"); path("B", "W", "We");
      break;
    case Reached.Failed: {
      const beside = draw.rand(4) === 3;
      add(end("X", raise, level));
      lines("F", "A", "B");
      if (beside) { told.push("apart"); ends("Be"); path("A", "X"); path("B", "Be"); } else { parallel("J"); path("A", "J", "X"); path("B", "J"); }
      break;
    }
    case Reached.Holders:
      repeated("sequential", gateway("Pf", "parallel", {}, "P")); ends("Ee");
      path("U", "P", "Ee"); path("Ps", "Pf");
      linesIn("P", "Pf", "A", "B"); path("A", "J", "Pe"); path("B", "J");
      break;
    case Reached.Round: {
      const parting = draw.rand(2) === 1;
      repeated("parallel", catchEvent("C", hears("A"), [], "P")); ends("Ee");
      add(end("X", throws("A"), level), activity("T", userWork(), {}, level));
      path("U", "X"); path("F0", "T", "P", "Ee"); path("C", "J");
      if (parting) {
        told.push("parting"); add(activity("W", userWork(), {}, "P"));
        path("Ps", "C"); draw.flows.push(flow("C_J2", "C", "J")); path("J", "W", "Pe");
      } else {
        add(gateway("Pf", "parallel", {}, "P")); path("Ps", "Pf", "C"); path("Pf", "J");
        linesIn("P", "J", "A"); path("A", "Pe");
      }
      break;
    }
  }
  const done = (elementId: string) => command({ processInstanceId: "I", elementId, activation: 1 }, { kind: "completeUserTask", values: [] });
  const opening = looped ? { ...begun, variables: [{ name: "items", value: { kind: "list", value: ["a", "b"].map((value) => ({ kind: "string", value })) } }] } : begun;
  const scripted = [[opening, ...(kind === Reached.Round ? [done("T")] : []), done("U")]];
  return { json: draw.json(), tag: `rests ${level === null ? "root" : "Sub-Process"} ${kind} ${told.join(" ")}`, nodes: elements.length, scripted, kind };
}

/** `count` distinct models of `seed`. */
export const restShapes = (seed: number, count: number, attempts = count * 20): RestShape[] => distinctShapes(rests, seed, count, attempts) as RestShape[];
