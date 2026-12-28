/**
 * The schedule oracle's shapes that reach, in one closure and beside other live work, four places of `Reached` the other families reach
 * without a choice of orders that bears on them:
 *
 * - **fed**: a join `J` stands through the rest at which the join `K` fires, and a line `K` leads to brings its last token while another
 *   line of `K`'s still runs;
 * - **freed**: the Inclusive join `J` holds a token of an earlier input, and a Gateway's choice, made while two other lines run, takes the last way to it;
 * - **outstanding**: two lines open a wait each, so either may open first;
 * - **failed**: two lines meet at a join, which an uncaught Error End follows. A line still live where an instance fails would run in some
 *   orders and not in others, which their journals show, so an admitted model has its choices before the failure alone.
 *
 * The User Task `U` starts the closure, at the root or in a Sub-Process. Each line writes one of two names or passes, so that some models race,
 * and at times the lines of `failed` do not meet, which races whatever they do.
 */
import { activity, end, flow, gateway, scope, start, userWork, writer } from "../../kernel/test/admission-refusal-support.ts";

import { Drawing, begun, command } from "./schedule-oracle-occurrences.ts";
import { Reached } from "./schedule-oracle-reach.ts";
import { distinctShapes } from "./schedule-oracle-results.ts";
import type { Shape } from "./schedule-oracle-shapes.ts";

type Json = Record<string, unknown>;

export const restKinds = [Reached.Fed, Reached.Freed, Reached.Outstanding, Reached.Failed] as const;
export type RestKind = typeof restKinds[number];
export type RestShape = Shape & Readonly<{ kind: RestKind }>;

const raise: Json = { error: { payload: { code: "E", message: null } } };

/** One model, of the draws in order: the kind, whether a Sub-Process holds it, for `failed` whether its lines meet, and what each line does. */
export function rests(draw: Drawing): RestShape {
  const { elements } = draw;
  const add = (...drawn: Json[]): void => { elements.push(...drawn); };
  const path = (...ids: string[]): void => { for (const [index, id] of ids.slice(1).entries()) draw.lead(ids[index]!, id); };
  const kind = restKinds[draw.rand(restKinds.length)]!;
  const level = draw.rand(2) === 0 ? null : "O";
  const told: string[] = [];
  /** Lines `ids` that begin beside each other after `from`, each a write or a pass. */
  const lines = (from: string, ...ids: string[]): void => {
    for (const id of ids) {
      const name = [null, null, "x", "y"][draw.rand(4)]!;
      if (name === null) add(activity(id, "manual", {}, level));
      else { const [parts, inner] = writer(id, name, id, level); add(...parts); draw.flows.push(...inner); }
      path(from, id);
      told.push(name === null ? id : `${id}(${name})`);
    }
  };
  const parallel = (...ids: string[]): void => add(...ids.map((id) => gateway(id, "parallel", {}, level)));
  const ends = (...ids: string[]): void => add(...ids.map((id) => end(id, "none", level)));

  const first = level === null ? "S" : "Os";
  add(start("S"), activity("U", userWork(), {}, level), gateway("F", "parallel", {}, level));
  if (level !== null) { add(scope("O", "embedded"), start("Os", null, [], "O"), end("E")); path("S", "O", "E"); }
  path("U", "F");
  if (kind === Reached.Freed) { parallel("F0"); path(first, "F0", "U"); } else path(first, "U");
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
  }
  const scripted = [[begun, command({ processInstanceId: "I", elementId: "U", activation: 1 }, { kind: "completeUserTask", values: [] })]];
  return { json: draw.json(), tag: `rests ${level === null ? "root" : "Sub-Process"} ${kind} ${told.join(" ")}`, nodes: elements.length, scripted, kind };
}

/** `count` distinct models of `seed`. */
export const restShapes = (seed: number, count: number, attempts = count * 20): RestShape[] => distinctShapes(rests, seed, count, attempts) as RestShape[];
