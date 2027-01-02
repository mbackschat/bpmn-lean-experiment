/**
 * The schedule oracle's shapes in which a raise leaves the place it is made in, a path of the same input beside it, which no other
 * generator draws: they raise on a Scope's own path or from an effect's result alone, and none has a Transaction. An Error, an
 * Escalation or, for the handler of a Cancel, either of them is raised on `P`'s own path, in a compensation handler of `P`, in `P`'s
 * Compensation Event Sub-Process, in its Error Event Sub-Process or in one a Signal starts, interrupting or not, at times one
 * Sub-Process deeper. `P` or the Scope `O` around it has a boundary, an Event Sub-Process or both that name the raised code, another
 * or none, or has no catcher.
 *
 * A User Task stands before the raise, so that one input reaches it, and between them a Signal throw or a write, or nothing. A path
 * beside `P`, and at times one in it, waits for that Signal or that write and then writes, waits or throws. Whether the raise is
 * taken decides whether that path goes on (BPMN 2.0.2 Table 10.88, §13.5.4), so a catcher admission trusts and the run does not
 * offer shows as a race.
 */
import {
  activity, boundary, cancelTrigger, catchEvent, compensationTrigger, end, errorTrigger, escalationTrigger, eventSubProcess, gateway, hears, scope, start, throwing, throws, userWork, writer,
} from "../../kernel/test/admission-refusal-support.ts";

import { Drawing, begun, completing, present } from "./schedule-oracle-occurrences.ts";
import { distinctShapes } from "./schedule-oracle-results.ts";
import type { Shape } from "./schedule-oracle-shapes.ts";

type Json = Record<string, unknown>;

/** Where the raise is made, and which User Tasks lead there: `A` on `P`'s own path, `U` before the throw that starts `V` by its Signal. */
const places = {
  handler: ["A"], cancelled: ["A"], undoing: ["A"], again: ["A"], interrupting: ["U"], beside: ["U"], own: [],
} as const;
type Place = keyof typeof places;
export const exitPlaces = Object.keys(places) as readonly Place[];

const compensateAll: Json = { compensation: { payload: { activity: null, waitForCompletion: true } } };
const forCompensation: Json = { incoming: [], outgoing: [], forCompensation: true };

function exits(draw: Drawing): Shape {
  const { elements } = draw;
  const add = (...drawn: Json[]): void => { elements.push(...drawn); };
  const path = (pairs: string): void => { for (const pair of pairs.split(" ")) { const [source, target] = pair.split(">") as [string, string]; draw.lead(source, target); } };
  const one = <T>(...of: readonly T[]): T => of[draw.rand(of.length)]!;
  const place = one(...exitPlaces);
  const kind = place === "again" ? "error" : one("error", "error", "error", "escalation", "none");
  const raised: Json | string = kind === "none" ? "none" : { [kind]: { payload: { code: "E", ...(kind === "error" ? { message: null } : {}) } } };
  const trigger = (code: string | null): Json => (kind === "escalation" ? escalationTrigger({ code }) : errorTrigger({ code }));
  const code = (): string | null => one("E", "E", "F", null);
  const wakes = one("throw", "throw", "write", "nothing");

  /** The raise after `from` in the Scope `around`, behind a User Task and what wakes the paths beside it. */
  const raise = (around: string, from = `${around}S`): string => {
    const deeper = place !== "undoing" && draw.rand(4) === 0;
    const inner = deeper ? "I" : around;
    if (deeper) { add(scope("I", "embedded", {}, {}, around), start("IS", null, [], "I"), end("Ie", "none", around)); path(`${from}>I I>Ie`); }
    add(activity("R", userWork(), {}, inner), end("X", raised, inner));
    path(`${deeper ? "IS" : from}>R`);
    if (wakes === "nothing") path("R>X");
    else {
      if (wakes === "throw") add(throwing("T", throws("Go"), inner));
      else { const [parts, flows] = writer("T", "y", "T", inner); add(...parts); draw.flows.push(...flows); }
      path("R>T T>X");
    }
    return deeper ? "{raise}" : "raise";
  };

  add(start("S"), gateway("F", "parallel")); path("S>F");
  const outer = draw.rand(3) === 0 ? "O" : null;
  const catching = one("boundary", "boundary", "handler", "handler", "both", "none");
  const host = outer === null ? "P" : one("P", "O");
  const codes: string[] = [];
  const taken = (id: string, around: string | null): void => {
    const after = one("end", "wait", "write");
    add(end(`${id}e`, "none", around));
    if (after === "end") { path(`${id}>${id}e`); return; }
    if (after === "wait") add(activity(`${id}w`, userWork(), {}, around));
    else { const [parts, flows] = writer(`${id}w`, "z", id, around); add(...parts); draw.flows.push(...flows); }
    path(`${id}>${id}w ${id}w>${id}e`);
  };
  const boundaries: Json[] = [];
  if (catching === "boundary" || catching === "both") {
    const named = code();
    codes.push(`bound ${named ?? "any"}`);
    boundaries.push(boundary("B", trigger(named), { interrupting: kind !== "escalation" || draw.rand(2) === 0 }));
    taken("B", host === "P" ? outer : null);
  }
  if (catching === "handler" || catching === "both") {
    const drawn = code();
    // `V` catches "E" there already, and one Scope has one catcher for a code.
    const named = place === "again" && host === "P" && drawn === "E" ? null : drawn;
    codes.push(`event ${named ?? "any"}`);
    add(scope("C", eventSubProcess(trigger(named), true), {}, {}, host), start("Cs", trigger(named), [], "C"));
    taken("Cs", "C");
  }
  const cancelled = place === "cancelled";
  const own = { boundaries: [...(host === "P" ? boundaries : []), ...(cancelled ? [boundary("Cb", cancelTrigger)] : [])], ...(place === "undoing" ? { compensationHandlers: ["V"] } : {}) };
  if (outer !== null) {
    add(scope("O", "embedded", {}, { boundaries: host === "O" ? boundaries : [] }), start("Os", null, [], "O"), end("Oe"));
    path("F>O O>Oe Os>P");
  } else path("F>P");
  add(scope("P", cancelled ? { transaction: { payload: { method: "compensate" } } } : "embedded", {}, own, outer), start("PS", null, [], "P"));
  if (cancelled) taken("Cb", outer);

  // Only `P` with a handler of its own is compensated once it has ended (`compensation.implicit`).
  add(end("Pe", "none", outer));
  if (place === "undoing") { add(throwing("Q", compensateAll, outer)); path("P>Q Q>Pe"); } else path("P>Pe");

  // Only a `P` that ends is compensated by the later throw, so nothing waits in it there.
  const waiting = place !== "undoing" && draw.rand(3) === 0;
  let level = "PS";
  if (waiting) { add(gateway("G", "parallel", {}, "P")); path("PS>G"); level = "G"; }
  let made: string;
  if (place === "own") made = raise("P", level);
  else {
    add(activity("A", userWork(), place === "handler" || cancelled ? { compensationHandlers: ["H"], boundaries: [boundary("Ab", compensationTrigger, { interrupting: false })] } : {}, "P"));
    path(`${level}>A`);
    const last = place === "again" ? raised : cancelled ? "cancel" : "none";
    add(end("Ae", last, "P"));
    if (place === "handler") { add(throwing("Q", compensateAll, "P")); path("A>Q Q>Ae"); } else path("A>Ae");
    if (place === "handler" || cancelled) {
      add(scope("H", "embedded", {}, forCompensation, "P"), start("HS", null, [], "H"));
      made = raise("H");
    } else {
      const starts = place === "undoing" ? compensationTrigger : place === "again" ? errorTrigger({ code: "E" }) : hears("Now");
      add(scope("V", eventSubProcess(starts, place !== "beside"), {}, {}, "P"), start("VS", starts, [], "V"));
      made = raise("V");
    }
  }
  if (place === "interrupting" || place === "beside") { add(activity("U", userWork()), throwing("N", throws("Now")), end("Ne")); path("F>U U>N N>Ne"); }

  /** A path that the Signal or the write beside the raise wakes. */
  const woken = (id: string, from: string, around: string | null): string => {
    add(catchEvent(id, wakes === "write" ? present("y") : hears("Go"), [], around));
    path(`${from}>${id}`);
    return draw.path(id, around);
  };
  const outside = woken("K", "F", null);
  const inside = waiting ? ` inside ${woken("L", "G", "P")}` : "";
  const json = draw.json();
  const awaited: readonly string[] = [...places[place], "R"];
  return {
    json, nodes: elements.length, scripted: [completing(json, [begun], (id) => awaited.includes(id))],
    tag: `exits ${place}: ${kind} ${made}, ${wakes} before; ${host}${outer === null ? "" : " in O"} catches ${codes.join(" and ") || "nothing"}; outside ${outside}${inside}`,
  };
}

/** `count` distinct models of `seed`. */
export const exitShapes = (seed: number, count: number, attempts = count * 20): Shape[] => distinctShapes(exits, seed, count, attempts);
