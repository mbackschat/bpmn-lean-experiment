/**
 * The schedule oracle's shapes whose closures an effect's result or a Timer begins, which no other generator draws. The
 * Sub-Process `P` holds a Service Task `T` beside a second effect, a Timer or a wait. `T` and `P` carry handlers, boundaries or an
 * Event Sub-Process, on a business Error, a Timer, a Signal or a condition, and what follows a result or a handler is one step or
 * two beside each other: a write a condition reads, a throw of the Signal, a wait, an effect or an Error `P` may catch. So the
 * result of `T`, its Error among them, may run beside a write that interrupts `P`, and a Timer fires beside what cancels another
 * Timer. Outside `P` one or two waits hear what happens in it.
 *
 * The scripted sequences answer each open effect and fire each open Timer of the started instance, and then each that is still open;
 * the oracle's own search adds the other commands (`commandsFor`).
 */
import {
  activity, boundary, catchEvent, duration, end, errorTrigger, eventSubProcess, gateway, scope, serviceWork, signal, signalThrow, start, throwing, userWork, writer,
} from "../../kernel/test/admission-refusal-support.ts";

import { seededPick } from "./schedule-agreement.ts";
import { Drawing, begun, present } from "./schedule-oracle-occurrences.ts";
import type { Shape } from "./schedule-oracle-shapes.ts";
import { hostInputsAfter, lastClosure, type Bounds, type Stimulus } from "./schedule-oracle.ts";

type Json = Record<string, unknown>;

/** The scripted sequences come first, then the search as far as it gets. */
export const resultBounds: Bounds = { depth: 1, cap: 120, total: 900 };

const effect = (): Json => serviceWork("urn:p", "urn:o", null, true);
const raises = (code: string): Json => ({ error: { payload: { code, message: null } } });

function results(draw: Drawing): Shape {
  const { elements } = draw;
  const add = (...drawn: Json[]): void => { elements.push(...drawn); };
  const one = <T>(...of: readonly T[]): T => of[draw.rand(of.length)]!;
  let count = 0;
  const fresh = (prefix: string): string => `${prefix}${String((count += 1))}`;
  const seconds = (): Json => duration(one("PT1S", "PT1S", "PT2S"));

  /** One step after `from` in the level `around`, up to its End, without a throw where it would fire `from` `again` for ever. */
  const step = (from: string, around: string | null, again: boolean): string => {
    const drawn = one("write", "write", "write", "throw", "throw", "wait", "timer", "effect", "hear", around === null ? "end" : "raise", "end");
    const kind = again && drawn === "throw" ? "wait" : drawn;
    const id = fresh("N");
    if (kind === "raise") { add(end(id, raises("E1"), around)); draw.lead(from, id); return "Error"; }
    const done = `${id}e`;
    add(end(done, "none", around));
    if (kind === "end") { draw.lead(from, done); return "-"; }
    // Most writes are of a name of their own, so that most models keep one result.
    const name = one("a", "b", `o${id}`, `o${id}`);
    if (kind === "write") { const [parts, inner] = writer(id, name, id, around); add(...parts); draw.flows.push(...inner); }
    if (kind === "throw") add(throwing(id, signalThrow, around));
    if (kind === "wait") add(activity(id, userWork(), {}, around));
    if (kind === "timer") add(catchEvent(id, seconds(), [], around));
    if (kind === "effect") add(activity(id, effect(), {}, around));
    if (kind === "hear") add(catchEvent(id, signal(), [], around));
    draw.lead(from, id); draw.lead(id, done);
    return { write: `W(${name})`, throw: "throw", wait: "U", timer: "Timer", effect: "Effect", hear: "Signal" }[kind];
  };
  /** One step after `from`, or two beside each other. */
  const follow = (from: string, around: string | null, again = false): string => {
    if (draw.rand(2) === 0) return step(from, around, again);
    const split = fresh("G");
    add(gateway(split, "parallel", {}, around)); draw.lead(from, split);
    return `(${step(split, around, again)} || ${step(split, around, again)})`;
  };
  const trigger = (kind: string): Json => (kind === "Error" ? errorTrigger({ code: "E1" }) : kind === "Timer" ? seconds() : kind === "Signal" ? signal() : present(kind));
  /** The boundary `id` on `kind`, whose path runs in `around`; an Error always interrupts. */
  const guarded = (id: string, kind: string, around: string | null): readonly [Json, string] => {
    const interrupting = kind === "Error" || draw.rand(3) !== 0;
    return [boundary(id, trigger(kind), { interrupting }), `${interrupting ? "int" : "non"} ${kind}->${follow(id, around, !interrupting && kind === "Signal")}`];
  };

  add(start("S"), gateway("F", "parallel"), end("E"), start("Ps", null, [], "P"), gateway("Pf", "parallel", {}, "P"));
  draw.lead("S", "F"); draw.lead("F", "P"); draw.lead("P", "E"); draw.lead("Ps", "Pf"); draw.lead("Pf", "T");
  const own = [...(draw.rand(2) === 0 ? ["Error"] : []), ...(draw.rand(3) === 0 ? [one("Timer", "a", "Signal")] : [])].map((kind, index) => guarded(`B${String(index)}`, kind, "P"));
  add(activity("T", effect(), { boundaries: own.map(([attached]) => attached) }, "P"));
  const after = follow("T", "P");
  const beside = one("effect", "timer", "timer", "wait");
  add(beside === "effect" ? activity("T2", effect(), {}, "P") : beside === "timer" ? catchEvent("T2", seconds(), [], "P") : activity("T2", userWork(), {}, "P"));
  draw.lead("Pf", "T2");
  const second = follow("T2", "P");
  const around = [one("a", "a", "Signal", "Timer", "Error"), ...(draw.rand(3) === 0 ? [one("b", "Timer", "Error")] : [])].map((kind, index) => guarded(`C${String(index)}`, kind, null));
  add(scope("P", "embedded", {}, { boundaries: around.map(([attached]) => attached) }));
  const inner = draw.rand(3) === 0 ? one("Error", "Timer", "a", "b", "Signal") : null;
  let handler = "";
  if (inner !== null) {
    const interrupting = inner === "Error" || draw.rand(2) === 0;
    add(scope("V", eventSubProcess(trigger(inner), interrupting), {}, { incoming: [], outgoing: [] }, "P"), start("Vs", trigger(inner), [], "V"));
    handler = `, Event ${interrupting ? "int" : "non"} ${inner}->${follow("Vs", "V", !interrupting && inner === "Signal")}`;
  }
  const watchers = Array.from({ length: 1 + draw.rand(2) }, (_, index) => {
    const id = `L${String(index)}`;
    const kind = one("Signal", "a", "b", "Timer");
    add(catchEvent(id, trigger(kind))); draw.lead("F", id);
    return `${kind}->${follow(id, null)}`;
  });
  const tag = `results P{T(${own.map(([, how]) => how).join(", ")})->${after} || ${beside}->${second}${handler}}(${around.map(([, how]) => how).join(", ")}) || ${watchers.join(" || ")}`;
  const json = draw.json();
  const firsts = hostInputsAfter(json, [begun]).map((input): Stimulus[] => [begun, input]);
  const pairs = firsts.flatMap((sequence) => hostInputsAfter(json, sequence).map((input) => [...sequence, input]));
  return { json, tag, nodes: elements.length, scripted: [...firsts, ...pairs.slice(0, 12)] };
}

/** The open Timers and effects the last input of `stimuli` cancels, by element, the one it answers not among them. */
export function cancelledHostWaits(json: Json, stimuli: readonly Stimulus[]): string[] {
  const elementOf = (stimulus: Stimulus): string => (stimulus.occurrence as Json).elementId as string;
  const open = new Set(hostInputsAfter(json, stimuli.slice(0, -1)).map(elementOf));
  open.delete(elementOf(stimuli.at(-1)!));
  return (lastClosure(json, stimuli)?.cancelled ?? []).filter((element) => open.has(element));
}

/** `count` distinct models of `seed`. */
export const resultShapes = (seed: number, count: number, attempts = count * 20): Shape[] => distinctShapes(results, seed, count, attempts);

/** `count` models of `seed` that `drawn` draws, no tag twice, within `attempts` draws. */
export function distinctShapes(drawn: (draw: Drawing) => Shape, seed: number, count: number, attempts: number, wide = false): Shape[] {
  const found = new Map<string, Shape>();
  for (let index = 0; index < attempts && found.size < count; index += 1) {
    const shape = drawn(new Drawing(seededPick(seed * 65_537 + index), wide));
    if (!found.has(shape.tag)) found.set(shape.tag, shape);
  }
  return [...found.values()];
}
