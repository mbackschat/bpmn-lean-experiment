/**
 * The schedule oracle's shapes whose compensation run begins readiness work beside a batch that is still draining (K5b's B8,
 * docs/kernel/k5b/README.md). Two or three late subjects each lead to several early ones, shared between them, so a late
 * subject's handler waits for the handlers of several others. Handlers that complete where they begin make it ready while the
 * throw's own batch still has others to begin. The kernel's own order begins the ready handler first, being nearer the root, and
 * the closure relation lets the batch drain first, so the own order is none of the orders the oracle explores.
 *
 * Each handler completes at once, waits, writes a name of its own or of all, throws the Signal, or hears it, so that orders of a
 * refused model differ. The last subject's completion reaches the throw, and that closure also runs near its bounds (`atBounds`).
 */
import {
  activity, boundary, end, gateway, scope, signal, signalThrow, start, throwing, userWork, writer,
} from "../../kernel/test/admission-refusal-support.ts";

import { Drawing, begun, command, completed } from "./schedule-oracle-occurrences.ts";
import { distinctShapes } from "./schedule-oracle-results.ts";
import type { Shape } from "./schedule-oracle-shapes.ts";
import { waitsAfter, type Stimulus } from "./schedule-oracle.ts";

type Json = Record<string, unknown>;

const compensateAll: Json = { compensation: { payload: { activity: null, waitForCompletion: true } } };
const marked: Json = { incoming: [], outgoing: [], forCompensation: true };

function readiness(draw: Drawing): Shape {
  const { elements } = draw;
  const add = (...drawn: Json[]): void => { elements.push(...drawn); };
  const late = ["X1", "X2", "X3"].slice(0, 2 + (draw.rand(4) === 0 ? 1 : 0));
  const early = ["Y1", "Y2", "Y3", "Y4"].slice(0, 2 + draw.rand(3));
  // Which early subjects each late one leads to: two at least, for a handler that waits for one begins in that one's completion.
  const leads = late.map(() => {
    const some = early.filter(() => draw.rand(3) !== 0);
    return some.length < 2 ? early.slice(0, 2) : some;
  });
  const ledFrom = (id: string): string[] => late.filter((_, index) => leads[index]!.includes(id));
  /** Where a token enters `id`: the join before a subject several lead to. */
  const entered = (id: string): string => (ledFrom(id).length > 1 ? `${id}j` : id);
  add(start("S"), gateway("F", "parallel"), gateway("J", "parallel"), end("E", compensateAll));
  draw.lead("S", "F");
  for (const [index, id] of late.entries()) {
    add(gateway(`${id}g`, "parallel")); draw.lead("F", id); draw.lead(id, `${id}g`);
    for (const next of leads[index]!) draw.lead(`${id}g`, entered(next));
  }
  for (const id of early) {
    const from = ledFrom(id);
    if (from.length > 1) { add(gateway(`${id}j`, "parallel")); draw.lead(`${id}j`, id); }
    if (from.length === 0) draw.lead("F", id);
    draw.lead(id, "J");
  }
  draw.lead("J", "E");
  // The declaration order of the subjects orders the handlers in the throw's batch.
  const order = [...late, ...early].map((id) => [draw.rand(1000), id] as const).sort(([a], [b]) => a - b).map(([, id]) => id);
  const kinds = new Map<string, string>();
  for (const id of order) {
    const handler = `${id}h`;
    const kind = late.includes(id) ? (["user", "user", "listen", "instant"] as const)[draw.rand(4)]!
      : (["instant", "instant", "instant", "instant", "through", "own", "shared", "throw", "user"] as const)[draw.rand(9)]!;
    kinds.set(id, kind);
    add(activity(id, userWork(), { compensationHandlers: [handler] }));
    if (kind === "instant") add(activity(handler, "manual", marked));
    if (kind === "user") add(activity(handler, userWork(), marked));
    if (kind === "own" || kind === "shared") { const [parts, inner] = writer(handler, kind === "own" ? `o${id}` : "o", handler, null, marked); add(...parts); draw.flows.push(...inner); }
    if (kind === "through" || kind === "throw" || kind === "listen") {
      add(scope(handler, "embedded", {}, marked), start(`${handler}s`, null, [], handler), end(`${handler}e`, "none", handler));
      if (kind === "through") { draw.lead(`${handler}s`, `${handler}e`); continue; }
      const inside = `${handler}w`;
      add(kind === "throw" ? throwing(inside, signalThrow, handler) : activity(inside, userWork(), { boundaries: [boundary(`${handler}n`, signal(), { interrupting: false })] }, handler));
      draw.lead(`${handler}s`, inside); draw.lead(inside, `${handler}e`);
      if (kind === "listen") { add(activity(`${handler}d`, userWork(), {}, handler)); draw.lead(`${handler}n`, `${handler}d`); draw.lead(`${handler}d`, `${handler}e`); }
    }
  }
  const tag = `readiness ${late.map((id, index) => `${id}->${leads[index]!.join("+")}`).join(" ")} declared ${order.map((id) => `${id}:${kinds.get(id)!}`).join(" ")}`;
  const json = draw.json();
  const reached: Stimulus[] = [begun, ...[...late, ...early].map((id) => command({ processInstanceId: "I", elementId: id, activation: 1 }, { kind: "completeUserTask", values: [] }))];
  // The handlers that wait then complete one after the other.
  const undone = waitsAfter(json, reached).filter((wait) => wait.userTask !== undefined).map(completed);
  return { json, tag, nodes: elements.length, scripted: [reached, ...undone.map((_, index) => [...reached, ...undone.slice(0, index + 1)])] };
}

/** `count` distinct models of `seed`. */
export const readinessShapes = (seed: number, count: number, attempts = count * 20): Shape[] => distinctShapes(readiness, seed, count, attempts);
