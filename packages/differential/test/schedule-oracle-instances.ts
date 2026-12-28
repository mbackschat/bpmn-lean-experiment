/**
 * The schedule oracle's shapes in which the instances of one loop begin different work, which no other generator draws: elsewhere every
 * instance of a loop runs alike from its entry on. The body, a Sub-Process or a Call, holds Event Sub-Processes whose condition tests the
 * instance's own item, so one instance fires `N` as it is entered and another `M`, or none. `N` throws the Signal or writes the name a
 * sibling waits for or asks for, or it ends its instance, half the time under a completion condition, which then ends the loop. The rest of
 * the instance listens, catches, throws, writes or waits, and beside the loop a catch hears the Signal or a User Task leads to a throw of it.
 *
 * A sequential loop, a sibling that hears another Signal and work that writes a name of its own keep one result in some models of each
 * place.
 */
import {
  activity, boundary, callWork, catchEvent, end, eventSubProcess, flow, gateway, hears, loop, mapping, scope, start, terminateThrow, text, throwing, throws, userWork, variable, writer,
} from "../../kernel/test/admission-refusal-support.ts";
import { says } from "../../kernel/test/occurrence-race-witnesses.ts";

import { Drawing, begun, completing, processOf } from "./schedule-oracle-occurrences.ts";
import { distinctShapes } from "./schedule-oracle-results.ts";
import type { Shape } from "./schedule-oracle-shapes.ts";
import type { Stimulus } from "./schedule-oracle.ts";

type Json = Record<string, unknown>;

/** What holds an instance, and whether what fires in it goes on beside its siblings or ends it. */
export const instancePlaces = ["inside fires", "inside ends", "called fires", "called ends"] as const;

/** The inputs after the start: each User Task that opens, one after the other. */
const inputs = 4;

function instances(draw: Drawing): Shape {
  const { elements } = draw;
  const add = (...drawn: Json[]): void => { elements.push(...drawn); };
  const path = (pairs: string): void => { for (const pair of pairs.split(" ")) { const [source, target] = pair.split(">") as [string, string]; draw.lead(source, target); } };
  const one = <T>(...of: readonly T[]): T => of[draw.rand(of.length)]!;
  const place = one(...instancePlaces);
  const [called, ends] = [place.startsWith("called"), place.endsWith("ends")];
  const body = called ? null : "P";

  /** One step between `from` and `to` in the level `around`; its text for the tag. */
  const work = (id: string, from: string, to: string, around: string | null, kinds: readonly string[]): string => {
    const kind = one(...kinds);
    path(`${from}>${id}`);
    if (kind.startsWith("throws")) add(throwing(id, throws(kind === "throws" ? "Go" : "Other"), around));
    else if (kind === "catches") add(catchEvent(id, hears("Go"), [], around));
    else if (kind === "waits") add(activity(id, userWork(), {}, around));
    else if (kind === "asks") {
      add(gateway(id, { exclusive: { candidates: [`${id}_${id}1`], default: `${id}_${to}` } }, {}, around), activity(`${id}1`, userWork(), {}, around));
      draw.flows.push(flow(`${id}_${id}1`, id, `${id}1`, { simpleBoolean: { body: { isPresent: { name: "x" } } } }));
      path(`${id}1>${to}`);
    } else {
      const [parts, flows] = writer(id, kind === "writes x" ? "x" : `o${id}`, id, around);
      add(...parts);
      draw.flows.push(...flows);
    }
    path(`${id}>${to}`);
    return kind;
  };
  /** The Event Sub-Process `id` of the body, which an instance with `item` fires as it is entered. */
  const fired = (id: string, item: string, kinds: readonly string[], last: string): string => {
    // Only an interrupting one ends its instance; of a called process it is held against the other calls too, so most would be refused.
    const interrupting = ends && id === "N" ? !called || draw.rand(2) === 0 : (draw.rand(4) === 0) === called;
    const holds = says("item", item);
    add(scope(id, eventSubProcess(holds, interrupting), {}, {}, body), start(`${id}s`, holds, [], id), end(`${id}e`, last === "terminates" ? terminateThrow : "none", id));
    const next = last === "waits" ? `${id}u` : `${id}e`;
    if (last === "waits") { add(activity(next, userWork(), {}, id)); path(`${next}>${id}e`); }
    const told = kinds.length > 0 ? work(`${id}w`, `${id}s`, next, id, kinds) : "";
    if (told === "") path(`${id}s>${next}`);
    return `${id}(${interrupting ? "int" : "non"} ${[told, last].filter((part) => part !== "").join(", ")})`;
  };

  // The body's level first: of a called process those are the elements its process lists.
  const inner = one("listens", "listens", "listens", "catches", "throws", "asks", "waits", "waits");
  const cuts = draw.rand(4) === 0;
  add(start("Ps", null, [], body), activity("U", userWork(), inner === "listens" ? { boundaries: [boundary("b", hears("Go"), { interrupting: cuts })] } : {}, body), end("Pe", "none", body));
  let main: string = inner;
  if (inner === "listens") { add(end("Be", "none", body)); main = `listens ${cuts ? "int" : "non"}->${work("B", "b", "Be", body, ["waits", "waits", "waits", "writes x", "throws other"])}`; path("Ps>U"); }
  else if (inner === "waits") path("Ps>U");
  else work("I", "Ps", "U", body, [inner]);
  path("U>Pe");
  const first = ends
    ? fired("N", "go", draw.rand(3) === 0 ? ["throws", "throws other"] : [], one("completes", "completes", "terminates"))
    : fired("N", "go", ["throws", "throws", "writes x", "throws other", "throws other"], one("waits", "waits", "completes"));
  const second = draw.rand(2) === 0 ? "" : ` ${fired("M", "stay", ["throws", "asks", "throws other", "throws other", "catches"], one("waits", "waits", "completes"))}`;

  const listed = elements.map((element) => (Object.values(element)[0] as Json).header as Readonly<{ id: string; parent: string | null }>).filter(({ parent }) => parent === null).map(({ id }) => id);
  const conditioned = draw.rand(ends ? 2 : 4) === 0;
  const mode = draw.rand(4) === 0 ? "sequential" : "parallel";
  const multiInstance = loop({ mode, outputDataItem: null, ...(conditioned ? { completionCondition: { simpleBoolean: { body: { isPresent: { name: "items" } } } } } : {}) });
  add(called
    ? activity("P", callWork({ calledElement: text("L"), inputs: [mapping("item", variable("item"))], outputs: [] }), { multiInstance })
    : scope("P", "embedded", {}, { multiInstance }));
  // Half of the loops stand alone, since work beside one conflicts mostly with what follows it.
  add(start("S"), end("Z"));
  let beside = "";
  if (draw.rand(2) === 0) path("S>P");
  else {
    const caught = draw.rand(2) === 0;
    add(gateway("F", "parallel"), end("Ke"), caught ? catchEvent("K", hears("Go")) : throwing("K", throws("Go")));
    path("S>F F>P");
    if (caught) path("F>K"); else { add(activity("KU", userWork())); path("F>KU KU>K"); }
    beside = ` || ${caught ? "catch" : "U->throw"}->${work("Kw", "K", "Ke", null, ["waits", "waits", "writes x", "writes own"])}`;
  }
  const after = work("W", "P", "Z", null, beside === "" ? ["waits"] : ["waits", "waits", "writes x", "writes own"]);

  const json = draw.json(called ? [processOf("L", listed)] : []);
  const items = one(["go", "stay"], ["stay", "go"], ["go", "stay", "go"]);
  const started: Stimulus = { ...begun, variables: [{ name: "items", value: { kind: "list", value: items.map((value) => ({ kind: "string", value })) } }] };
  const early = beside.includes("throw") && draw.rand(2) === 0;
  const opened = early ? completing(json, [started], (id) => id === "KU") : [started];
  return {
    json, nodes: elements.length, scripted: [completing(json, opened, () => true).slice(0, inputs + 1)],
    tag: `instances ${place}: ${mode} [${items.join(",")}]${conditioned ? " until" : ""} {${main} || ${first}${second}}->${after}${beside}${early ? " first" : ""}`,
  };
}

/** `count` distinct models of `seed`. */
export const instanceShapes = (seed: number, count: number, attempts = count * 20): Shape[] => distinctShapes(instances, seed, count, attempts);
