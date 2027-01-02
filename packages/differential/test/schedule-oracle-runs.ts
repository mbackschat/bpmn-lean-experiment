/**
 * The schedule oracle's shapes whose compensation records meet in several runs, or in one closure without an order: the
 * subjects `A` and `B` lie in a Multi-Instance Sub-Process `M`, whose every instance's records form a group with a run of its
 * own, or on the root level, where a parked Inclusive join may begin `B` in the closure that completes `A`
 * (`schedule-oracle-records.ts` draws neither). `A` leads to `B`, either to the other, or `A` stands alone; each is a User Task, a
 * Multi-Instance one or a Sub-Process, which runs through or waits for a User Task or for `y`, and an instance may wait for `y`
 * once they are done, so that one variable command ends several instances after their first wait. A later throw, at the root
 * and, for `M`, in the Compensation Event Sub-Process of the Scope `O` around it, meets every record. At times a loop ends early, at the
 * first instance that completes once `y` is there, or counts each instance in a job of its own.
 */
import {
  activity, boundary, catchEvent, compensationTrigger, end, eventSubProcess, flow, gateway, hears, loop, scope, start, throwing, throws, userWork, writer,
} from "../../kernel/test/admission-refusal-support.ts";

import { seededPick } from "./schedule-agreement.ts";
import { Drawing, begun, command, completed, given, present } from "./schedule-oracle-occurrences.ts";
import type { Shape } from "./schedule-oracle-shapes.ts";
import { hostInputsAfter, outcomeUnder, programOf, waitsAfter, type Stimulus, type Wait } from "./schedule-oracle.ts";

type Json = Record<string, unknown>;

const compensateAll: Json = { compensation: { payload: { activity: null, waitForCompletion: true } } };
const list = (count: number): Json => ({ name: "items", value: { kind: "list", value: Array.from({ length: count }, (_, index) => ({ kind: "string", value: `i${String(index)}` })) } });
const always = (value: boolean): Json => ({ simpleBoolean: { body: { literal: { value } } } });

/** The completion of a User Task, with the item each instance of a Multi-Instance one outputs. */
const completing = (json: Json, wait: Wait): Stimulus => {
  const instance = (json.elements as Json[]).some((element) => {
    const task = element.activity as { header: { id: string }; payload: { envelope: { multiInstance: unknown } } } | undefined;
    return task?.header.id === wait.id.elementId && task.payload.envelope.multiInstance !== null;
  });
  return command(wait.id, { kind: "completeUserTask", values: instance ? given(["result"]) : [] });
};

/**
 * `begin`, then every User Task as it opens or, where only a wait for `y` is left, one variable command, and last the User Task
 * `V` before the throw. A model whose run stops before the throw compares nothing past that, so it is an error.
 */
function driven(json: Json, begin: Stimulus): Stimulus[] {
  const sequence = [begin];
  const done = new Set<string>();
  let written = false;
  for (let round = 0; round < 60; round += 1) {
    const waits: readonly Wait[] = waitsAfter(json, sequence);
    const next = waits.find((wait) => wait.userTask !== undefined && wait.id.elementId !== "V" && !done.has(JSON.stringify(wait.id)));
    const [due] = hostInputsAfter(json, sequence);
    const held = waits.find((wait) => wait.userTask === undefined);
    if (due !== undefined) sequence.push(due);
    else if (next !== undefined) { done.add(JSON.stringify(next.id)); sequence.push(completing(json, next)); }
    else if (held !== undefined && !written) { written = true; sequence.push(command(held.id, { kind: "setVariables", values: given(["y"]) })); }
    else {
      const last = waits.find((wait) => wait.id.elementId === "V");
      if (last === undefined) break;
      const whole = [...sequence, completed(last)];
      if (!outcomeUnder(programOf(json), whole, () => 0).ok) break;
      return whole;
    }
  }
  throw new Error(`the run stops before its throw after ${JSON.stringify(sequence.map((stimulus) => stimulus.occurrence ?? stimulus.kind))}`);
}

function runs(draw: Drawing): Shape {
  const { elements } = draw;
  const add = (...drawn: Json[]): void => { elements.push(...drawn); };
  const path = (pairs: string): void => { for (const pair of pairs.split(" ")) { const [source, target] = pair.split(">") as [string, string]; draw.lead(source, target); } };
  const guarded = (source: string, target: string, taken: boolean): void => { draw.flows.push(flow(`${source}_${target}`, source, target, always(taken))); };
  const place = (["root", "parked", "parallel", "sequential"] as const)[draw.rand(4)]!;
  const grouped = place !== "root" && place !== "parked";
  const level = grouped ? "M" : null;
  // The one token of the root level may come round once more, through no wait where a Multi-Instance subject has no item.
  const again = place === "root" && draw.rand(2) === 0;
  const compensable = (id: string): Json => ({ compensationHandlers: [`${id}h`], boundaries: [boundary(`${id}b`, compensationTrigger, { interrupting: false })] });
  const subject = (id: string): string => {
    // Only subjects that run through show what a join fired without an arrival does, so they are drawn most there.
    const kind = place === "parked" && draw.rand(3) !== 0 ? "{-}" : again && draw.rand(2) === 0 ? "users" : (["user", "users", "{-}", "{U}", "{y?}", "{U y?}*", "{U U}*"] as const)[draw.rand(7)]!;
    if (kind === "user" || kind === "users") {
      add(activity(id, userWork(), { ...compensable(id), ...(kind === "users" ? { multiInstance: loop() } : {}) }, level));
      return kind;
    }
    if (kind === "{U y?}*" || kind === "{U U}*") {
      const mode = draw.rand(3) === 0 ? "sequential" : "parallel";
      add(scope(id, "embedded", {}, { ...compensable(id), multiInstance: loop({ mode, outputDataItem: null }) }, level), start(`${id}s`, null, [], id), end(`${id}x`, "none", id),
        activity(`${id}u`, userWork(), {}, id), kind === "{U U}*" ? activity(`${id}w`, userWork(), {}, id) : catchEvent(`${id}w`, present("y"), [], id));
      path(`${id}s>${id}u ${id}u>${id}w ${id}w>${id}x`);
      return `${kind}${mode}`;
    }
    add(scope(id, "embedded", {}, compensable(id), level), start(`${id}s`, null, [], id), end(`${id}x`, "none", id),
      kind === "{-}" ? activity(`${id}w`, "manual", {}, id) : kind === "{U}" ? activity(`${id}w`, userWork(), {}, id) : catchEvent(`${id}w`, present("y"), [], id));
    path(`${id}s>${id}w ${id}w>${id}x`);
    return kind;
  };
  const alone = place !== "parked" && draw.rand(4) === 0;
  const kinds = [subject("A"), ...(alone ? [] : [subject("B")])];
  // An instance, or the token on the root level, waits here once its subjects are done.
  const rests = place === "parked" || (again && draw.rand(2) === 0) ? "-" : (["-", "U", "y?"] as const)[draw.rand(3)]!;
  add(place === "root" ? activity("Z", "manual") : end("Z", "none", level));
  if (rests !== "-") { add(rests === "U" ? activity("R", userWork(), {}, level) : catchEvent("R", present("y"), [], level)); path("R>Z"); }
  const rest = rests === "-" ? "Z" : "R";
  // This way back is never taken, so that no run loops for ever; `again` takes another once.
  const way = alone ? "alone" : place === "parked" || draw.rand(2) === 0 ? "either" : "line";
  if (way === "alone") path(`A>${rest}`);
  else if (way === "line") path(`A>B B>${rest}`);
  else {
    const onward = place !== "parked" && draw.rand(2) === 0;
    // A catch between the two leaves the path, which orders their records, and ends the closure of whichever completes first,
    // unless `y` is there already; nothing throws the Signal.
    const caught = place === "parked" || draw.rand(2) === 0;
    for (const [from, to, taken] of [["A", "B", onward], ["B", "A", false]] as const) {
      const next = caught ? `${from}c` : to;
      add(gateway(`${from}g`, { exclusive: { candidates: [`${from}g_${next}`], default: `${from}g_${rest}` } }, {}, level));
      path(`${from}>${from}g ${from}g>${rest}`); guarded(`${from}g`, next, taken);
      if (caught) { add(catchEvent(`${from}c`, place === "parked" ? hears("Go") : present("y"), [], level)); path(`${from}c>${to}`); }
    }
  }
  add(start("S"), activity("V", userWork()), throwing("Q", compensateAll), end("E"));
  path("V>Q Q>E");
  if (place === "root") {
    path("S>A");
    if (again) {
      const [written, inner] = writer("W", "again", "W");
      add(gateway("Zg", { exclusive: { candidates: ["Zg_V"], default: "Zg_W" } }), ...written);
      path("Z>Zg Zg>W W>A"); draw.flows.push(...inner, flow("Zg_V", "Zg", "V", { simpleBoolean: { body: { isPresent: { name: "again" } } } }));
    } else path("Z>V");
  }
  const split = grouped && way === "either" && draw.rand(2) === 0;
  if (grouped) {
    // Only a Scope whose own handler throws may compensate what `M` hands it (`compensation.implicit`).
    add(scope("O", "embedded", {}, { compensationHandlers: ["OH"] }), start("Os", null, [], "O"), end("Oe", "none", "O"),
      scope("M", "embedded", {}, { multiInstance: loop({ mode: place, outputDataItem: null }) }, "O"), start("Ms", null, [], "M"),
      scope("OH", eventSubProcess(compensationTrigger, true), {}, {}, "O"), start("OHs", compensationTrigger, [], "OH"), throwing("OQ", compensateAll, "OH"), end("OHe", "none", "OH"));
    path("S>O Os>M M>Oe O>V OHs>OQ OQ>OHe");
    // An instance for the first item takes `A` and one for another `B`, so that no instance holds records of both.
    if (split) {
      add(gateway("G", { exclusive: { candidates: ["G_A"], default: "G_B" } }, {}, "M"));
      path("Ms>G G>B"); draw.flows.push(flow("G_A", "G", "A", { simpleBoolean: { body: { stringEquals: { name: "item", value: "i0" } } } }));
    } else path("Ms>A");
  }
  if (place === "parked") {
    add(gateway("F", "parallel"), gateway("J", { inclusive: { candidates: [], default: null } }), activity("T", userWork()), activity("L", userWork()),
      gateway("X", { exclusive: { candidates: ["X_L"], default: "X_A" } }));
    path("S>F F>J F>T F>V T>X X>A L>J J>B"); guarded("X", "L", false);
  }
  const marked: Json = { incoming: [], outgoing: [], forCompensation: true };
  const handlers = (["write", "throw || hear", "throw || hear", "throw and hear", "wait"] as const)[draw.rand(5)]!;
  const both = (id: string, part: "throw" | "hear" | "both"): void => {
    const h = `${id}h`;
    add(scope(h, "embedded", {}, marked, level), start(`${h}s`, null, [], h), end(`${h}e`, "none", h),
      activity(`${h}u`, userWork(), part === "throw" ? {} : { boundaries: [boundary(`${h}n`, hears("Told"), { interrupting: false })] }, h));
    if (part === "hear") path(`${h}s>${h}u`); else { add(throwing(`${h}t`, throws("Told"), h)); path(`${h}s>${h}t ${h}t>${h}u`); }
    if (part !== "throw") { add(activity(`${h}d`, userWork(), {}, h)); path(`${h}n>${h}d ${h}d>${h}e`); }
    path(`${h}u>${h}e`);
  };
  const names = alone ? ["A"] : ["A", "B"];
  const thrower = names[draw.rand(names.length)]!;
  for (const id of names) {
    if (handlers === "write") { const [parts, inner] = writer(`${id}h`, "o", `${id}h`, level, marked); add(...parts); draw.flows.push(...inner); }
    else if (handlers === "wait") add(activity(`${id}h`, userWork(), marked, level));
    else if (handlers === "throw and hear") both(id, "both");
    else both(id, id === thrower ? "throw" : "hear");
  }
  const loops = elements.flatMap((each) => { const looping = (((Object.values(each)[0] as { payload: { envelope?: Json } }).payload.envelope)?.multiInstance ?? null) as Json | null; return looping === null ? [] : [looping]; });
  const looped = loops.length > 0 && draw.seldom(3) ? loops[draw.rand(loops.length)]! : null;
  const how = looped === null ? "" : (["early", "in jobs", "early in jobs"] as const)[draw.rand(3)]!;
  if (how.startsWith("early")) looped!.completionCondition = { simpleBoolean: { body: { isPresent: { name: "y" } } } };
  if (how.endsWith("in jobs")) looped!.asyncAfter = true;
  const count = grouped || kinds.some((kind) => kind === "users" || kind.startsWith("{U y?}*") || kind.startsWith("{U U}*")) ? ([2, again ? 0 : 2, 3, 0] as const)[draw.rand(4)]! : 0;
  const tag = `runs ${place} ${way}${split ? " split" : ""}${again ? " again" : ""} ${kinds.join(" ")} then ${rests}, ${String(count)} items, ${handlers}${handlers === "throw || hear" ? ` ${thrower}` : ""}${looped === null ? "" : `, loop ${String(loops.indexOf(looped))} ${how}`}`;
  const json = draw.json();
  const first = { ...begun, variables: [list(count)] } as unknown as Stimulus;
  return { json, tag, nodes: elements.length, scripted: [driven(json, first)] };
}

/** `count` distinct models of `seed`. */
export function runShapes(seed: number, count: number, attempts = count * 20, wide = false): Shape[] {
  const seen = new Set<string>();
  const found: Shape[] = [];
  for (let drawn = 0; drawn < attempts && found.length < count; drawn += 1) {
    const shape = runs(new Drawing(seededPick(seed * 65_537 + drawn), wide));
    if (seen.has(shape.tag)) continue;
    seen.add(shape.tag);
    found.push(shape);
  }
  return found;
}
