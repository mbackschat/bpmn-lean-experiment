/**
 * The schedule oracle's shapes whose compensation order the data tell. Every compensable Activity reads the variable `last` and
 * then writes its own id into it, so each depends on every one that completed before it, and a later throw may begin one handler at a
 * time only, the last completed Activity's first (BPMN 2.0.2 §13.5.5). A wrong order that every schedule yields alike shows here,
 * which the comparison of two orders never does (`everyOrder`).
 *
 * A model grows from a single step or a split joined by an Inclusive or a Parallel Gateway (`bases`), by drawn edits of any of its flows: a node put on
 * a flow, a way from one flow to another, a way out, a way back. So no shape is drawn because a check already follows it (ledger C30), and no kind of
 * join is in all of them (C31). At times the throw names one Activity (BPMN 2.0.2 Table 10.77), whose handlers alone then run.
 */
import { activity, boundary, catchEvent, compensationTrigger, end, flow, gateway, hears, literalValue, mapping, scope, start, throwing, throws, userWork, variable } from "../../kernel/test/admission-refusal-support.ts";

import { seededPick } from "./schedule-agreement.ts";
import { Drawing, begun, completed } from "./schedule-oracle-occurrences.ts";
import type { Shape } from "./schedule-oracle-shapes.ts";
import { outcomeUnder, programOf, textAfter, waitsAfter, type Stimulus, type Wait } from "./schedule-oracle.ts";

type Json = Record<string, unknown>;

const compensateAll: Json = { compensation: { payload: { activity: null, waitForCompletion: true } } };
/** What `last` holds before any Activity completed. */
const none = "none";
const always = (value: boolean): Json => ({ simpleBoolean: { body: { literal: { value } } } });
/** A wait for the completion of `subject`, whose write alone makes it true. */
const reached = (subject: string): Json =>
  ({ condition: { payload: { condition: { simpleBoolean: { body: { stringEquals: { name: "last", value: subject } } } }, variableName: null, variableEvents: [] } } });

/** What a drawn node is: a compensable Sub-Process that runs through, waits for a User Task or for a subject, or sets off more work from inside; a wait or step; a Gateway. */
const steps = ["through", "through", "through", "sets", "user", "until", "catch", "manual"] as const;
const gates = ["exclusive", "exclusive", "inclusive", "parallel"] as const;
type Kind = typeof steps[number] | typeof gates[number] | "task" | "go";

/** The id of `subject`'s handler, a User Task, so that a begun handler shows as an open wait. */
const handlerOf = (subject: string): string => `${subject}h`;
/** The Activity whose handler `id` is, `null` for an element that is none. */
const subjectOf = (id: string): string | null => id.endsWith(handlerOf("")) ? id.slice(0, -handlerOf("").length) : null;

/** What a model grows from: one compensable step, or a split joined at `J`, where one way waits while the other may still come, or two tokens on one flow for a third. */
const bases: readonly (readonly [readonly (readonly [string, Kind])[], string])[] = [
  [[["A", "through"]], "S>A A>V"],
  [[["F", "parallel"], ["J", "inclusive"], ["T", "task"], ["A", "through"], ["X", "exclusive"]], "S>F F>J F>T T>A A>X X>Xz X>J J>V"],
  [[["F", "parallel"], ["J", "inclusive"], ["T", "task"], ["TU", "task"], ["TW", "task"], ["X", "exclusive"], ["A", "through"]],
    "S>F F>T F>TU F>TW T>X TU>X X>J TW>J J>A A>V"],
  [[["F", "parallel"], ["J", "parallel"], ["T", "task"], ["TU", "task"], ["TW", "task"], ["X", "exclusive"], ["A", "through"]],
    "S>F F>T F>TU F>TW T>X TU>X X>J TW>J J>A A>V"],
];

/** `first`, then drawn completions of the open User Tasks, the throw's own `V` last, and each handler's as it opens. */
function driven(draw: Drawing, json: Json, first: Stimulus): Stimulus[] {
  const sequence = [first];
  const done = new Set<string>();
  for (let round = 0; round < 12; round += 1) {
    const open = waitsAfter(json, sequence).filter((wait) => wait.userTask !== undefined && !done.has(JSON.stringify(wait.id)));
    const before = open.filter((wait) => wait.id.elementId !== "V");
    const next: Wait | undefined = before.length === 0 ? open[0] : before[draw.rand(before.length)];
    // A split on a way back doubles the open tasks with each round.
    if (next === undefined || open.length > 8 || !outcomeUnder(programOf(json), [...sequence, completed(next)], () => 0).ok) break;
    done.add(JSON.stringify(next.id));
    sequence.push(completed(next));
  }
  return sequence;
}

function chain(draw: Drawing): Shape {
  const [begins, leads] = bases[draw.rand(bases.length)]!;
  const nodes = new Map<string, Kind>(begins);
  let ways: Array<readonly [string, string]> = leads.split(" ").map((way) => way.split(">") as [string, string]);
  const between = (list: readonly (readonly [string, string])[]): readonly [string, string] => list[draw.rand(list.length)]!;
  const cut = (way: readonly [string, string]): void => { ways = ways.filter((each) => each !== way); };
  const put = (way: readonly [string, string], kind: Kind): string => {
    const id = `${{ through: "P", sets: "D", user: "U", until: "C", catch: "W", manual: "M", exclusive: "X", inclusive: "I", parallel: "Y", task: "T", go: "G" }[kind]}${String(nodes.size)}`;
    nodes.set(id, kind); cut(way); ways.push([way[0], id], [id, way[1]]);
    return id;
  };
  for (let edits = 3 + draw.rand(5); edits > 0; edits -= 1) {
    const edit = draw.rand(6);
    const way = between(ways);
    if (edit <= 2) put(way, steps[draw.rand(steps.length)]!);
    else if (edit === 3) { const out = put(way, gates[draw.rand(2) * 3]!); ways.push([out, `${out}z`]); }
    else {
      const from = put(way, edit === 4 ? gates[draw.rand(gates.length)]! : "exclusive");
      const others = ways.filter(([source, target]) => source !== from && target !== from);
      if (others.length === 0) { ways.push([from, `${from}z`]); continue; }
      const other = between(others);
      // A way back or across leads to a Gateway the other flow leads to, or to one of its own, at times after one more step.
      const merges = ["exclusive", "inclusive"].includes(nodes.get(other[1]) ?? "") && draw.rand(2) === 0;
      const into = merges ? other[1] : put(other, (["inclusive", "exclusive"] as const)[draw.rand(2)]!);
      if (ways.some(([source, target]) => source === from && target === into)) continue;
      ways.push([from, into]);
      if (draw.rand(3) === 0) put([...ways].at(-1)!, "go");
    }
  }
  const { elements } = draw;
  const subjects = [...nodes].filter(([, kind]) => ["through", "sets", "user", "until"].includes(kind)).map(([id]) => id);
  // The throw waits for `V`, or runs in the closure that reaches it and claims what that closure completed.
  elements.push(start("S"), draw.rand(4) === 0 ? activity("V", "manual") : activity("V", userWork()), throwing("Q", compensateAll), end("E"));
  draw.lead("V", "Q"); draw.lead("Q", "E");
  const conditional = new Set<string>();
  for (const [id, kind] of nodes) {
    const leaving = ways.filter(([source]) => source === id).map(([, target]) => `${id}_${target}`);
    switch (kind) {
      case "parallel": elements.push(gateway(id, "parallel")); break;
      case "exclusive": case "inclusive": {
        // The only way on is a candidate without a condition; of several, all but the default carry one.
        const usual = leaving.length > 1 ? leaving[draw.rand(leaving.length)]! : null;
        const candidates = leaving.filter((each) => each !== usual);
        if (usual !== null) for (const each of candidates) conditional.add(each);
        elements.push(gateway(id, { [kind]: { candidates, default: usual } }));
        break;
      }
      case "task": elements.push(activity(id, userWork())); break;
      case "manual": elements.push(activity(id, "manual")); break;
      case "catch": elements.push(catchEvent(id, reached(subjects[draw.rand(subjects.length)]!))); break;
      case "go": elements.push(draw.rand(2) === 0 ? activity(id, "manual") : catchEvent(id, hears("Go"))); break;
      case "through": case "sets": case "user": case "until": {
        const outputs = [mapping(`before${id}`, variable("last")), mapping("last", literalValue({ kind: "string", value: id }))];
        elements.push(scope(id, "embedded", {}, {
          compensationHandlers: [handlerOf(id)], boundaries: [boundary(`${id}b`, compensationTrigger, { interrupting: false })], outputs: kind === "sets" ? [] : outputs,
        }), start(`${id}s`, null, [], id), end(`${id}x`, "none", id), activity(handlerOf(id), userWork(), { incoming: [], outgoing: [], forCompensation: true }));
        if (kind === "through") { draw.lead(`${id}s`, `${id}x`); break; }
        if (kind === "sets") {
          // It writes inside and then throws, so what that sets off may read the write, and complete, before it does.
          const [waits, writes, tells] = ["w", "r", "t"].map((part) => `${id}${part}`) as [string, string, string];
          const inner = [`${id}s`, ...(draw.rand(2) === 0 ? [waits] : []), writes, tells, `${id}x`];
          if (inner.includes(waits)) elements.push(activity(waits, userWork(), {}, id));
          elements.push(scope(writes, "embedded", {}, { outputs }, id), start(`${writes}s`, null, [], writes), end(`${writes}x`, "none", writes), throwing(tells, throws("Go"), id));
          draw.lead(`${writes}s`, `${writes}x`);
          for (const [index, part] of inner.slice(1).entries()) draw.lead(inner[index]!, part);
          break;
        }
        elements.push(kind === "user" ? activity(`${id}w`, userWork(), {}, id) : catchEvent(`${id}w`, reached(subjects[draw.rand(subjects.length)]!), [], id));
        draw.lead(`${id}s`, `${id}w`); draw.lead(`${id}w`, `${id}x`);
        break;
      }
    }
  }
  for (const [source, target] of ways) {
    const id = `${source}_${target}`;
    draw.flows.push(flow(id, source, target, conditional.has(id) ? always(draw.rand(3) === 0) : null));
    if (target.endsWith("z")) elements.push(end(target));
  }
  const target = draw.seldom(4) ? subjects[draw.rand(subjects.length)] ?? null : null;
  if (target !== null) elements[elements.findIndex(isThrow)] = throwing("Q", { compensation: { payload: { activity: target, waitForCompletion: true } } });
  const json = draw.json();
  const first = { ...begun, variables: [{ name: "last", value: { kind: "string", value: none } }] } as Stimulus;
  return { json, tag: `chain ${ways.map(([from, to]) => `${from}>${to}`).join(" ")}${target === null ? "" : `, only ${target}`}`, nodes: elements.length, scripted: [driven(draw, json, first)] };
}

/** `count` distinct models of `seed`. */
export function chainShapes(seed: number, count: number, attempts = count * 20, wide = false): Shape[] {
  const seen = new Set<string>();
  const found: Shape[] = [];
  for (let drawn = 0; drawn < attempts && found.length < count; drawn += 1) {
    const shape = chain(new Drawing(seededPick(seed * 65_537 + drawn), wide));
    if (seen.has(shape.tag)) continue;
    seen.add(shape.tag);
    found.push(shape);
  }
  return found;
}

const isThrow = (element: Json): boolean => ((element.event as Json | undefined)?.header as Json | undefined)?.id === "Q";
/** The Activity `json`'s throw names, `null` where it names none. */
function targetOf(json: Json): string | null {
  const thrown = ((((json.elements as Json[]).find(isThrow)!.event as Json).payload as Json).role as { throw: { record: { compensation: { payload: { activity: string | null } } } } }).throw;
  return thrown.record.compensation.payload.activity;
}

/** What the data tell of the compensation some inputs begin: how many handlers began, and what is wrong with their order, `null` where nothing is. */
export interface Undoing {
  readonly begun: number;
  readonly wrong: string | null;
}

/**
 * Wrong is that one input begins two handlers at once, or one though another Activity completed later: a throw begins the handler of
 * the Activity that completed last, and that handler's completion begins the one of the Activity whose id it read. A handler an
 * earlier throw began may still be open. An Activity completed twice tells of its last completion only, so from its second handler
 * on only their number is checked, and so from the handler of one on that completed again after the first throw. A throw that names an
 * Activity begins that one's handlers alone, so there too only their number is checked, and that they are its own.
 */
export function undoing(json: Json, stimuli: readonly Stimulus[]): Undoing {
  const known = new Set<string>();
  const undone = new Set<string>();
  const target = targetOf(json);
  let told = true;
  let thrown = 0;
  for (let count = 1; count <= stimuli.length; count += 1) {
    const inputs = stimuli.slice(0, count);
    const fresh = waitsAfter(json, inputs).map(({ id }) => id).filter((id) => subjectOf(id.elementId) !== null && !known.has(JSON.stringify(id)));
    for (const id of fresh) known.add(JSON.stringify(id));
    if (fresh.length > 1) return { begun: known.size, wrong: `${fresh.map((id) => id.elementId).join(" and ")} at once` };
    const [only] = fresh;
    if (only === undefined) continue;
    const subject = subjectOf(only.elementId)!;
    if (target !== null) { if (subject === target) continue; return { begun: known.size, wrong: `${handlerOf(subject)} though the throw names ${target}` }; }
    if (thrown === 0) thrown = count;
    const ended = subjectOf((stimuli[count - 1]!.occurrence as Wait["id"] | undefined)?.elementId ?? "");
    const tells = ended === null ? "last" : `before${ended}`;
    const due = textAfter(json, inputs, tells);
    told &&= !undone.has(subject) && (ended === null || textAfter(json, stimuli.slice(0, thrown), tells) === due);
    undone.add(subject);
    if (told && due !== subject) return { begun: known.size, wrong: `${handlerOf(subject)} where ${handlerOf(due ?? none)} is due` };
  }
  return { begun: known.size, wrong: null };
}
