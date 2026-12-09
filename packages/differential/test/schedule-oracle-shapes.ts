/**
 * The schedule oracle's shape generator: seeded, deterministic models over the vocabulary of the `flow.concurrentWrite`
 * and `flow.concurrentInterference` refusal tables, at most `maxNodes` top-level flow nodes each. A shape is a start, then
 * one lane or a Parallel fork into two or three, each a chain of one or two atoms, then the lanes' own Ends or a
 * Parallel join with an optional atom after it. The atoms are writers, Conditional catches, User Tasks, User Tasks
 * whose Data Input Association reads a name (held while it is unset), User Tasks with a Conditional boundary
 * (interrupting or not, optionally held too) whose path writes, Signal throws and catches, a Sub-Process throwing an
 * Escalation its non-interrupting boundary catches before writing, and a Multi-Instance Sub-Process (parallel or
 * sequential) around a writer. Conditions test presence or equality with `cmd`, a value no modeled writer writes, so an
 * equality separates the command's write from a writer's. Every name the shape reads or writes is declared at the
 * process (`declaringAll`).
 */
import {
  activity, base, boundary, catchEvent, end, escalationTrigger, flow, gateway, loop, mapping, scope, signal, signalThrow, start,
  throwing, userWork, variable, wired, writer,
} from "../../kernel/test/admission-refusal-support.ts";

import { seededPick } from "./schedule-agreement.ts";
import { declaringAll } from "./schedule-oracle.ts";

type Json = Record<string, unknown>;
type Part = Readonly<{ elements: Json[]; flows: Json[]; entry: string; exit: string; nodes: number; tag: string }>;
export type Shape = Readonly<{ json: Json; tag: string; nodes: number }>;

/** The value an equality condition compares with, which the oracle's commands write (`vocabularyOf`). */
export const commandValue = "cmd";

/** A Conditional trigger on `name`: presence, or equality with `commandValue`. */
const conditionOn = (name: string, equals: boolean): Json => ({
  condition: {
    payload: {
      condition: { simpleBoolean: { body: equals ? { stringEquals: { name, value: commandValue } } : { isPresent: { name } } } },
      variableName: null, variableEvents: [],
    },
  },
});

const raiseEscalation: Json = { escalation: { payload: { code: "X" } } };

/** A generator of shapes from one seed. */
function generator(seed: number): () => Shape {
  const pick = seededPick(seed);
  const rand = (n: number): number => pick(n, 0);
  let counter = 0;
  const fresh = (prefix: string): string => `${prefix}${String((counter += 1))}`;
  const name = (): string => ["a", "b"][rand(2)]!;
  const condition = (on: string): readonly [Json, string] => {
    const equals = rand(2) === 0;
    return [conditionOn(on, equals), `${on}${equals ? "=" : "?"}`];
  };
  const single = (element: Json, id: string, tag: string): Part => ({ elements: [element], flows: [], entry: id, exit: id, nodes: 1, tag });

  function atom(): Part {
    switch (rand(10)) {
      case 0: case 1: {
        const id = fresh("W"); const n = name();
        const [elements, flows] = writer(id, n, id);
        return { elements, flows, entry: id, exit: id, nodes: 1, tag: `W(${n})` };
      }
      case 2: { const id = fresh("C"); const [trigger, tag] = condition(name()); return single(catchEvent(id, trigger), id, `C(${tag})`); }
      case 3: { const id = fresh("U"); return single(activity(id, userWork()), id, "U"); }
      case 4: {
        const id = fresh("H"); const n = name();
        return single(activity(id, userWork(), { inputs: [mapping("input", variable(n), "dataAssociation")] }), id, `H(${n})`);
      }
      case 5: {
        const id = fresh("T"); const [trigger, condTag] = condition(name()); const m = name(); const interrupting = rand(2) === 0;
        const held = rand(3) === 0 ? name() : null;
        const [written, inner] = writer(`${id}w`, m, `${id}w`);
        const env: Json = { boundaries: [boundary(`${id}b`, trigger, { interrupting })], ...(held === null ? {} : { inputs: [mapping("input", variable(held), "dataAssociation")] }) };
        return {
          elements: [activity(id, userWork(), env), ...written, end(`${id}e`)],
          flows: [flow(`${id}f1`, `${id}b`, `${id}w`), flow(`${id}f2`, `${id}w`, `${id}e`), ...inner],
          entry: id, exit: id, nodes: 3, tag: `T${held === null ? "" : `[H(${held})]`}(${interrupting ? "int" : "nonint"} ${condTag}->W(${m}))`,
        };
      }
      case 6: { const id = fresh("X"); return single(throwing(id, signalThrow), id, "SigThrow"); }
      case 7: { const id = fresh("K"); return single(catchEvent(id, signal()), id, "SigCatch"); }
      case 8: {
        const id = fresh("R"); const m = name();
        const [written, inner] = writer(`${id}w`, m, `${id}w`);
        return {
          elements: [scope(id, "embedded", {}, { boundaries: [boundary(`${id}b`, escalationTrigger({ code: "X" }), { interrupting: false })] }),
            start(`${id}s`, null, [], id), throwing(`${id}x`, raiseEscalation, id), end(`${id}e`, "none", id), ...written, end(`${id}z`)],
          flows: [flow(`${id}f1`, `${id}s`, `${id}x`), flow(`${id}f2`, `${id}x`, `${id}e`), flow(`${id}f3`, `${id}b`, `${id}w`),
            flow(`${id}f4`, `${id}w`, `${id}z`), ...inner],
          entry: id, exit: id, nodes: 3, tag: `Esc->W(${m})`,
        };
      }
      default: {
        const id = fresh("M"); const m = name(); const mode = rand(2) === 0 ? "parallel" : "sequential";
        const [written, inner] = writer(`${id}w`, m, `${id}w`, id);
        return {
          elements: [scope(id, "embedded", {}, { multiInstance: loop({ outputDataItem: null, mode }) }), start(`${id}s`, null, [], id), ...written,
            end(`${id}e`, "none", id)],
          flows: [flow(`${id}f1`, `${id}s`, `${id}w`), flow(`${id}f2`, `${id}w`, `${id}e`), ...inner], entry: id, exit: id, nodes: 1,
          tag: `MI${mode === "parallel" ? "" : "seq"}{W(${m})}`,
        };
      }
    }
  }

  function chain(parts: Part[]): Part {
    const flows = parts.flatMap((part) => part.flows);
    for (let index = 0; index + 1 < parts.length; index += 1) flows.push(flow(fresh("q"), parts[index]!.exit, parts[index + 1]!.entry));
    return {
      elements: parts.flatMap((part) => part.elements), flows, entry: parts[0]!.entry, exit: parts.at(-1)!.exit,
      nodes: parts.reduce((sum, part) => sum + part.nodes, 0), tag: parts.map((part) => part.tag).join("->"),
    };
  }

  return () => {
    counter = 0;
    const branches = 1 + rand(3);
    const lanes = Array.from({ length: branches }, () => chain(Array.from({ length: 1 + rand(2) }, atom)));
    const join = branches > 1 && rand(2) === 0;
    const tail = join && rand(2) === 0 ? atom() : null;
    const elements: Json[] = [start("S")];
    const flows: Json[] = [];
    let nodes = 1;
    if (lanes.length === 1) {
      const lane = lanes[0]!;
      elements.push(...lane.elements, end("E"));
      flows.push(...lane.flows, flow("s", "S", lane.entry), flow("e", lane.exit, "E"));
      nodes += lane.nodes + 1;
    } else {
      elements.push(gateway("F", "parallel"));
      flows.push(flow("s", "S", "F"));
      nodes += 1;
      for (const [index, lane] of lanes.entries()) {
        elements.push(...lane.elements);
        flows.push(...lane.flows, flow(`fb${String(index)}`, "F", lane.entry));
        nodes += lane.nodes;
      }
      if (join) {
        elements.push(gateway("J", "parallel"));
        nodes += 1;
        for (const [index, lane] of lanes.entries()) flows.push(flow(`jb${String(index)}`, lane.exit, "J"));
        if (tail === null) {
          elements.push(end("E"));
          flows.push(flow("je", "J", "E"));
          nodes += 1;
        } else {
          elements.push(...tail.elements, end("E"));
          flows.push(...tail.flows, flow("jt", "J", tail.entry), flow("te", tail.exit, "E"));
          nodes += tail.nodes + 1;
        }
      } else {
        for (const [index, lane] of lanes.entries()) {
          elements.push(end(`E${String(index)}`));
          flows.push(flow(`eb${String(index)}`, lane.exit, `E${String(index)}`));
          nodes += 1;
        }
      }
    }
    const tag = lanes.length === 1 ? lanes[0]!.tag
      : `${lanes.map((lane) => `[${lane.tag}]`).join(" || ")}${join ? ` => J${tail === null ? "" : `->${tail.tag}`}` : ""}`;
    return { json: wired(declaringAll({ ...base(), elements, flows })), tag, nodes };
  }
}

/**
 * The first `count` distinct shapes of `seed` within `maxNodes` top-level flow nodes, drawn in order; `attempts` bounds
 * the draws, since a seed may repeat tags.
 */
export function shapes(seed: number, count: number, maxNodes = 8, attempts = count * 20): Shape[] {
  const next = generator(seed);
  const seen = new Set<string>();
  const found: Shape[] = [];
  for (let drawn = 0; drawn < attempts && found.length < count; drawn += 1) {
    const shape = next();
    if (shape.nodes > maxNodes || seen.has(shape.tag)) continue;
    seen.add(shape.tag);
    found.push(shape);
  }
  return found;
}
