/**
 * The schedule oracle's shape generator: seeded, deterministic models over the vocabulary of the `flow.concurrentWrite`
 * and `flow.concurrentInterference` refusal tables, at most `maxNodes` top-level flow nodes each. A shape is a start,
 * then one lane or a Parallel fork into two or three, each a chain of one or two atoms, then the lanes' own Ends, each
 * a Terminate End at times, or a Parallel join with an optional atom after it, and at times an Event Sub-Process of the
 * process, its start Conditional or Signal, interrupting or not, whose body writes. The atoms are writers, Conditional
 * catches, User Tasks, User Tasks whose Data Input Associations read one name or both (held while one is unset), User
 * Tasks, held ones too, or Sub-Processes that complete at once, each with a Conditional boundary (interrupting or not) whose path
 * writes, Signal throws, copying a name into the Signal at times, and catches, a Sub-Process throwing an Escalation its non-interrupting boundary catches before
 * writing, a Multi-Instance Sub-Process (parallel or sequential) around a writer, an Exclusive choice and an Inclusive
 * split with its join over conditions on the written names, a Sub-Process whose Exclusive choice may end in an Error
 * its interrupting boundary catches before writing, a Call Activity, looping at times and with an interrupting
 * Conditional boundary at times, a business key that reads a name at times, whose called process waits at a User Task
 * or a Signal catch or completes at once and whose output writes, and one User Task, sent round again by a condition at times, or two beside each other with a
 * compensation handler each, before a throw that compensates them: a writer, a User Task or a Sub-Process that
 * completes at once, so a throw begins handlers together, or one once per record of its subject, and one's completion
 * resumes it. Conditions test presence or equality with `cmd`, a value no modeled writer writes, so an equality
 * separates the command's write from a writer's; at times every passing write fires a Conditional again (`eachWrite`).
 * Every name the shape reads or writes is declared at the process (`declaringAll`).
 */
import {
  activity, base, boundary, callWork, catchEvent, compensationTrigger, copies, definitionRef, end, errorTrigger, escalationTrigger, eventSubProcess, flow, gateway,
  literalValue, loop, mapping, scope, signal, signalThrow, start, terminateThrow, text, throwing, userWork, variable, wired, withOptions,
  writer,
} from "../../kernel/test/admission-refusal-support.ts";

import { seededPick } from "./schedule-agreement.ts";
import { declaringAll } from "./schedule-oracle.ts";

type Json = Record<string, unknown>;
/**
 * A fragment of a shape; `processes` are the processes its Call Activities call, whose elements `elements` holds, and
 * `options` the profile options its atoms need.
 */
type Part = Readonly<{ elements: Json[]; flows: Json[]; entry: string; exit: string; nodes: number; tag: string; processes?: Json[]; options?: Json }>;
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

/** A Sequence Flow condition on `name`: presence, or equality with `commandValue`. */
const flowConditionOn = (name: string, equals: boolean): Json =>
  ({ simpleBoolean: { body: equals ? { stringEquals: { name, value: commandValue } } : { isPresent: { name } } } });

const raiseEscalation: Json = { escalation: { payload: { code: "X" } } };
const compensateAll: Json = { compensation: { payload: { activity: null, waitForCompletion: true } } };
const raiseError: Json = { error: { payload: { code: "E", message: null } } };
const exclusive = (candidates: string[], fallback: string | null): Json => ({ exclusive: { candidates, default: fallback } });
/**
 * The default of an Exclusive merge, whose one outgoing flow the shape's assembly names (`withMergeDefaults`): an
 * Exclusive Gateway takes only a candidate or its default, so a merge without one rolls its token back.
 */
const merged = "<merge outflow>";

/** `elements` with each Exclusive merge's default set to its one outgoing flow among `flows`. */
function withMergeDefaults(elements: Json[], flows: Json[]): Json[] {
  return elements.map((element) => {
    const body = element.gateway as Json | undefined;
    const kind = (body?.payload as Json | undefined)?.kind as Json | undefined;
    const choice = kind?.exclusive as Json | undefined;
    if (body === undefined || choice?.default !== merged) return element;
    const id = (body.header as Json).id;
    const outflow = flows.find((entry) => entry.source === id)!.id;
    return { gateway: { ...body, payload: { ...(body.payload as Json), kind: { exclusive: { ...choice, default: outflow } } } } };
  });
}
const inclusive = (candidates: string[], fallback: string | null): Json => ({ inclusive: { candidates, default: fallback } });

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
  const flowCondition = (on: string): readonly [Json, string] => {
    const equals = rand(2) === 0;
    return [flowConditionOn(on, equals), `${on}${equals ? "=" : "?"}`];
  };
  /** The Data Input Associations of a held task, reading `on` and at times the other name too, with their tag. */
  const heldInputs = (on: string): readonly [Json[], string] => {
    const reads = rand(3) === 0 ? ["a", "b"] : [on];
    return [reads.map((read) => mapping(`input_${read}`, variable(read), "dataAssociation")), reads.join()];
  };
  /** A branch of a choice: a writer or a User Task. */
  const branch = (id: string): Part => {
    if (rand(2) === 0) return single(activity(id, userWork()), id, "U");
    const m = name();
    const [elements, flows] = writer(id, m, id);
    return { elements, flows, entry: id, exit: id, nodes: 1, tag: `W(${m})` };
  };
  const single = (element: Json, id: string, tag: string): Part => ({ elements: [element], flows: [], entry: id, exit: id, nodes: 1, tag });

  /** The compensation handler `id`: a writer, a User Task, or a Sub-Process that completes at once. */
  function compensationHandler(id: string): Readonly<{ elements: Json[]; flows: Json[]; tag: string }> {
    const marked: Json = { incoming: [], outgoing: [], forCompensation: true };
    switch (rand(4)) {
      case 0: return { elements: [activity(id, userWork(), marked)], flows: [], tag: "U" };
      case 1: return { elements: [scope(id, "embedded", {}, marked), start(`${id}s`, null, [], id), end(`${id}e`, "none", id)],
        flows: [flow(`${id}f`, `${id}s`, `${id}e`)], tag: "-" };
      default: {
        const n = name(); const [elements, flows] = writer(id, n, id, null, marked);
        return { elements, flows, tag: `W(${n})` };
      }
    }
  }

  function atom(): Part {
    switch (rand(15)) {
      case 0: case 1: {
        const id = fresh("W"); const n = name();
        const [elements, flows] = writer(id, n, id);
        return { elements, flows, entry: id, exit: id, nodes: 1, tag: `W(${n})` };
      }
      case 2: { const id = fresh("C"); const [trigger, tag] = condition(name()); return single(catchEvent(id, trigger), id, `C(${tag})`); }
      case 3: { const id = fresh("U"); return single(activity(id, userWork()), id, "U"); }
      case 4: {
        const id = fresh("H"); const [inputs, read] = heldInputs(name());
        return single(activity(id, userWork(), { inputs }), id, `H(${read})`);
      }
      case 5: {
        const id = fresh("T"); const [trigger, condTag] = condition(name()); const m = name(); const interrupting = rand(2) === 0;
        const [written, inner] = writer(`${id}w`, m, `${id}w`);
        const attached: Json = { boundaries: [boundary(`${id}b`, trigger, { interrupting })] };
        const kind = rand(3); const on = name(); const [inputs, read] = heldInputs(on);
        const [host, hostFlows] = kind === 0 ? writer(id, on, id, null, attached)
          : [[activity(id, userWork(), { ...attached, ...(kind === 1 ? { inputs } : {}) })], []];
        return {
          elements: [...host, ...written, end(`${id}e`)],
          flows: [flow(`${id}f1`, `${id}b`, `${id}w`), flow(`${id}f2`, `${id}w`, `${id}e`), ...inner, ...hostFlows],
          entry: id, exit: id, nodes: 3, tag: `T${kind === 2 ? "" : `[${kind === 0 ? `W(${on})` : `H(${read})`}]`}(${interrupting ? "int" : "nonint"} ${condTag}->W(${m}))`,
        };
      }
      case 6: {
        const id = fresh("X");
        if (rand(3) > 0) return single(throwing(id, signalThrow), id, "SigThrow");
        const n = name(); const payload = (signalThrow as { signal: { payload: Json } }).signal.payload;
        const copying: Json = { signal: { payload: { ...payload, payload: copies([mapping("copied", variable(n))]) } } };
        return { ...single(throwing(id, copying), id, `SigThrow(${n})`), options: { signalPayload: "variables" } };
      }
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
      case 10: {
        const id = fresh("G"); const [on, condTag] = flowCondition(name()); const chosen = branch(`${id}w`);
        return {
          elements: [gateway(id, exclusive([`${id}c`], `${id}d`)), ...chosen.elements, gateway(`${id}m`, exclusive([], merged))],
          flows: [flow(`${id}c`, id, chosen.entry, on), flow(`${id}d`, id, `${id}m`), flow(`${id}x`, chosen.exit, `${id}m`), ...chosen.flows],
          entry: id, exit: `${id}m`, nodes: 2 + chosen.nodes, tag: `XOR(${condTag}->${chosen.tag})`,
        };
      }
      case 11: {
        const id = fresh("O"); const [first, firstTag] = flowCondition(name()); const [second, secondTag] = flowCondition(name());
        const left = branch(`${id}l`); const right = branch(`${id}r`);
        return {
          elements: [gateway(id, inclusive([`${id}c1`, `${id}c2`], `${id}d`)), ...left.elements, ...right.elements, gateway(`${id}j`, inclusive([], null))],
          flows: [flow(`${id}c1`, id, left.entry, first), flow(`${id}c2`, id, right.entry, second), flow(`${id}d`, id, `${id}j`),
            flow(`${id}x1`, left.exit, `${id}j`), flow(`${id}x2`, right.exit, `${id}j`), ...left.flows, ...right.flows],
          entry: id, exit: `${id}j`, nodes: 2 + left.nodes + right.nodes, tag: `OR(${firstTag}->${left.tag}|${secondTag}->${right.tag})`,
        };
      }
      case 12: {
        const id = fresh("P"); const [on, condTag] = flowCondition(name()); const m = name();
        const [written, inner] = writer(`${id}w`, m, `${id}w`);
        return {
          elements: [scope(id, "embedded", {}, { boundaries: [boundary(`${id}b`, errorTrigger({ code: "E" }))] }), start(`${id}s`, null, [], id),
            gateway(`${id}g`, exclusive([`${id}c`], `${id}d`), {}, id), end(`${id}x`, raiseError, id), end(`${id}e`, "none", id), ...written, end(`${id}z`)],
          flows: [flow(`${id}f1`, `${id}s`, `${id}g`), flow(`${id}c`, `${id}g`, `${id}x`, on), flow(`${id}d`, `${id}g`, `${id}e`),
            flow(`${id}f2`, `${id}b`, `${id}w`), flow(`${id}f3`, `${id}w`, `${id}z`), ...inner],
          entry: id, exit: id, nodes: 3, tag: `Err(${condTag})->W(${m})`,
        };
      }
      case 13: {
        const id = fresh("A"); const m = name(); const waits = rand(3);
        const key = `${id}P`;
        const looping = rand(3); const mode = looping === 0 ? "sequential" : "parallel";
        const [trigger, condTag] = condition(name()); const interrupted = rand(3) === 0;
        const businessKey = rand(3) === 0 ? name() : null;
        const call = activity(id, callWork({ ...(businessKey === null ? {} : { businessKeys: [variable(businessKey)] }), calledElement: text(key), outputs: [mapping(m, literalValue({ kind: "string", value: id }))] }), {
          ...(looping === 2 ? {} : { multiInstance: loop({ outputDataItem: null, mode }) }),
          ...(interrupted ? { boundaries: [boundary(`${id}b`, trigger)] } : {}),
        });
        const body = waits === 2 ? [] : [waits === 0 ? activity(`${id}u`, userWork()) : catchEvent(`${id}u`, signal())];
        return {
          elements: [call, start(`${id}s`), ...body, end(`${id}e`), ...(interrupted ? [end(`${id}z`)] : [])],
          flows: [...(waits === 2 ? [flow(`${id}f1`, `${id}s`, `${id}e`)]
            : [flow(`${id}f1`, `${id}s`, `${id}u`), flow(`${id}f2`, `${id}u`, `${id}e`)]),
            ...(interrupted ? [flow(`${id}f3`, `${id}b`, `${id}z`)] : [])],
          entry: id, exit: id, nodes: interrupted ? 2 : 1,
          tag: `Call${looping === 2 ? "" : looping === 0 ? "seq" : "par"}{${["U", "SigCatch", "-"][waits]!}}->W(${m})${interrupted ? `(int ${condTag})` : ""}${businessKey === null ? "" : `[key ${businessKey}]`}`,
          ...(businessKey === null ? {} : { options: { calledBusinessKey: "evaluated" } }),
          processes: [{ definition: definitionRef(key), children: [`${id}s`, ...(waits === 2 ? [] : [`${id}u`]), `${id}e`], variables: [], executable: true, declarations: [], priorities: { job: null, task: null } }],
        };
      }
      case 14: {
        const id = fresh("Q");
        const handlers = Array.from({ length: 1 + rand(2) }, (_, at) => compensationHandler(`${id}h${String(at)}`));
        const subjects = handlers.map((_, at) => `${id}u${String(at)}`);
        const beside = subjects.length > 1;
        const [again, againTag] = !beside && rand(2) === 0 ? flowCondition(name()) : [null, ""];
        const entry = beside ? `${id}g` : again === null ? subjects[0]! : `${id}m`;
        const last = beside ? `${id}j` : again === null ? entry : `${id}c`;
        return {
          elements: [...subjects.map((subject, at) => activity(subject, userWork(), { compensationHandlers: [`${id}h${String(at)}`],
            boundaries: [boundary(`${subject}b`, compensationTrigger, { interrupting: false })] })),
            ...(beside ? [gateway(entry, "parallel"), gateway(`${id}j`, "parallel")] : []),
            ...(again === null ? [] : [gateway(entry, exclusive([], merged)), gateway(last, exclusive([`${id}a`], `${id}t`))]), throwing(id, compensateAll),
            ...handlers.flatMap((handler) => handler.elements)],
          flows: [...(beside ? subjects.flatMap((subject, at) => [flow(`${id}f${String(at)}`, entry, subject), flow(`${id}i${String(at)}`, subject, `${id}j`)]) : []),
            ...(again === null ? [] : [flow(`${id}r`, entry, subjects[0]!), flow(`${id}l`, subjects[0]!, last), flow(`${id}a`, last, entry, again)]),
            flow(`${id}t`, last, id), ...handlers.flatMap((handler) => handler.flows)],
          entry, exit: id, nodes: 1 + subjects.length + (beside || again !== null ? 2 : 0), tag: `Comp${again === null ? "" : `[again ${againTag}]`}{${handlers.map((handler) => handler.tag).join()}}`,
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

  /** An Event Sub-Process of the process, its start Conditional or Signal, interrupting or not, whose body writes. */
  function eventSubProcessPart(): Part & Readonly<{ interrupting: boolean }> {
    const id = "V"; const m = name(); const interrupting = rand(2) === 0;
    const [trigger, triggerTag] = rand(2) === 0 ? condition(name()) : [signal(), "Sig"];
    const [written, inner] = writer(`${id}w`, m, `${id}w`, id);
    return {
      elements: [scope(id, eventSubProcess(trigger, interrupting)), start(`${id}s`, trigger, [], id), ...written, end(`${id}e`, "none", id)],
      flows: [flow(`${id}f1`, `${id}s`, `${id}w`), flow(`${id}f2`, `${id}w`, `${id}e`), ...inner],
      entry: id, exit: id, nodes: 1, tag: `ESP(${interrupting ? "int" : "nonint"} ${triggerTag}->W(${m}))`, interrupting,
    };
  }

  function chain(parts: Part[]): Part {
    const flows = parts.flatMap((part) => part.flows);
    for (let index = 0; index + 1 < parts.length; index += 1) flows.push(flow(fresh("q"), parts[index]!.exit, parts[index + 1]!.entry));
    return {
      elements: parts.flatMap((part) => part.elements), flows, entry: parts[0]!.entry, exit: parts.at(-1)!.exit,
      nodes: parts.reduce((sum, part) => sum + part.nodes, 0), tag: parts.map((part) => part.tag).join("->"),
      processes: parts.flatMap((part) => part.processes ?? []),
      options: Object.assign({}, ...parts.map((part) => part.options ?? {})) as Json,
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
    const ends: number[] = [];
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
          const terminates = rand(4) === 0;
          elements.push(end(`E${String(index)}`, terminates ? terminateThrow : "none"));
          flows.push(flow(`eb${String(index)}`, lane.exit, `E${String(index)}`));
          nodes += 1;
          if (terminates) ends.push(index);
        }
      }
    }
    const handler = rand(3) === 0 ? eventSubProcessPart() : null;
    if (handler !== null) {
      elements.push(...handler.elements);
      flows.push(...handler.flows);
      nodes += handler.nodes;
    }
    const laneTag = (lane: Part, index: number): string => `[${lane.tag}${ends.includes(index) ? "->Term" : ""}]`;
    const tag = `${lanes.length === 1 ? lanes[0]!.tag
      : `${lanes.map(laneTag).join(" || ")}${join ? ` => J${tail === null ? "" : `->${tail.tag}`}` : ""}`}${handler === null ? "" : ` + ${handler.tag}`}`;
    const taken = [...lanes, ...(tail === null ? [] : [tail])];
    const processes = taken.flatMap((part) => part.processes ?? []);
    const program = declaringAll({ ...base(), elements: withMergeDefaults(elements, flows), flows, processes });
    // The standards profile refuses every interrupting Event Sub-Process (`profile.abnormalScopeEnd.withoutOutflow`).
    const options: Json = Object.assign({}, ...taken.map((part) => part.options ?? {}), handler?.interrupting === true ? { abnormalScopeEnd: "completesNormally" } : {});
    const everyWrite = rand(8) === 0;
    if (everyWrite) options.conditionalRetrigger = "eachWrite";
    return { json: wired(Object.keys(options).length === 0 ? program : withOptions(program, options)), tag: everyWrite ? `${tag} [eachWrite]` : tag, nodes };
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
