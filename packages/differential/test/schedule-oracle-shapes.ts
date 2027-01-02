/**
 * The schedule oracle's shape generator: seeded, deterministic models over the vocabulary of the `flow.concurrentWrite`
 * and `flow.concurrentInterference` refusal tables, at most `maxNodes` top-level flow nodes each. A shape is a start,
 * then one lane or a Parallel fork into two or three, each a chain of one or two atoms, then the lanes' own Ends, each
 * a Terminate End at times, or a Parallel join with an optional atom after it, and at times an Event Sub-Process of the
 * process, its start Conditional or Signal, interrupting or not, whose body writes. The atoms are writers, Conditional
 * catches, User Tasks, User Tasks whose Data Input Associations read one name or both (held while one is unset), User
 * Tasks, held ones too, or Sub-Processes that complete at once, each with a Conditional boundary (interrupting or not) whose path
 * writes, User Tasks and Sub-Processes whose output copies one name into another, Signal throws and catches, a Sub-Process throwing an Escalation its non-interrupting boundary catches before
 * writing, a Multi-Instance Sub-Process (parallel or sequential) around a writer, an Exclusive choice and an Inclusive
 * split with its join over conditions on the written names, a Sub-Process whose Exclusive choice may end in an Error
 * its interrupting boundary catches before writing, a Call Activity, looping at times and with an interrupting
 * Conditional boundary at times, whose called process waits at a User Task
 * or a Signal catch or completes at once and whose output writes, and one User Task, sent round again by a condition at times, or two beside each other with a
 * compensation handler each, before a throw that compensates them: a writer, a User Task or a Sub-Process that
 * completes at once, so a throw begins handlers together, or one once per record of its subject, and one's completion
 * resumes it. Conditions test presence or equality with `cmd`, a value no modeled writer writes, so an equality
 * separates the command's write from a writer's. The options are the standards profile's, since admission refuses every
 * other value beside `orderInvariant`, but for `abnormalScopeEnd` and `interruptedScopeEnd`, the latter of which an interrupting Event Sub-Process needs.
 * Every name the shape reads or writes is declared at the process (`declaringAll`).
 */
import {
  activity, base, boundary, callWork, catchEvent, compensationTrigger, definitionRef, end, errorTrigger, escalationTrigger, eventSubProcess, flow, gateway,
  literalValue, loop, mapping, scope, signal, signalThrow, start, terminateThrow, text, throwing, userWork, variable, wired, withOptions,
  writer,
} from "../../kernel/test/admission-refusal-support.ts";

import { seededPick } from "./schedule-agreement.ts";
import { declaringAll, type Bounds, type Stimulus } from "./schedule-oracle.ts";

type Json = Record<string, unknown>;
/** A fragment of a shape; `processes` are the processes its Call Activities call, whose elements `elements` holds. */
type Part = Readonly<{ elements: Json[]; flows: Json[]; entry: string; exit: string; nodes: number; tag: string; processes?: Json[] }>;
/** A drawn model; `scripted` are the inputs that reach what the oracle's own command search does not. */
export type Shape = Readonly<{ json: Json; tag: string; nodes: number; scripted?: readonly (readonly Stimulus[])[] }>;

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
    switch (rand(16)) {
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
        return single(throwing(id, signalThrow), id, "SigThrow");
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
        const call = activity(id, callWork({ calledElement: text(key), outputs: [mapping(m, literalValue({ kind: "string", value: id }))] }), {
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
          tag: `Call${looping === 2 ? "" : looping === 0 ? "seq" : "par"}{${["U", "SigCatch", "-"][waits]!}}->W(${m})${interrupted ? `(int ${condTag})` : ""}`,
          processes: [{ definition: definitionRef(key), children: [`${id}s`, ...(waits === 2 ? [] : [`${id}u`]), `${id}e`], variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }],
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
      case 15: {
        const id = fresh("D"); const read = name(); const written = name(); const waits = rand(2) === 0;
        const outputs = [mapping(written, variable(read))];
        return {
          elements: waits ? [activity(id, userWork(), { outputs })]
            : [scope(id, "embedded", {}, { outputs }), start(`${id}s`, null, [], id), end(`${id}e`, "none", id)],
          flows: waits ? [] : [flow(`${id}f`, `${id}s`, `${id}e`)], entry: id, exit: id, nodes: 1, tag: `${waits ? "U" : "Sub"}Copy(${read}->${written})`,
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
    // The standards profile refuses every interrupting Event Sub-Process (`profile.interruptedScopeEnd.terminated`).
    const interrupting = { branchSchedule: "orderInvariant", abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed" };
    return { json: wired(handler?.interrupting === true ? withOptions(program, interrupting) : program), tag, nodes };
  }
}

/**
 * `count` models of `seed` whose joins are ready together at one rest. Two to four joins each hold an arrival from the
 * start (a few hold two) while the User Task `U` stands before the Exclusive choice `X`, which may reach every
 * join; completed with no variable set, `U` leaves toward the End and every Inclusive join is ready at once, a Parallel one
 * once each of its flows is filled. The joins' tails end, wait, write, branch on what another tail writes, or lead on to
 * a later join, through the merge `M` to the last, which holds an arrival from the start through `M` too, so the drain of
 * one join can change what another reads or consumes. No tail leads back, so every closure ends without the step bound.
 */
export function roundShapes(seed: number, count: number): Shape[] {
  return Array.from({ length: count }, (_, index) => roundShape(seededPick(seed * 65_537 + index), `round ${String(seed)}.${String(index)}`));
}

function roundShape(pick: (options: number, round: number) => number, tag: string): Shape {
  const rand = (options: number): number => pick(options, 0);
  let counter = 0;
  const fresh = (prefix: string): string => `${prefix}${String((counter += 1))}`;
  const joins = Array.from({ length: 2 + rand(3) }, (_, index) => `J${String(index)}`);
  const elements: Json[] = [start("S"), activity("U", userWork()), end("E")];
  const flows: Json[] = [flow("su", "S", "U"), flow("u", "U", "X")];
  const reached = joins.map((join) => {
    for (let arrivals = rand(4) === 0 ? 2 : 1; arrivals > 0; arrivals -= 1) flows.push(flow(fresh("f"), "S", join));
    const id = fresh("x");
    flows.push(flow(id, "X", join, flowConditionOn(["a", "b"][rand(2)]!, false)));
    return id;
  });
  flows.push(flow("xe", "X", "E"));
  elements.push(gateway("X", exclusive(reached, "xe")), gateway("M", exclusive([], merged)));
  flows.push(flow("sm", "S", "M"), flow("me", "M", joins.at(-1)!));
  for (const [index, join] of joins.entries()) {
    const later = joins.slice(index + 1);
    const conditional = rand(3) === 0;
    const heads: string[] = [];
    for (let tail = 0; tail < (conditional ? 2 : 1); tail += 1) {
      let from = join;
      const lead = (to: string): void => {
        const id = fresh("t");
        flows.push(flow(id, from, to, conditional && tail === 0 && from === join ? flowConditionOn(["o1", "o2"][rand(2)]!, false) : null));
        if (from === join) heads.push(id);
        from = to;
      };
      for (let steps = rand(3); steps > 0; steps -= 1) {
        const id = fresh("N");
        const kind = rand(4);
        if (kind === 0) {
          const [written, inner] = writer(id, ["o1", "o2"][rand(2)]!, id);
          elements.push(...written);
          flows.push(...inner);
        } else elements.push(activity(id, kind === 1 ? userWork() : "manual"));
        lead(id);
      }
      lead(later.length === 0 ? "E" : index === 0 && tail === 0 ? "M" : ["E", "M", "M", later[rand(later.length)]!][rand(4)]!);
    }
    elements.push(gateway(join, conditional ? inclusive([heads[0]!], heads[1]!) : rand(4) === 0 ? "parallel" : inclusive([], null)));
  }
  const program = declaringAll({ ...base(), elements: withMergeDefaults(elements, flows), flows });
  return { json: wired(withOptions(program, { branchSchedule: "orderInvariant" })), tag, nodes: elements.length };
}

/**
 * `count` distinct models of `seed` in which an Event Sub-Process `V` that compensates may end before its handlers do.
 * `A`, compensable by `H`, leads to an Escalation that starts `V` without interrupting, then to the User Task `B`, a step
 * that throws the Signal or writes, and a tail. `V` compensates `A`, or the process does after `B`, and ends at a Terminate
 * End behind a catch or by an interrupting Event Sub-Process of its own, on the Signal or a condition; `H`, a Sub-Process,
 * holds catches, User Tasks, writers and throws of the Signal. `H` is declared beside `V`, not in it, and runs below the
 * throw that began it.
 */
export function undoneShapes(seed: number, count: number, attempts = count * 20): Shape[] {
  const seen = new Set<string>();
  const found: Shape[] = [];
  for (let drawn = 0; drawn < attempts && found.length < count; drawn += 1) {
    const shape = undoneShape(seededPick(seed * 65_537 + drawn));
    if (seen.has(shape.tag)) continue;
    seen.add(shape.tag);
    found.push(shape);
  }
  return found;
}

function undoneShape(pick: (options: number, round: number) => number): Shape {
  const rand = (options: number): number => pick(options, 0);
  const name = (): string => ["a", "b"][rand(2)]!;
  const elements: Json[] = [];
  const flows: Json[] = [];
  let counter = 0;
  const lead = (from: string, to: string): void => { flows.push(flow(`q${String((counter += 1))}`, from, to)); };
  const trigger = (): readonly [Json, string] => {
    if (rand(3) > 0) return [signal(), "Sig"];
    const on = name(); const equals = rand(2) === 0;
    return [conditionOn(on, equals), `${on}${equals ? "=" : "?"}`];
  };
  /** One step `id` in `parent`, a `catches` one too, with its tag. */
  const step = (id: string, parent: string | null, catches: boolean): string => {
    switch (rand(catches ? 5 : 3)) {
      case 0: elements.push(activity(id, userWork(), {}, parent)); return "U";
      case 1: elements.push(throwing(id, signalThrow, parent)); return "SigThrow";
      case 2: { const m = name(); const [written, inner] = writer(id, m, id, parent); elements.push(...written); flows.push(...inner); return `W(${m})`; }
      default: { const [on, tag] = trigger(); elements.push(catchEvent(id, on, [], parent)); return `C(${tag})`; }
    }
  };
  /** `from`, then the steps `ids` in `parent`, then `to`. */
  const path = (from: string, ids: readonly string[], to: string, parent: string | null, catches: boolean): string => {
    const tags = ids.map((id) => step(id, parent, catches));
    for (const [index, id] of [...ids, to].entries()) lead([from, ...ids][index]!, id);
    return tags.join("->");
  };
  const ids = (prefix: string, most: number): string[] => Array.from({ length: 1 + rand(most) }, (_, at) => `${prefix}${String(at)}`);

  elements.push(start("S"), activity("A", userWork(), { compensationHandlers: ["H"], boundaries: [boundary("Ab", compensationTrigger, { interrupting: false })] }),
    throwing("X", raiseEscalation), activity("B", userWork()), end("E"));
  lead("S", "A"); lead("A", "X"); lead("X", "B");
  const elsewhere = rand(4) === 0;
  if (elsewhere) { elements.push(throwing("CT", compensateAll)); lead("B", "CT"); }
  const tail = path(elsewhere ? "CT" : "B", ids("T", 2), "E", null, false);

  elements.push(scope("H", "embedded", {}, { incoming: [], outgoing: [], forCompensation: true }), start("Hs", null, [], "H"), end("He", "none", "H"));
  const handler = path("Hs", ids("Hb", 2), "He", "H", true);

  const started = escalationTrigger({ code: "X" });
  elements.push(scope("V", eventSubProcess(started, false), {}, { incoming: [], outgoing: [] }), start("Vs", started, [], "V"), end("Ve", "none", "V"));
  const work = elsewhere ? activity("Vw", userWork(), {}, "V") : throwing("Vw", compensateAll, "V");
  const [on, onTag] = trigger();
  const terminates = rand(2) === 0;
  elements.push(work);
  lead("Vw", "Ve");
  if (terminates) {
    elements.push(gateway("G", "parallel", {}, "V"), catchEvent("K", on, [], "V"), end("Kt", terminateThrow, "V"));
    lead("Vs", "G"); lead("G", "Vw"); lead("G", "K"); lead("K", "Kt");
  } else {
    elements.push(scope("I", eventSubProcess(on, true), {}, { incoming: [], outgoing: [] }, "V"), start("Is", on, [], "I"), end("Ie", "none", "I"));
    lead("Vs", "Vw"); lead("Is", "Ie");
  }
  const program = declaringAll({ ...base(), elements, flows });
  return {
    json: wired(withOptions(program, { branchSchedule: "orderInvariant", abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed" })), nodes: elements.length,
    tag: `undone V${elsewhere ? "" : "(Comp)"}{${terminates ? "Term" : "int"} ${onTag}}, ${elsewhere ? "Comp->" : ""}${tail}, H{${handler}}`,
  };
}

/** The bounds of one `openedShapes`, `contestedShapes` or `standingShapes` model: its closures have thousands of orders, and a race shows within the first 120. */
export const openedBounds: Bounds = { depth: 2, cap: 120, total: 360 };

/**
 * `count` distinct models of `seed` that open a Conditional subscription beside a write of the name it reads, inside work
 * one closure begins twice, so the write fires it under the writer's unit or the opener's as the schedule has it: the order
 * the two firings' work is numbered in is seen only where both lead to one element, which `shapes` never draws. A fork,
 * behind the User Task `A` at times, leads to the writer `W` and to a Sub-Process `H` entered twice or looping in parallel,
 * or to two User Tasks; each opens a boundary, interrupting or not, or a catch, whose path leads to the one User Task `V`,
 * a second command's target. The write meets the condition's name or the other one.
 */
export function openedShapes(seed: number, count: number, attempts = count * 20): Shape[] {
  const seen = new Set<string>();
  const found: Shape[] = [];
  for (let drawn = 0; drawn < attempts && found.length < count; drawn += 1) {
    const shape = openedShape(seededPick(seed * 65_537 + drawn));
    if (seen.has(shape.tag)) continue;
    seen.add(shape.tag);
    found.push(shape);
  }
  return found;
}

function openedShape(pick: (options: number, round: number) => number): Shape {
  const rand = (options: number): number => pick(options, 0);
  const reads = ["a", "b"][rand(2)]!;
  const writes = rand(4) === 0 ? (reads === "a" ? "b" : "a") : reads;
  const equals = rand(4) === 0;
  const trigger = conditionOn(reads, equals);
  const [written, inner] = writer("W", writes, "W");
  const elements: Json[] = [start("S"), gateway("P", "parallel"), ...written, end("E")];
  const flows: Json[] = [...inner, flow("w", "W", "E")];
  const behind = rand(2) === 0;
  if (behind) { elements.push(activity("A", userWork())); flows.push(flow("s", "S", "A"), flow("sa", "A", "P")); } else flows.push(flow("s", "S", "P"));
  const kind = rand(4);
  const interrupting = rand(4) === 0;
  const around = kind === 3 ? null : "H";
  /** The opener `id`, then a flow of what it opens into `V`; a User Task's own completion leads to `done`. */
  const opener = (id: string, done: string): void => {
    if (kind === 2) { elements.push(catchEvent(id, trigger, [], around)); flows.push(flow(`${id}v`, id, "V")); return; }
    elements.push(activity(id, userWork(), { boundaries: [boundary(`${id}b`, trigger, { interrupting })] }, around));
    flows.push(flow(`${id}d`, id, done), flow(`${id}v`, `${id}b`, "V"));
  };
  const entries = rand(2) === 0 ? ["pw", "p1", "p2"] : ["p1", "pw", "p2"];
  const target = (entry: string): string => (entry === "pw" ? "W" : kind === 3 ? `U${entry.slice(1)}` : "H");
  flows.push(...entries.filter((entry) => kind !== 1 || entry !== "p2").map((entry) => flow(entry, "P", target(entry))));
  if (kind === 3) { opener("U1", "E"); opener("U2", "E"); } else {
    elements.push(scope("H", "embedded", {}, kind === 1 ? { multiInstance: loop({ outputDataItem: null }) } : {}), start("Hs", null, [], "H"), end("He", "none", "H"));
    flows.push(flow("h", "H", "E"), flow("hs", "Hs", "U"));
    opener("U", "He");
  }
  elements.push(activity("V", userWork(), {}, around));
  flows.push(flow("v", "V", kind === 3 ? "E" : "He"));
  const program = declaringAll({ ...base(), elements, flows });
  const opened = `${interrupting ? "int" : "nonint"} ${reads}${equals ? "=" : "?"}`;
  return {
    json: wired(withOptions(program, { branchSchedule: "orderInvariant" })), nodes: elements.length,
    tag: `opened ${behind ? "U->" : ""}W(${writes})${entries[0] === "pw" ? " first" : ""} || ${[`H twice{U(${opened})->V}`, `MI{U(${opened})->V}`,
      `H twice{C(${reads}${equals ? "=" : "?"})->V}`, `U1, U2(${opened})->V`][kind]!}`,
  };
}

/**
 * `count` distinct models of `seed` whose host holds two or three Conditional handlers one input may make true together, a
 * contest its ranking decides, which `shapes` never draws, as it gives a host one handler. The host `H`, behind the User
 * Task `A` at times, is a User Task with boundaries or a Sub-Process around the User Task `U` with boundaries and Event
 * Sub-Processes, each interrupting or not. A handler's path writes a name, throws the Signal, waits for it, enters a
 * Sub-Process whose User Task waits for it on a boundary, waits at a User Task, ends its level or does nothing, so the
 * paths of two firings that both go on may meet.
 */
export function contestedShapes(seed: number, count: number, attempts = count * 20): Shape[] {
  const seen = new Set<string>();
  const found: Shape[] = [];
  for (let drawn = 0; drawn < attempts && found.length < count; drawn += 1) {
    const shape = contestedShape(seededPick(seed * 65_537 + drawn));
    if (seen.has(shape.tag)) continue;
    seen.add(shape.tag);
    found.push(shape);
  }
  return found;
}

function contestedShape(pick: (options: number, round: number) => number): Shape {
  const rand = (options: number): number => pick(options, 0);
  const elements: Json[] = [start("S"), end("E")];
  const flows: Json[] = [flow("h", "H", "E")];
  const lead = (source: string, target: string): void => { flows.push(flow(`${source}_${target}`, source, target)); };
  const behind = rand(2) === 0;
  if (behind) { elements.push(activity("A", userWork())); lead("S", "A"); lead("A", "H"); } else lead("S", "H");
  /** What follows `from` in the level `around`. */
  const path = (from: string, around: string | null): string => {
    const next = `${from}t`;
    const done = `${from}e`;
    const kind = rand(7);
    if (kind === 5) { elements.push(end(done, terminateThrow, around)); lead(from, done); return "Term"; }
    elements.push(end(done, "none", around));
    if (kind === 6) { lead(from, done); return "-"; }
    const name = ["a", "o"][rand(2)]!;
    if (kind === 0) { const [parts, inner] = writer(next, name, next, around); elements.push(...parts); flows.push(...inner); }
    if (kind === 1) elements.push(throwing(next, signalThrow, around));
    if (kind === 2) elements.push(catchEvent(next, signal(), [], around));
    if (kind === 3) elements.push(activity(next, userWork(), {}, around));
    if (kind === 4) {
      elements.push(scope(next, "embedded", {}, {}, around), start(`${next}s`, null, [], next), end(`${next}e`, "none", next),
        activity(`${next}u`, userWork(), { boundaries: [boundary(`${next}b`, signal())] }, next));
      lead(`${next}s`, `${next}u`); lead(`${next}u`, `${next}e`);
    }
    lead(from, next); lead(next, done);
    return [`W(${name})`, "throw", "catch", "U", "Sub{U(int Signal)}"][kind]!;
  };
  const scoped = rand(2) === 0;
  const handlers = Array.from({ length: 2 + (rand(3) === 0 ? 1 : 0) }, (_, index) => {
    const inside = scoped && rand(2) === 0;
    return { id: `${inside ? "K" : "B"}${String(index + 1)}`, inside, interrupting: rand(2) === 0, reads: rand(4) === 0 ? "b" : "a" };
  });
  const attached: Json = { boundaries: handlers.filter(({ inside }) => !inside)
    .map(({ id, interrupting, reads }) => boundary(id, conditionOn(reads, false), { interrupting })) };
  if (scoped) {
    elements.push(scope("H", "embedded", {}, attached), start("Hs", null, [], "H"), activity("U", userWork(), {}, "H"), end("He", "none", "H"));
    lead("Hs", "U"); lead("U", "He");
  } else elements.push(activity("H", userWork(), attached));
  const told = handlers.map(({ id, inside, interrupting, reads }) => {
    if (inside) {
      const trigger = conditionOn(reads, false);
      elements.push(scope(id, eventSubProcess(trigger, interrupting), {}, { incoming: [], outgoing: [] }, "H"), start(`${id}s`, trigger, [], id));
    }
    return `${inside ? "Event" : "boundary"} ${interrupting ? "int" : "nonint"} ${reads}->${path(inside ? `${id}s` : id, inside ? id : null)}`;
  });
  const program = declaringAll({ ...base(), elements, flows });
  return {
    json: wired(withOptions(program, { branchSchedule: "orderInvariant", abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed" })), nodes: elements.length,
    tag: `contested ${behind ? "U->" : ""}${scoped ? "Sub" : "U"}(${told.join(", ")})`,
  };
}

/**
 * `count` of `seed`'s small `shapes` with jobs standing in them: a root start, an Activity, a Gateway or a Sub-Process marked
 * `asyncBefore` or `asyncAfter`, so a closure begins while work stands as a job, which `shapes` never draws. Each gets two
 * more Event Sub-Processes at its root, both non-interrupting: `JK`, Conditional, whose body writes, waits or ends, and `JG`,
 * on the Signal, whose body writes twice in line, or writes and waits. A root start that stands leaves `JK` unevaluated, so
 * `JG`'s first write fires it whatever name it writes, beside what follows in `JG`.
 */
export function standingShapes(seed: number, count: number): Shape[] {
  return shapes(seed, count, 4).map((shape, index) => standingShape(shape, seededPick(seed * 65_537 + index)));
}

function standingShape(shape: Shape, pick: (options: number, round: number) => number): Shape {
  const rand = (options: number): number => pick(options, 0);
  const program = structuredClone(shape.json);
  const name = (): string => ["a", "b", "c", "d"][rand(4)]!;
  const reads = name();
  const on = conditionOn(reads, rand(4) === 0);
  const elements = [...(program.elements as Json[])];
  const flows = [...(program.flows as Json[])];
  /** The non-interrupting Event Sub-Process `id` on `trigger`, whose body writes each of `writes` in line and then waits when `waits`. */
  const handler = (id: string, trigger: Json, writes: readonly string[], waits: boolean): string => {
    elements.push(scope(id, eventSubProcess(trigger, false)), start(`${id}s`, trigger, [], id), end(`${id}e`, "none", id));
    let last = `${id}s`;
    const next = (to: string): void => { flows.push(flow(`${last}n`, last, to)); last = to; };
    for (const [index, written] of writes.entries()) {
      const [parts, inner] = writer(`${id}${String(index)}`, written, id, id);
      elements.push(...parts);
      flows.push(...inner);
      next(`${id}${String(index)}`);
    }
    if (waits) { elements.push(activity(`${id}u`, userWork(), {}, id)); next(`${id}u`); }
    next(`${id}e`);
    return `${id}{${[...writes.map((written) => `W(${written})`), ...(waits ? ["U"] : [])].join("->")}}`;
  };
  const watching = handler("JK", on, rand(2) === 0 ? [name()] : [], rand(2) === 0);
  const signalled = handler("JG", signal(), rand(2) === 0 ? [name(), name()] : [name()], rand(2) === 0);
  // A mark elsewhere shows no more: an inner start's, a boundary's and an Event Sub-Process's job is admitted, but the check walks
  // through it as if none stood (2026-12-28), and an End's or a throw's is refused (`job.asynchronous.event`).
  const sites = (program.elements as Json[]).flatMap((element) => {
    const [tag, body] = Object.entries(element)[0] as [string, Json];
    const { id, parent } = body.header as { id: string; parent: string | null };
    const { envelope, kind } = body.payload as { envelope: Json; kind?: Json | string };
    if (tag === "start") return parent === null && id === "S" ? [{ id, envelope, marks: ["asyncBefore"] }] : [];
    if (tag === "scope" && typeof kind === "object" && "eventSubProcess" in kind) return [];
    return tag === "activity" || tag === "gateway" || tag === "scope" ? [{ id, envelope, marks: ["asyncBefore", "asyncAfter"] }] : [];
  });
  const starts = sites.filter((site) => site.id === "S" && rand(2) === 0);
  const inside = sites.filter((site) => site.id !== "S");
  const marked = [...starts, ...(inside.length > 0 ? [inside[rand(inside.length)]!] : [])].map((site) => {
    const mark = site.marks[rand(site.marks.length)]!;
    site.envelope[mark] = true;
    return `${site.id} ${mark}`;
  });
  return {
    json: wired(declaringAll({ ...program, elements, flows })), nodes: shape.nodes + 2,
    tag: `${shape.tag} + ${watching} on ${reads} + ${signalled}, jobs ${marked.join(", ")}`,
  };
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
