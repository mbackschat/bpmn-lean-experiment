/**
 * The judge of a run whose steps overlapped (`host-interleavings.ts`): the kernel's population runner alone. A run is
 * right when the runner, given the same steps one after another in some order, gives every step the answer its client got
 * and ends with the same instances, their variables included. The order must keep what the clients saw: a step whose
 * answer came before another was sent stands before it, and the population commands stand as the ingress numbered them. No
 * rule here names a command, a wait or a result kind; what follows is all that may differ.
 *
 * - A step the host refused with a code of its own (`Answered.refusal`) is left out: it must have had no effect.
 * - A `skipped` entry is a receiver whose turn found it gone. Both sides drop them, but for a command that is split; a
 *   receiver skipped by mistake still lacks its `delivered` entry and its effect.
 *
 * Every other verdict that does not fail excuses the run. An excuse names one step of the run and the steps under way with
 * it, holds only for an order that this overlap can bring about, and spares nothing else: every answer and every final
 * state is compared as in `Verdict.Serial`.
 *
 * - `Verdict.LateCascade`: a thrown Signal goes on after its step was answered, so what was sent before it settled may come
 *   before it. The kernel has the commit and its Signals in one step, so that step stands later than it was answered, and
 *   what comes before it must do to the thrower's instance the same as if it stood after it (`Late`). The other excuses
 *   may come with this one.
 * - `Verdict.ToldEarly`: an instance's answer that committed nothing stands after a population command sent after it, with
 *   an input to that instance between them that neither had seen answered. A chain refuses an input before it accepts one,
 *   as it answers a Query, so the refusal may tell of a wait, or of an instance, whose registration is under way, and what
 *   its caller sends next may still miss it (CIB-LIM-0205).
 * - `Verdict.WithinFanOut`: an input fell between a command's snapshot of its receivers and the turn of one of them, which
 *   the engine contract allows (POPULATION-SEMANTICS-SPEC, "Signal broadcasts", item 4) and the runner, for which a command
 *   is one step, cannot do. The judge splits the command: it takes the receivers from the runner's own answer to it, and
 *   delivers to each with a step of its own (`turnsOf`).
 * - `Verdict.ReceiverGone`: the same for a command with one receiver, whose client is then told a failure no order gives
 *   (CIB-LIM-0206).
 * - `Verdict.MixedInstants`: a fan-out reads its receivers at no single instant (CIB-LIM-0205). Two steps to different
 *   instances, both under way with one fan-out, change places around it although the first was answered before the second
 *   was sent: the fan-out saw the second and not the first.
 * Not excused is a thrown Signal that reaches a wait opened after its throw (CIB-LIM-0212): the runner performs a Signal with
 * the step that threw it, and to allow any later receipt would hide a second one.
 *
 * - `Verdict.Undecided`: the search came to `kernelRunsBound` or `ordersBound` before it found an order or had tried all.
 * - `Verdict.Unfinished`: the run came to its own bound, `movesBound`, and nothing is known of how it ends.
 */
// guard-exception(16): harness: the population runner's answer the hosted run is compared with; its own pairing with
// Lean runs over the same scenarios
import { runPopulation } from "@bpmn-lean/kernel";
import { firstValueDisagreement } from "@bpmn-lean/differential";
import type { JsonValue } from "@bpmn-lean/temporal-host/host";

import { commandIdOf, isDeploy, isInstance, movesBound, type Json, type Operation, type Outcome, type Workload } from "./host-interleavings.ts";
import { populationStepDigests } from "./population-digest.ts";

/** Test sources run type-stripped, which has no `enum`. */
export const Verdict = Object.freeze({
  /** Some order of the steps, one after another, explains the run. */
  Serial: "serial",
  /** Only an order explains it in which the Signals an input threw came later than what was sent after its answer. */
  LateCascade: "lateCascade",
  /** Only an order explains it in which an instance told of a commit before the registry had it. */
  ToldEarly: "toldEarly",
  /** Only an order explains it in which an input fell between a command's snapshot and the turn of one of its receivers. */
  WithinFanOut: "withinFanOut",
  /** Only an order explains it in which a command reached its one receiver later than it found it. */
  ReceiverGone: "receiverGone",
  /** Only an order explains it in which a fan-out saw no single instant. */
  MixedInstants: "mixedInstants",
  /** The search for an order came to its bound. */
  Undecided: "undecided",
  /** The run came to its bound with moves left to make. */
  Unfinished: "unfinished",
  /** No order does. */
  Unexplained: "unexplained",
  /** A step was never answered though nothing was left to happen, or a Workflow Task fails for ever. */
  Stuck: "stuck",
} as const);
export type Verdict = typeof Verdict[keyof typeof Verdict];
export interface Judged {
  readonly verdict: Verdict;
  /** The order that explains the run, or what stood against the one that came furthest. */
  readonly why: string;
  /** How often the judge ran the kernel's runner. */
  readonly kernelRuns: number;
}

/** How often one judgement may run the kernel's runner. */
export const kernelRunsBound = 5_000;
/** How many steps one judgement may weigh as the next of an order, those whose result it has or that may not stand there included. */
export const ordersBound = 500_000;
/** A bound of the judge was spent; the message names it. */
class Spent extends Error {}

type Result = Readonly<{ deployments: readonly JsonValue[]; steps?: readonly Json[]; inputFailures?: readonly Json[]; inputCascades?: readonly Json[]; processStates: readonly JsonValue[] }>;
const none: Result = { deployments: [], processStates: [] };

/** `answer` without the entries of receivers that were gone, a cascade left empty by that dropped as the kernel drops one. */
function withoutSkipped(answer: JsonValue): JsonValue {
  if (Array.isArray(answer)) return answer.filter((entry) => (entry as Json | null)?.["kind"] !== "skipped").map(withoutSkipped);
  if (answer === null || typeof answer !== "object") return answer;
  return Object.fromEntries(Object.entries(answer).map(([key, value]) => [key, withoutSkipped(value as JsonValue)] as const)
    .filter(([key, value]) => key !== "cascade" || (value as readonly unknown[]).length > 0)) as JsonValue;
}

/** `value` without the times in it, for a run whose clock moved as the server's did. */
function untimed(value: JsonValue): JsonValue {
  if (Array.isArray(value)) return value.map(untimed);
  if (value === null || typeof value !== "object") return value;
  return Object.fromEntries(Object.entries(value).filter(([key]) => key !== "at" && key !== "logicalTimeMs")
    .map(([key, held]) => [key, untimed(held as JsonValue)])) as JsonValue;
}

/**
 * The kernel's final `states` without what the host says it does not tell, where `actual`, the host's, indeed lacks it; a
 * value the host does tell is compared. `broadcasts` are the Signals of the last input, which a Run that continues as new
 * does not carry on (`packages/kernel/src/state/codec.ts`), and a called process's `definition` is not stamped with its
 * deployment, since only the kernel's population binds Calls across deployments (docs/kernel/ARCHITECTURE-SPEC.md,
 * "Hosting gap").
 */
function asTold(expected: JsonValue, actual: JsonValue | undefined, unstamped = false): JsonValue {
  if (Array.isArray(expected)) return expected.map((entry, index) => asTold(entry, (actual as readonly JsonValue[] | undefined)?.[index], unstamped));
  if (expected === null || typeof expected !== "object") return unstamped && actual === null ? null : expected;
  const told = (actual ?? {}) as Readonly<Record<string, JsonValue>>;
  return Object.fromEntries(Object.entries(expected).filter(([key]) => key !== "broadcasts" || Object.hasOwn(told, key))
    .map(([key, value]) => [key, asTold(value as JsonValue, told[key], unstamped || key === "definition")])) as JsonValue;
}

const sameValue = (left: JsonValue, right: JsonValue): boolean => firstValueDisagreement(left, right, "value") === null;
const resolutionOf = (answer: JsonValue): Json | null => (answer as Json | null)?.["resolution"] as Json | undefined ?? null;

/**
 * `source` under a profile that takes a Signal delivered to one occurrence (`SignalDelivery`). Admission grants that only
 * beside the declared branch order, which is one of the orders `orderInvariant` leaves open.
 */
const targeted = (source: unknown): unknown => {
  const { options, ...program } = source as { readonly options: Json };
  return { ...program, options: { ...options, signalDelivery: "occurrenceTargeted", branchSchedule: "declarationDepthFirst" } };
};

/** The kernel runner over the steps of a workload in any order, each order's prefixes run once. */
export class Kernel {
  private readonly results = new Map<string, Result>();
  runs = 0;
  private weighed = 0;
  private readonly workload: Workload;
  private readonly deployments: readonly { readonly step: Json }[];
  constructor(workload: Workload, operations: readonly Operation[]) {
    this.workload = workload;
    this.deployments = operations.filter(({ step }) => step["kind"] === "deploy");
  }

  /** The result of `order`'s steps; throws when the runner takes no such order, an input before its instance's start. */
  result(order: readonly Operation[]): Result {
    const key = JSON.stringify(order.map(({ step, index }) => [index, commandIdOf(step), (step["stimulus"] as Json | undefined)?.["occurrence"] ?? null]));
    const known = this.results.get(key);
    if (known !== undefined) return known;
    if (this.runs === kernelRunsBound) throw new Spent(`more than ${String(kernelRunsBound)} runs of the kernel (kernelRunsBound)`);
    this.runs += 1;
    const { document, sources } = this.workload;
    const steps = order.filter(({ index }) => index >= 0).map(({ step }) => step);
    // The runner deploys every definition no step names before the first step, so one not deployed yet leaves the document.
    const deployed = order.filter(({ step }) => step["kind"] === "deploy");
    const present = new Set(deployed.map(({ step }) => step["definitionRef"]));
    // A turn of a split broadcast is a delivery to one occurrence, which some profiles refuse a caller.
    const targets = order.some(({ index }) => !Number.isInteger(index));
    const programs = deployed.map((operation) => sources[this.deployments.findIndex((known) => known.step === operation.step)]);
    const result = JSON.parse(JSON.stringify(runPopulation(targets ? programs.map(targeted) : programs,
      { ...document, definitions: document.definitions.filter(({ definitionRef }) => present.has(definitionRef)), steps },
      populationStepDigests(steps)))) as Result;
    this.results.set(key, result);
    return result;
  }

  /** Counts one step weighed as the next of an order. */
  weigh(): void {
    this.weighed += 1;
    if (this.weighed > ordersBound) throw new Spent(`more than ${String(ordersBound)} steps weighed (ordersBound)`);
  }

  /** `lastAnswer`, or `{noSuchOrder}`, which no host answer equals. */
  answerOrError(order: readonly Operation[]): JsonValue {
    try {
      return this.lastAnswer(order);
    } catch (error) {
      if (error instanceof Spent) throw error;
      return { noSuchOrder: String(error) };
    }
  }

  /** What the Signals reached that the last step of `order`, an input, threw. */
  cascadeOf(order: readonly Operation[]): readonly Json[] {
    const cascades = (steps: readonly Operation[]): readonly Json[] => steps.length === 0 ? [] : this.result(steps).inputCascades ?? [];
    const [before, after] = [cascades(order.slice(0, -1)), cascades(order)];
    return after.length === before.length ? [] : after.at(-1)!["entries"] as readonly Json[];
  }

  /** The definition `instanceId` was started from; the runner looks only whether there is such a one. */
  definitionOf(instanceId: string): unknown {
    const steps = this.workload.document.steps as readonly Json[];
    return steps.find((step) => step["instanceId"] === instanceId)?.["definitionRef"] ?? this.workload.document.definitions[0]!.definitionRef;
  }

  /** What the runner answers the last step of `order`, in the form `Answered` has. */
  lastAnswer(order: readonly Operation[]): JsonValue {
    const [before, after] = [order.length === 1 ? none : this.result(order.slice(0, -1)), this.result(order)];
    const { step } = order.at(-1)!;
    if (step["kind"] === "deploy") {
      // The host does not tell which ordinal a refused deployment took.
      const { deploymentId, versions, ...deployed } = after.deployments.at(-1)! as Json;
      return (Object.hasOwn(deployed["outcome"] as object, "code") ? deployed : { deploymentId, versions, ...deployed }) as JsonValue;
    }
    if (step["kind"] !== "instance") {
      const { commandId, resolution } = after.steps!.at(-1)!;
      return { commandId, resolution } as JsonValue;
    }
    const failures = after.inputFailures ?? [];
    if (failures.length === (before.inputFailures ?? []).length) return { outcome: "committed" };
    const { commandId: _commandId, ...failure } = failures.at(-1)!;
    return failure as JsonValue;
  }
}

/** Whether the client of `right` had `left`'s answer, or could have, when it sent its own, or the ingress numbered them so. */
function precedes(left: Operation, right: Operation): boolean {
  const [first, second] = [left.answer!.ordinal, right.answer!.ordinal];
  if (first !== null && second !== null && first !== second) return first < second;
  return left.answered < right.issued;
}
const overlap = (left: Operation, right: Operation): boolean => left.issued < right.ended && right.issued < left.ended;
const instanceOf = ({ step }: Operation): string | null => isInstance(step) ? step["instanceId"] as string : null;

/** Why a step may stand after another that `precedes` has it stand before. */
interface Excuse {
  readonly verdict: Verdict;
  /** The one step it is about, for the reader. */
  readonly of: Operation | null;
  /** Whether `left` may be passed by `right` at all. */
  readonly passes: (left: Operation, right: Operation) => boolean;
  /** Whether it holds with `left` next after `before`, which ends with `right` and then `between`. */
  readonly holds: (left: Operation, right: Operation, between: readonly Operation[], before: readonly Operation[]) => boolean;
}

/** What the last step of `order` reached in the root instance `instanceId`. */
function reachedIn(kernel: Kernel, order: readonly Operation[], instanceId: string): JsonValue {
  const objectsOf = (value: unknown): readonly Json[] => value === null || typeof value !== "object" ? []
    : [...Array.isArray(value) ? [] : [value as Json], ...Object.values(value).flatMap(objectsOf)];
  return objectsOf([kernel.answerOrError(order), kernel.cascadeOf(order)]).filter((entry) => {
    // A called instance's identity holds its root's.
    const reached = (entry["target"] as Json | undefined)?.["processInstanceId"];
    return typeof reached === "string" && (reached === instanceId || reached.includes(`:${instanceId}:`));
  }) as unknown as JsonValue;
}

/** An input whose thrown Signals were still under way when `right` was sent. */
const late = (kernel: Kernel): Excuse => ({
  verdict: Verdict.LateCascade, of: null,
  passes: (left, right) => isInstance(left.step) && right.issued < left.ended && instanceOf(left) !== instanceOf(right),
  holds: (left, right, between, before) => {
    const instanceId = instanceOf(left)!;
    const as = before.slice(0, before.length - between.length);
    const after = [...as.slice(0, -1), ...between.filter((other) => !precedes(right, other)), left, right];
    return sameValue(reachedIn(kernel, as, instanceId), reachedIn(kernel, after, instanceId));
  },
});

/** The refusal `told`, which tells of an input to its instance that was not answered yet. */
function early(told: Operation, taken: readonly Operation[]): Excuse {
  const tells = (other: Operation, right: Operation): boolean => other !== told && instanceOf(other) === instanceOf(told) &&
    other.issued < told.answered && right.issued < other.answered;
  return {
    verdict: Verdict.ToldEarly, of: told,
    passes: (left, right) => left === told && !isInstance(right.step) && !isDeploy(right.step) && taken.some((other) => tells(other, right)),
    holds: (_left, right, between) => between.some((other) => tells(other, right)),
  };
}

/** The inputs that `fan` was under way with, of which it saw the later and not the earlier. */
const mixed = (fan: Operation): Excuse => ({
  verdict: Verdict.MixedInstants, of: fan,
  passes: (left, right) => left !== fan && right !== fan && isInstance(left.step) && isInstance(right.step) && instanceOf(left) !== instanceOf(right) &&
    overlap(fan, left) && overlap(fan, right),
  holds: (_left, _right, between) => between.includes(fan),
});

const workflowClosed = "workflow-closed";

/** One receiver's turn: the step that delivers to it, and the root instance it is in. */
interface Turn {
  readonly target: JsonValue;
  readonly step: Operation;
}

/** The wait `target` with the root instance that holds it, `null` when it is not open in `states`. */
const waitAt = (states: readonly JsonValue[], target: JsonValue): readonly [root: string, wait: Json] | null => {
  for (const state of states as unknown as readonly Json[]) {
    const wait = (state["openWaits"] as readonly Json[]).find(({ id }) => sameValue(id as JsonValue, target));
    if (wait !== undefined) return [state["instanceId"] as string, wait];
  }
  return null;
};

/**
 * The turns of `fan` sent after `order`: every receiver the runner reaches with it, a cascade's left out, which its own
 * turn brings about, each with a delivery of `fan`'s content to it. `null` when the runner reaches something no delivery
 * does, as an instance it starts.
 */
function turnsOf(kernel: Kernel, order: readonly Operation[], fan: Operation): readonly Turn[] | null {
  const resolution = resolutionOf(kernel.answerOrError([...order, fan]));
  if (resolution === null) return null;
  const entries = resolution["entries"] as readonly Json[] | undefined ?? (Object.hasOwn(resolution, "target") ? [resolution] : []);
  const { address, criteria, commandId, at, kind: _kind, mode: _mode, order: _order, ...content } = fan.step;
  const { processStates } = order.length === 0 ? none : kernel.result(order);
  const ran = [...order];
  const turns: Turn[] = [];
  for (let index = 0; index < entries.length;) {
    const named = entries[index]!["target"] as Json | undefined;
    const target = (named?.["occurrence"] ?? named ?? null) as JsonValue;
    const found = target === null ? null : waitAt(processStates, target);
    if (found === null) return null;
    const [instanceId, { detail }] = found;
    const { kind, channel } = detail as Json;
    const definitionRef = kernel.definitionOf(instanceId);
    const stimulus = { kind: "deliver", commandId, at, occurrence: target, ...content,
      ...(criteria === undefined ? {} : { correlation: criteria }), trigger: channel === undefined ? { kind, ...address as Json } : { kind, channel } };
    const step = { ...fan, index: fan.index + 0.5, step: { kind: "instance", definitionRef, instanceId, at, stimulus } };
    turns.push({ target, step });
    ran.push(step);
    index += 1 + kernel.cascadeOf(ran).length;
  }
  return turns;
}

/** Judges what running `workload` came to. */
export function judge(workload: Workload, outcome: Outcome): Judged {
  if (outcome.stuck !== null) return { verdict: Verdict.Stuck, why: outcome.stuck, kernelRuns: 0 };
  if (outcome.unfinished) return { verdict: Verdict.Unfinished, why: `more than ${String(movesBound)} moves (movesBound)`, kernelRuns: 0 };
  const kernel = new Kernel(workload, outcome.operations);
  try {
    return { ...judged(workload, outcome, kernel), kernelRuns: kernel.runs };
  } catch (error) {
    if (!(error instanceof Spent)) throw error;
    return { verdict: Verdict.Undecided, why: error.message, kernelRuns: kernel.runs };
  }
}

function judged(workload: Workload, outcome: Outcome, kernel: Kernel): Omit<Judged, "kernelRuns"> {
  const timed = (value: JsonValue): JsonValue => workload.continuationBytes === null ? value : untimed(value);
  const form = (value: JsonValue): JsonValue => timed(withoutSkipped(value));
  const taken = outcome.operations.filter(({ answer }) => answer!.refusal === null);
  let furthest = -1;
  let against = "";
  const note = (depth: number, order: readonly Operation[], expected: JsonValue, actual: JsonValue): void => {
    if (depth <= furthest) return;
    furthest = depth;
    against = `${order.map(({ step }) => commandIdOf(step)).join(", ")}: ${JSON.stringify(firstValueDisagreement(expected, actual, "kernel against host"))}`;
  };
  /** What decides how an order goes on: the steps left, where the kernel is, and what each instance took in which order. */
  const placeOf = ({ order, ran, rest, split, reached }: Order, excused: boolean): string => {
    const { deployments, processStates, steps = [], inputCascades = [] } = ran.length === 0 ? none : kernel.result(ran);
    // A State keeps the order its waits came to stand in, which decides a broadcast's and which no observation tells.
    const took = processStates.map((state) => {
      const instanceId = (state as Json)["instanceId"] as string;
      const text = `"${instanceId}"`;
      const touching = new Set([...steps, ...inputCascades].filter((told) => { const written = JSON.stringify(told); return written.includes(text) || written.includes(`:${instanceId}:`); })
        .map(({ commandId }) => commandId));
      return ran.filter((operation) => instanceOf(operation) === instanceId || touching.has(commandIdOf(operation.step))).map(({ index }) => index);
    });
    // An excuse looks at what stands between two steps, so while one of the two is still to come the order itself counts.
    const passed = excused ? order.findIndex((placed) => rest.some((other) => precedes(other, placed))) : -1;
    return JSON.stringify([rest.map(({ index, step }) => `${String(index)} ${commandIdOf(step)}`), deployments, processStates, took,
      passed < 0 ? null : order.slice(passed).map(({ index }) => index), split === null ? null : split.turns.map(({ target }) => target), reached]);
  };
  /** An order of the steps that keeps `precedes` but for `excuses`, `fan` split into its turns, and explains the run. */
  const search = (excuses: readonly Excuse[], fan: Operation | null = null): readonly Operation[] | null => {
    // Orders of the same steps that brought the kernel to the same place go on alike, so only the first is followed.
    const followed = new Set<string>();
    const extend = (at: Order): readonly Operation[] | null => {
      const { order, ran, rest, split, reached } = at;
      if (split !== null && split.turns.length === 0) {
        const [expected, actual] = [timed(answerOf(fan!, reached)), timed(fan!.answer!.value)];
        if (!sameValue(expected, actual)) {
          note(order.length, order, expected, actual);
          return null;
        }
        return extend({ order, ran, rest, split: null, reached: [] });
      }
      if (rest.length === 0 && split === null) {
        const [expected, actual] = [form(asTold(kernel.result(ran).processStates, outcome.states)), form(outcome.states)];
        if (firstValueDisagreement(expected, actual, "states") === null) return order;
        note(order.length + 1, order, expected, actual);
        return null;
      }
      const place = placeOf(at, excuses.length > 0);
      if (followed.has(place)) return null;
      followed.add(place);
      if (split !== null) {
        const [turn, ...turns] = split.turns;
        kernel.weigh();
        const { processStates } = kernel.result(ran);
        const open = waitAt(processStates, turn!.target) !== null;
        const longer = [...ran, turn!.step];
        const refusal = kernel.answerOrError(longer) as Json;
        // The host refuses for an instance that has ended with a code of its own, where the kernel names the wait that is gone.
        const ended = !open && (processStates as readonly Json[]).some(({ instanceId, status }) => instanceId === instanceOf(turn!.step) && status !== "running");
        const answer = ended && resolutionOf(fan!.answer!.value)?.["code"] === workflowClosed ? { ...refusal, code: workflowClosed } : refusal;
        const entries: readonly Json[] = answer["outcome"] === "committed" ? [{ kind: "delivered", target: turn!.target }, ...kernel.cascadeOf(longer)]
          : open || !fansOut(fan!) ? [{ kind: "failed", target: turn!.target, ...answer }] : [{ kind: "skipped", target: turn!.target }];
        const found = extend({ order, ran: longer, rest, split: { turns }, reached: [...reached, ...entries] });
        if (found !== null) return found;
      }
      for (const next of rest) {
        kernel.weigh();
        // Between the turns of a command the ingress takes no other.
        if (split !== null && !(isInstance(next.step) && overlap(fan!, next))) continue;
        if (rest.some((other) => other !== next && precedes(other, next) && !excuses.some((excuse) => excuse.passes(other, next)))) continue;
        if (order.some((placed, index) => precedes(next, placed) &&
          !excuses.some((excuse) => excuse.passes(next, placed) && excuse.holds(next, placed, order.slice(index + 1), order)))) continue;
        const others = rest.filter((other) => other !== next);
        if (next === fan) {
          const turns = turnsOf(kernel, ran, fan);
          const found = turns === null || turns.length === 0 ? null : extend({ order: [...order, fan], ran, rest: others, split: { turns }, reached: [] });
          if (found !== null) return found;
          continue;
        }
        const longer = [...ran, next];
        const [expected, actual] = [form(kernel.answerOrError(longer)), form(next.answer!.value)];
        if (firstValueDisagreement(expected, actual, "answer") !== null) {
          note(order.length, [...order, next], expected, actual);
          continue;
        }
        const found = extend({ order: [...order, next], ran: longer, rest: others, split, reached });
        if (found !== null) return found;
      }
      return null;
    };
    return extend({ order: [], ran: [], rest: taken, split: null, reached: [] });
  };
  const told = (order: readonly Operation[]): string => order.filter(({ index }) => index >= 0).map(({ step }) => commandIdOf(step)).join(", ");
  const serial = search([]);
  if (serial !== null) return { verdict: Verdict.Serial, why: told(serial) };
  const why = against;
  const thrown = late(kernel);
  // A population command, or an input whose thrown Signals went on after its answer.
  const commands = taken.filter(({ step }) => !isInstance(step) && !isDeploy(step));
  const fans = taken.filter((operation) => commands.includes(operation) || operation.ended > operation.answered);
  const under = (fan: Operation): boolean => taken.some((other) => other !== fan && isInstance(other.step) && overlap(fan, other));
  const attempts: readonly (readonly [Excuse, Operation | null])[] = [
    ...taken.some(({ answered, ended }) => ended > answered) ? [[thrown, null] as const] : [],
    ...taken.filter(({ step, answer }) => isInstance(step) && (answer!.value as Json)["outcome"] !== "committed").map((operation) => [early(operation, taken), null] as const),
    ...commands.filter(under).map((fan) => [{ ...thrown, of: fan,
      verdict: fansOut(fan) ? Verdict.WithinFanOut : Verdict.ReceiverGone }, fan] as const),
    ...fans.filter(under).map((fan) => [mixed(fan), null] as const),
  ];
  for (const [excuse, fan] of attempts) {
    const order = search([thrown, excuse], fan);
    if (order !== null) return { verdict: excuse.verdict, why: `${excuse.of === null ? "" : `${commandIdOf(excuse.of.step)} in `}${told(order)}` };
  }
  return { verdict: Verdict.Unexplained, why };
}

/** An order as far as it goes. */
interface Order {
  /** The steps as they stand, a split command where it took its snapshot. */
  readonly order: readonly Operation[];
  /** What the kernel ran for them, a split command's turns for the command. */
  readonly ran: readonly Operation[];
  readonly rest: readonly Operation[];
  /** The turns still to come of the split command under way. */
  readonly split: { readonly turns: readonly Turn[] } | null;
  /** The entries of its turns so far. */
  readonly reached: readonly Json[];
}

/** Whether the host answered `fan` with an entry for every receiver, and not with what its one receiver did. */
const fansOut = (fan: Operation): boolean => Object.hasOwn(resolutionOf(fan.answer!.value) ?? {}, "entries");

/** What a command whose turns came to `reached` answers, in the form the host's answer to it has. */
function answerOf(fan: Operation, reached: readonly Json[]): JsonValue {
  const { commandId, resolution } = fan.answer!.value as Json;
  if (fansOut(fan)) {
    return { commandId, resolution: { kind: (resolution as Json)["kind"], entries:
      reached.map((entry) => entry["kind"] === "failed" && !Object.hasOwn(entry["target"] as Json, "kind") ? { ...entry, target: { kind: "occurrence", occurrence: entry["target"] } } : entry) } } as JsonValue;
  }
  const [first, ...cascade] = reached;
  const { kind, target, ...refusal } = first!;
  return { commandId, resolution: kind === "delivered" ? { kind: "committed", target, ...cascade.length === 0 ? {} : { cascade } } : { kind: "failed", target, ...refusal } } as JsonValue;
}
