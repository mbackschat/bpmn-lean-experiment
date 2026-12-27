/**
 * The judge of a run whose steps overlapped (`host-interleavings.ts`): the kernel's population runner alone. A run is
 * right when the runner, given the same steps one after another in some order, gives every step the answer its client got
 * and ends with the same instances, their variables included. The order must keep what the clients saw: a step whose
 * answer came before another was sent stands before it, and the population commands stand as the ingress numbered them. No
 * rule here names a command, a wait or a result kind; what follows is all that may differ.
 *
 * - A step the host refused with a code of its own (`Answered.refusal`) is left out: it must have had no effect.
 * - A thrown Signal goes on after its step was answered, so a step sent before it settled may stand on either side of it.
 * - A `skipped` entry is a receiver whose turn found it gone; the kernel, whose snapshot and turns are one instant, has no
 *   entry for it. Both sides drop them; a receiver skipped by mistake still lacks its `delivered` entry and its effect.
 * - `Verdict.MixedInstants`: no such order exists, but one does with what CIB-LIM-0205 discloses, that a fan-out reads its
 *   receivers at no single instant. Two steps to different instances, both under way with one fan-out, may then change
 *   places although the first was answered before the second was sent: the fan-out saw the second and not the first.
 * - `Verdict.ReceiverGone`: the same for a fan-out that found a receiver which was gone at its turn (`skipped`), or an
 *   order exists once a command is left out whose only receiver was gone (`failed`), an input under way with it. All its
 *   receivers may have been read at one instant, so CIB-LIM-0205, which that would close, does not cover it.
 * - `Verdict.ToldEarly`: an order exists once an instance's answer that committed nothing need not stand before what was
 *   sent after it. A chain refuses an input before it accepts one, as it answers a Query, so the refusal may tell of a
 *   wait, or of an instance, whose registration is under way, and what its caller sends next may still miss it.
 * - `Verdict.WithinFanOut`: no order of whole commands can say it. A command that reached several receivers, each its own
 *   unit of commitment, had an input to one of those instances between two of them, which the engine contract allows
 *   (POPULATION-SEMANTICS-SPEC, "Signal broadcasts", item 4) and the runner, for which a command is one step, cannot do.
 *   The judge then compares only what that command did not reach, and that it reached no occurrence twice.
 * - `Verdict.Undecided`: the search came to `kernelRunsBound` or `ordersBound` before it found an order or had tried all.
 * - `Verdict.Unfinished`: the run came to its own bound, `movesBound`, and nothing is known of how it ends.
 * All but the first are verdicts of their own, never a pass.
 */
// guard-exception(16): harness: the population runner's answer the hosted run is compared with; its own pairing with
// Lean runs over the same scenarios
import { runPopulation } from "@bpmn-lean/kernel";
import { firstValueDisagreement } from "@bpmn-lean/differential";
import type { JsonValue } from "@bpmn-lean/temporal-host/host";

import { commandIdOf, movesBound, type Json, type Operation, type Outcome, type Workload } from "./host-interleavings.ts";
import { populationStepDigests } from "./population-digest.ts";

/** Test sources run type-stripped, which has no `enum`. */
export const Verdict = Object.freeze({
  /** Some order of the steps, one after another, explains the run. */
  Serial: "serial",
  /** Only an order explains it in which a fan-out saw no single instant. */
  MixedInstants: "mixedInstants",
  /** Only an order explains it in which a command reached its receivers later than it found them. */
  ReceiverGone: "receiverGone",
  /** Only an order explains it in which an instance told of a commit before the registry had it. */
  ToldEarly: "toldEarly",
  /** An input fell between two receivers of one command; what the command did not reach is explained. */
  WithinFanOut: "withinFanOut",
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

type Result = Readonly<{ deployments: readonly JsonValue[]; steps?: readonly Json[]; inputFailures?: readonly Json[]; processStates: readonly JsonValue[] }>;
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
    const key = order.map(({ step, index }) => `${String(index)}${commandIdOf(step)}`).join("\n");
    const known = this.results.get(key);
    if (known !== undefined) return known;
    if (this.runs === kernelRunsBound) throw new Spent(`more than ${String(kernelRunsBound)} runs of the kernel (kernelRunsBound)`);
    this.runs += 1;
    const { document, sources } = this.workload;
    const steps = order.filter(({ index }) => index >= 0).map(({ step }) => step);
    // The runner deploys every definition no step names before the first step, so one not deployed yet leaves the document.
    const deployed = order.filter(({ step }) => step["kind"] === "deploy");
    const present = new Set(deployed.map(({ step }) => step["definitionRef"]));
    const result = JSON.parse(JSON.stringify(runPopulation(deployed.map((operation) => sources[this.deployments.findIndex((known) => known.step === operation.step)]),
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

const isInstance = ({ step }: Operation): boolean => step["kind"] === "instance";
const overlap = (left: Operation, right: Operation): boolean => left.issued < right.ended && right.issued < left.ended;

/** Whether `left` must stand before `right`. */
function precedes(left: Operation, right: Operation): boolean {
  const [first, second] = [left.answer!.ordinal, right.answer!.ordinal];
  if (first !== null && second !== null && first !== second) return first < second;
  return left.ended < right.issued;
}

/** Whether `answer` holds a receiver that was gone at its turn. */
const skips = (answer: JsonValue): boolean => Array.isArray(answer) ? answer.some(skips)
  : answer !== null && typeof answer === "object" && ((answer as Json)["kind"] === "skipped" || Object.values(answer as Json).some((held) => skips(held as JsonValue)));

/** Whether one of `fans` was under way with both `left` and `right`, inputs of different instances. */
function underOneFanOut(fans: readonly Operation[], left: Operation, right: Operation): boolean {
  return isInstance(left) && isInstance(right) && left.step["instanceId"] !== right.step["instanceId"] &&
    fans.some((fan) => fan !== left && fan !== right && overlap(fan, left) && overlap(fan, right));
}

/** Whether `operation`'s answer tells of an instance without having committed anything to it. */
const onlyTold = ({ step, answer }: Operation): boolean => step["kind"] === "instance" && (answer!.value as Json)["outcome"] !== "committed";

/** Every object in `value`. */
const objectsOf = (value: unknown): readonly Json[] => value === null || typeof value !== "object" ? []
  : [...Array.isArray(value) ? [] : [value as Json], ...Object.values(value).flatMap(objectsOf)];

/**
 * The instances of `states` a command reached, a called instance's root by the identity that holds its own; `null` when
 * its answer has fewer than two receivers or one twice.
 */
function reachedBy(answer: JsonValue, states: readonly JsonValue[]): ReadonlySet<string> | null {
  const objects = objectsOf(answer);
  const targets = objects.filter((entry) => Object.hasOwn(entry, "target") && entry["kind"] !== "skipped").map(({ target }) => JSON.stringify(target));
  if (targets.length < 2 || new Set(targets).size < targets.length) return null;
  const named = objects.flatMap((entry) => ["processInstanceId", "instanceId"].map((key) => entry[key]).filter((id) => typeof id === "string"));
  return new Set(states.map((state) => (state as Json)["instanceId"] as string).filter((id) => named.some((name) => name === id || name.includes(`:${id}:`))));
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
  const form = (value: JsonValue): JsonValue => workload.continuationBytes === null ? withoutSkipped(value) : untimed(withoutSkipped(value));
  const taken = outcome.operations.filter(({ answer }) => answer!.refusal === null);
  let furthest = -1;
  let against = "";
  const note = (depth: number, order: readonly Operation[], expected: JsonValue, actual: JsonValue): void => {
    if (depth <= furthest) return;
    furthest = depth;
    against = `${order.map(({ step }) => commandIdOf(step)).join(", ")}: ${JSON.stringify(firstValueDisagreement(expected, actual, "kernel against host"))}`;
  };
  /** An order of `operations` that keeps `before` and explains everything but the instances `apart`. */
  const search = (operations: readonly Operation[], before: (left: Operation, right: Operation) => boolean,
    apart: ReadonlySet<string> = new Set()): readonly Operation[] | null => {
    const others = (states: readonly JsonValue[]) => states.filter((state) => !apart.has((state as Json)["instanceId"] as string));
    // Orders of the same steps that brought the kernel to the same place go on alike, so only the first is followed.
    const followed = new Set<string>();
    const extend = (order: readonly Operation[], rest: readonly Operation[]): readonly Operation[] | null => {
      if (rest.length === 0) {
        const states = others(outcome.states);
        const [expected, actual] = [form(asTold(others(kernel.result(order).processStates), states)), form(states)];
        if (firstValueDisagreement(expected, actual, "states") === null) return order;
        note(order.length + 1, order, expected, actual);
        return null;
      }
      if (order.length > 0) {
        const { deployments, processStates } = kernel.result(order);
        const place = JSON.stringify([rest.map((operation) => operations.indexOf(operation)), deployments, processStates]);
        if (followed.has(place)) return null;
        followed.add(place);
      }
      for (const next of rest) {
        kernel.weigh();
        if (rest.some((other) => other !== next && before(other, next))) continue;
        const longer = [...order, next];
        const [expected, actual] = [form(kernel.answerOrError(longer)), form(next.answer!.value)];
        const compared = !isInstance(next) || !apart.has(next.step["instanceId"] as string) || Object.hasOwn(expected as object, "noSuchOrder");
        if (compared && firstValueDisagreement(expected, actual, "answer") !== null) {
          note(order.length, longer, expected, actual);
          continue;
        }
        const found = extend(longer, rest.filter((other) => other !== next));
        if (found !== null) return found;
      }
      return null;
    };
    return extend([], operations);
  };
  const told = (order: readonly Operation[]): string => order.filter(({ index }) => index >= 0).map(({ step }) => commandIdOf(step)).join(", ");
  const serial = search(taken, precedes);
  if (serial !== null) return { verdict: Verdict.Serial, why: told(serial) };
  const early = taken.some(onlyTold) ? search(taken, (left, right) => !onlyTold(left) && precedes(left, right)) : null;
  if (early !== null) return { verdict: Verdict.ToldEarly, why: told(early) };
  // A population command, or an input whose thrown Signals went on after its answer.
  const fans = outcome.operations.filter((operation) => operation.step["kind"] !== "deploy" && (!isInstance(operation) || operation.ended > operation.answered));
  const under = (allowed: readonly Operation[]) => search(taken, (left, right) => precedes(left, right) && !underOneFanOut(allowed, left, right));
  const mixed = under(fans.filter(({ answer }) => !skips(answer!.value)));
  if (mixed !== null) return { verdict: Verdict.MixedInstants, why: told(mixed) };
  const reached = taken.filter((operation) => operation.answer!.gone !== true || !taken.some((other) => other !== operation && isInstance(other) && overlap(other, operation)));
  const gone = under(fans) ?? (reached.length === taken.length ? null : search(reached, precedes));
  if (gone !== null) return { verdict: Verdict.ReceiverGone, why: told(gone) };
  const why = against;
  for (const fan of fans) {
    const instances = reachedBy(fan.answer!.value, outcome.states);
    if (instances === null || !taken.some((other) => other !== fan && isInstance(other) && overlap(other, fan) && instances.has(other.step["instanceId"] as string))) continue;
    const apart = search(taken.filter((operation) => operation !== fan), precedes, instances);
    if (apart !== null) return { verdict: Verdict.WithinFanOut, why: `apart from ${commandIdOf(fan.step)}: ${told(apart)}` };
  }
  return { verdict: Verdict.Unexplained, why };
}
