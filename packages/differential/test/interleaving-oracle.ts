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
 * The last two are verdicts of their own, never a pass.
 */
// guard-exception(16): harness: the population runner's answer the hosted run is compared with; its own pairing with
// Lean runs over the same scenarios
import { runPopulation } from "@bpmn-lean/kernel";
import { firstValueDisagreement } from "@bpmn-lean/differential";
import type { JsonValue } from "@bpmn-lean/temporal-host/host";

import { commandIdOf, type Json, type Operation, type Outcome, type Workload } from "./host-interleavings.ts";
import { populationStepDigests } from "./population-digest.ts";

/** Test sources run type-stripped, which has no `enum`. */
export const Verdict = Object.freeze({
  /** Some order of the steps, one after another, explains the run. */
  Serial: "serial",
  /** Only an order explains it in which a fan-out saw no single instant. */
  MixedInstants: "mixedInstants",
  /** Only an order explains it in which a command reached its receivers later than it found them. */
  ReceiverGone: "receiverGone",
  /** No order does. */
  Unexplained: "unexplained",
  /** A step was never answered, or the host stood still or never came to rest. */
  Stuck: "stuck",
} as const);
export type Verdict = typeof Verdict[keyof typeof Verdict];
export interface Judged {
  readonly verdict: Verdict;
  /** The order that explains the run, or what stood against the one that came furthest. */
  readonly why: string;
}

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

  /** `lastAnswer`, or `{noSuchOrder}`, which no host answer equals. */
  answerOrError(order: readonly Operation[]): JsonValue {
    try {
      return this.lastAnswer(order);
    } catch (error) {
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

/** Judges what running `workload` came to. */
export function judge(workload: Workload, outcome: Outcome): Judged {
  if (outcome.stuck !== null) return { verdict: Verdict.Stuck, why: outcome.stuck };
  const kernel = new Kernel(workload, outcome.operations);
  const form = (value: JsonValue): JsonValue => workload.continuationBytes === null ? withoutSkipped(value) : untimed(withoutSkipped(value));
  const taken = outcome.operations.filter(({ answer }) => answer!.refusal === null);
  let furthest = -1;
  let against = "";
  const note = (depth: number, order: readonly Operation[], expected: JsonValue, actual: JsonValue): void => {
    if (depth <= furthest) return;
    furthest = depth;
    against = `${order.map(({ step }) => commandIdOf(step)).join(", ")}: ${JSON.stringify(firstValueDisagreement(expected, actual, "kernel against host"))}`;
  };
  const search = (operations: readonly Operation[], before: (left: Operation, right: Operation) => boolean): readonly Operation[] | null => {
    const extend = (order: readonly Operation[], rest: readonly Operation[]): readonly Operation[] | null => {
      if (rest.length === 0) {
        const [expected, actual] = [form(asTold(kernel.result(order).processStates, outcome.states)), form(outcome.states)];
        if (firstValueDisagreement(expected, actual, "states") === null) return order;
        note(order.length + 1, order, expected, actual);
        return null;
      }
      for (const next of rest) {
        if (rest.some((other) => other !== next && before(other, next))) continue;
        const longer = [...order, next];
        const [expected, actual] = [form(kernel.answerOrError(longer)), form(next.answer!.value)];
        if (firstValueDisagreement(expected, actual, "answer") !== null) {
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
  // A population command, or an input whose thrown Signals went on after its answer.
  const fans = outcome.operations.filter((operation) => operation.step["kind"] !== "deploy" && (!isInstance(operation) || operation.ended > operation.answered));
  const under = (allowed: readonly Operation[]) => search(taken, (left, right) => precedes(left, right) && !underOneFanOut(allowed, left, right));
  const mixed = under(fans.filter(({ answer }) => !skips(answer!.value)));
  if (mixed !== null) return { verdict: Verdict.MixedInstants, why: told(mixed) };
  const reached = taken.filter((operation) => operation.answer!.gone !== true || !taken.some((other) => other !== operation && isInstance(other) && overlap(other, operation)));
  const gone = under(fans) ?? (reached.length === taken.length ? null : search(reached, precedes));
  return gone === null ? { verdict: Verdict.Unexplained, why: against } : { verdict: Verdict.ReceiverGone, why: told(gone) };
}
