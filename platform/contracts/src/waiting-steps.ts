import type { DeepReadonly } from "@bpmn-lean/contract-types";

import { decodeCanonicalUtcInstant } from "./canonical-instant.js";
import {
  compareStrings,
  readOwn,
  requireExactKeys,
  requireNonemptyString,
  requireNonnegativeSafeInteger,
  requireObject,
} from "./decoder-primitives.js";
import { decodeStepOccurrence } from "./held-steps.js";
import type { PublicHeldStepId } from "./held-steps.js";
import { decodeListEntry } from "./later-action-mark.js";
import type { LaterActionMark } from "./later-action-mark.js";
import { decodePublicProcessInstanceIdentity } from "./process-instance-identity-decoder.js";
import type { PublicProcessInstanceIdentity } from "./process-instances.js";
import { decodePublicApiErrorResponse } from "./definition-decoders.js";
import { PublicApiErrorCode, type PublicApiErrorResponse } from "./definitions.js";
import { UndecodableValueError } from "./undecodable-value-error.js";

/** A run of a step as the engine names it; of a step of a called Process, the instance is the called one. */
type StepOccurrence = PublicHeldStepId["occurrence"];

/** Why a due step of an instance waits. */
export const WaitingCause = {
  /** The instance has done nearly as much as the engine lets it do while a step of it has not finished. */
  Calls: "calls",
  /** The instance has nearly as many Timers and automatic steps open as the engine lets it have, and another is to end first. */
  FreePlace: "freePlace",
  /** A Timer waits behind another that is due before it. */
  EarlierDates: "earlierDates",
  /** The Signals that the instance sent earlier are delivered first. */
  EarlierSignals: "earlierSignals",
} as const;
export type WaitingCause = typeof WaitingCause[keyof typeof WaitingCause];

/** A step that is due and has not run yet; `dueAt` is when it was due, and `follows` the Timer step it waits behind, due at `followsDueAt`. */
export type WaitingStep = DeepReadonly<
  & { occurrence: StepOccurrence; dueAt: string }
  & (
    | { cause: typeof WaitingCause.Calls }
    | { cause: typeof WaitingCause.FreePlace; follows: StepOccurrence; followsDueAt: string }
    | { cause: typeof WaitingCause.EarlierDates; follows: StepOccurrence }
    | { cause: typeof WaitingCause.EarlierSignals }
  )
>;

/**
 * What an instance's engine told of its steps that are due and wait, as its engine observation and its stored image carry it.
 * `steps` are the ones due first, at most `waitingStepsTold`, the one due first first, and `moreSteps` counts the others.
 * `awaitedCalls` are runs of steps that have not finished, at most `awaitedCallsTold`, at least one where a step of `steps` waits
 * for calls, and `moreAwaitedCalls` counts the others: what waits for them goes on once all of them have finished.
 */
export type WaitingStepsReading = DeepReadonly<{
  steps: [WaitingStep, ...WaitingStep[]];
  moreSteps: number;
  awaitedCalls: StepOccurrence[];
  moreAwaitedCalls: number;
}>;

/** Stands for the waiting steps of an instance where what was told or stored of them cannot be read. */
export const waitingStepsNotKnown = "notKnown" as const;

/** What is known of the waiting steps of an instance that has some, or may have. */
export type InstanceWaitingSteps = WaitingStepsReading | typeof waitingStepsNotKnown;

export type PublicAwaitedStep = DeepReadonly<{ occurrence: StepOccurrence; stepName?: string }>;

/**
 * Why one step waits, as a page tells it: for `calls` the first of the steps that have not finished, each once, where
 * `moreAwaitedCalls` counts the runs beyond one of each step named; for `freePlace` and `earlierDates` the step that it follows.
 */
export type PublicWaitingCause = DeepReadonly<
  | { cause: typeof WaitingCause.Calls; awaitedSteps: [PublicAwaitedStep, ...PublicAwaitedStep[]]; moreAwaitedCalls: number }
  | { cause: typeof WaitingCause.FreePlace; follows: PublicAwaitedStep; followsDueAt: string }
  | { cause: typeof WaitingCause.EarlierDates; follows: PublicAwaitedStep }
  | { cause: typeof WaitingCause.EarlierSignals }
>;

/**
 * What the list of incidents tells of one instance with waiting steps: the step that was due first, how many others wait, and why
 * that one waits.
 */
export type PublicWaitingInstance = DeepReadonly<{ hostingInstance: PublicProcessInstanceIdentity; occurrence: StepOccurrence; dueAt: string; moreSteps: number }>
  & PublicWaitingCause & LaterActionMark & Readonly<{ stepName?: string }>;

/**
 * What the page of one instance is told of its waiting steps: the engine's answer when it was asked, at `readAt`, which is `null`
 * where the instance was not read yet, so that nothing is known of them.
 */
export type PublicInstanceWaitingSteps = DeepReadonly<{ readAt: string | null; waitingSteps: InstanceWaitingSteps | null }>;

export const InstanceWaitingStepsApiErrorCodes = [
  PublicApiErrorCode.InvalidRequest,
  PublicApiErrorCode.MethodNotAllowed,
  PublicApiErrorCode.Forbidden,
  PublicApiErrorCode.NotFound,
  PublicApiErrorCode.InternalFailure,
] as const;

export function decodePublicInstanceWaitingSteps(value: unknown, label = "instance waiting steps"): PublicInstanceWaitingSteps {
  requireObject(value, label);
  requireExactKeys(value, label, ["readAt", "waitingSteps"]);
  const readAt = readOwn(value, "readAt");
  const told = readOwn(value, "waitingSteps");
  if (readAt === null && told !== null) throw new UndecodableValueError(`${label}.waitingSteps must be null where nothing was read`);
  return {
    readAt: readAt === null ? null : decodeCanonicalUtcInstant(readAt, `${label}.readAt`),
    waitingSteps: told === null || told === waitingStepsNotKnown ? told : decodeWaitingStepsReading(told, `${label}.waitingSteps`),
  };
}

export function decodeInstanceWaitingStepsApiResponse(value: unknown): PublicInstanceWaitingSteps | PublicApiErrorResponse<typeof InstanceWaitingStepsApiErrorCodes[number]> {
  return value !== null && typeof value === "object" && Object.hasOwn(value, "error")
    ? decodePublicApiErrorResponse(value, InstanceWaitingStepsApiErrorCodes)
    : decodePublicInstanceWaitingSteps(value);
}

/**
 * The waiting steps of all open instances, an entry for each, that of the step due first first. `notKnown` names the instances of
 * which they cannot be told. Each list holds at most `waitingInstancesShown`, and the count beside it the others.
 */
export type PublicWaitingSteps = DeepReadonly<{
  instances: PublicWaitingInstance[];
  moreInstances: number;
  notKnown: PublicProcessInstanceIdentity[];
  moreNotKnown: number;
}>;

export const waitingInstancesShown = 64;
export const awaitedStepsNamed = 3;
export const awaitedCallsTold = 64;
export const waitingStepsTold = 64;

export function decodeWaitingStepsReading(value: unknown, label = "waiting steps"): WaitingStepsReading {
  requireObject(value, label);
  requireExactKeys(value, label, ["awaitedCalls", "moreAwaitedCalls", "moreSteps", "steps"]);
  const steps = decodeNonempty(readOwn(value, "steps"), `${label}.steps`, decodeWaitingStep);
  if (steps.length > waitingStepsTold) throw new UndecodableValueError(`${label}.steps must have at most ${waitingStepsTold} entries`);
  // Canonical instants compare as text in the order of time.
  if (steps.some((step, index) => index > 0 && steps[index - 1]!.dueAt > step.dueAt)) throw new UndecodableValueError(`${label}.steps must be in the order of their dates`);
  const awaitedCalls = decodeArray(readOwn(value, "awaitedCalls"), `${label}.awaitedCalls`, decodeStepOccurrence);
  if (awaitedCalls.length > awaitedCallsTold) throw new UndecodableValueError(`${label}.awaitedCalls must have at most ${awaitedCallsTold} entries`);
  const moreAwaitedCalls = requireNonnegativeSafeInteger(readOwn(value, "moreAwaitedCalls"), `${label}.moreAwaitedCalls`);
  if (awaitedCalls.length === 0 && (moreAwaitedCalls > 0 || steps.some(({ cause }) => cause === WaitingCause.Calls))) {
    throw new UndecodableValueError(`${label}.awaitedCalls must name a call that is waited for`);
  }
  return { steps, moreSteps: requireNonnegativeSafeInteger(readOwn(value, "moreSteps"), `${label}.moreSteps`), awaitedCalls, moreAwaitedCalls };
}

function decodeWaitingCause(value: object, label: string): WaitingCause {
  const told = readOwn(value, "cause");
  const cause = Object.values(WaitingCause).find((known) => known === told);
  if (cause === undefined) throw new UndecodableValueError(`${label}.cause is no cause of waiting`);
  return cause;
}

/** The waiting steps of all open instances as one list, `null` where no instance has or may have one. */
export function publicWaitingSteps(
  readings: readonly (LaterActionMark & Readonly<{ hostingInstance: PublicProcessInstanceIdentity; reading: InstanceWaitingSteps | undefined }>)[],
): PublicWaitingSteps | null {
  const instances: PublicWaitingInstance[] = [];
  const notKnown: PublicProcessInstanceIdentity[] = [];
  for (const { hostingInstance, reading, mayBeOver } of readings) {
    if (reading === undefined) continue;
    if (reading === waitingStepsNotKnown) {
      notKnown.push(structuredClone(hostingInstance));
      continue;
    }
    const { steps: [first], steps, moreSteps } = reading;
    const why = publicWaitingCause(first, reading);
    // No decoded reading is without the call that its step waits for.
    if (why === undefined) {
      notKnown.push(structuredClone(hostingInstance));
      continue;
    }
    instances.push({
      ...why,
      hostingInstance: structuredClone(hostingInstance),
      occurrence: first.occurrence,
      dueAt: first.dueAt,
      moreSteps: steps.length - 1 + moreSteps,
      ...(mayBeOver === undefined ? {} : { mayBeOver }),
    });
  }
  if (instances.length === 0 && notKnown.length === 0) return null;
  return {
    instances: instances.sort(compareWaitingInstances).slice(0, waitingInstancesShown),
    moreInstances: Math.max(0, instances.length - waitingInstancesShown),
    notKnown: notKnown.sort(compareInstances).slice(0, waitingInstancesShown),
    moreNotKnown: Math.max(0, notKnown.length - waitingInstancesShown),
  };
}

/** Why `step` of `reading` waits; `undefined` where the reading names no call that it could wait for. */
export function publicWaitingCause(step: WaitingStep, { awaitedCalls, moreAwaitedCalls }: WaitingStepsReading): PublicWaitingCause | undefined {
  switch (step.cause) {
    case WaitingCause.Calls: {
      const [call, ...calls] = awaitedCalls;
      if (call === undefined) return undefined;
      const [awaited, ...others] = eachStepOnce([call, ...calls]);
      const named = others.slice(0, awaitedStepsNamed - 1).map((occurrence) => ({ occurrence }));
      return { cause: step.cause, awaitedSteps: [{ occurrence: awaited }, ...named], moreAwaitedCalls: awaitedCalls.length + moreAwaitedCalls - 1 - named.length };
    }
    case WaitingCause.FreePlace:
      return { cause: step.cause, follows: { occurrence: step.follows }, followsDueAt: step.followsDueAt };
    case WaitingCause.EarlierDates:
      return { cause: step.cause, follows: { occurrence: step.follows } };
    case WaitingCause.EarlierSignals:
      return { cause: step.cause };
  }
}

/** Decodes a snapshot's waiting steps, which the snapshot carries only when it has an instance to tell of. */
export function decodePublicWaitingSteps(value: unknown, label: string): PublicWaitingSteps {
  requireObject(value, label);
  requireExactKeys(value, label, ["instances", "moreInstances", "moreNotKnown", "notKnown"]);
  const instances = decodeShown(readOwn(value, "instances"), `${label}.instances`, (item, own) => decodeListEntry(item, own, decodePublicWaitingInstance), compareWaitingInstances);
  const notKnown = decodeShown(readOwn(value, "notKnown"), `${label}.notKnown`, decodePublicProcessInstanceIdentity, compareInstances);
  if (instances.length === 0 && notKnown.length === 0) throw new UndecodableValueError(`${label} must not be empty`);
  return {
    instances,
    moreInstances: requireNonnegativeSafeInteger(readOwn(value, "moreInstances"), `${label}.moreInstances`),
    notKnown,
    moreNotKnown: requireNonnegativeSafeInteger(readOwn(value, "moreNotKnown"), `${label}.moreNotKnown`),
  };
}

function decodeShown<Item>(value: unknown, label: string, decode: (item: unknown, label: string) => Item, compare: (left: Item, right: Item) => number): Item[] {
  if (!Array.isArray(value)) throw new UndecodableValueError(`${label} must be an array`);
  if (value.length > waitingInstancesShown) throw new UndecodableValueError(`${label} must have at most ${waitingInstancesShown} entries`);
  const items = Array.from(value, (item: unknown, index) => decode(item, `${label}[${index}]`));
  if (items.some((item, index) => index > 0 && compare(items[index - 1]!, item) >= 0)) {
    throw new UndecodableValueError(`${label} must be in canonical strict order`);
  }
  return items;
}

function eachStepOnce([first, ...rest]: readonly [StepOccurrence, ...StepOccurrence[]]): [StepOccurrence, ...StepOccurrence[]] {
  const step = ({ processInstanceId, elementId }: StepOccurrence): string => JSON.stringify([processInstanceId, elementId]);
  const [, ...others] = new Map([first, ...rest].map((call) => [step(call), call])).values();
  return [first, ...others];
}

function compareInstances(left: PublicProcessInstanceIdentity, right: PublicProcessInstanceIdentity): number {
  return compareStrings(left.processInstanceId, right.processInstanceId);
}

// Canonical instants compare as text in the order of time.
function compareWaitingInstances(left: PublicWaitingInstance, right: PublicWaitingInstance): number {
  return compareStrings(left.dueAt, right.dueAt) || compareInstances(left.hostingInstance, right.hostingInstance);
}

function decodeArray<Item>(value: unknown, label: string, decode: (item: unknown, label: string) => Item): Item[] {
  if (!Array.isArray(value)) throw new UndecodableValueError(`${label} must be an array`);
  return Array.from(value, (item: unknown, index) => decode(item, `${label}[${index}]`));
}

function decodeNonempty<Item>(value: unknown, label: string, decode: (item: unknown, label: string) => Item): [Item, ...Item[]] {
  const [first, ...rest] = decodeArray(value, label, decode);
  if (first === undefined) throw new UndecodableValueError(`${label} must not be empty`);
  return [first, ...rest];
}

function decodeWaitingStep(value: unknown, label: string): WaitingStep {
  requireObject(value, label);
  const cause = decodeWaitingCause(value, label);
  const told = (keys: readonly string[]) => {
    requireExactKeys(value, label, ["cause", "dueAt", "occurrence", ...keys]);
    return { occurrence: decodeStepOccurrence(readOwn(value, "occurrence"), `${label}.occurrence`), dueAt: decodeCanonicalUtcInstant(readOwn(value, "dueAt"), `${label}.dueAt`) };
  };
  switch (cause) {
    case WaitingCause.FreePlace:
      return { ...told(["follows", "followsDueAt"]), cause, follows: decodeStepOccurrence(readOwn(value, "follows"), `${label}.follows`),
        followsDueAt: decodeCanonicalUtcInstant(readOwn(value, "followsDueAt"), `${label}.followsDueAt`) };
    case WaitingCause.EarlierDates:
      return { ...told(["follows"]), cause, follows: decodeStepOccurrence(readOwn(value, "follows"), `${label}.follows`) };
    case WaitingCause.Calls:
    case WaitingCause.EarlierSignals:
      return { ...told([]), cause };
  }
}

function decodePublicWaitingInstance(value: unknown, label: string): PublicWaitingInstance {
  requireObject(value, label);
  const cause = decodeWaitingCause(value, label);
  const told = (keys: readonly string[]) => {
    requireExactKeys(value, label, ["cause", "dueAt", "hostingInstance", "moreSteps", "occurrence", ...keys, ...nameKey(value)]);
    return {
      hostingInstance: decodePublicProcessInstanceIdentity(readOwn(value, "hostingInstance"), `${label}.hostingInstance`),
      occurrence: decodeStepOccurrence(readOwn(value, "occurrence"), `${label}.occurrence`),
      dueAt: decodeCanonicalUtcInstant(readOwn(value, "dueAt"), `${label}.dueAt`),
      moreSteps: requireNonnegativeSafeInteger(readOwn(value, "moreSteps"), `${label}.moreSteps`),
      ...decodeStepName(value, label),
    };
  };
  switch (cause) {
    case WaitingCause.Calls: {
      const common = told(["awaitedSteps", "moreAwaitedCalls"]);
      const awaitedSteps = decodeNonempty(readOwn(value, "awaitedSteps"), `${label}.awaitedSteps`, decodeAwaitedStep);
      if (awaitedSteps.length > awaitedStepsNamed) throw new UndecodableValueError(`${label}.awaitedSteps must have at most ${awaitedStepsNamed} entries`);
      return { cause, ...common, awaitedSteps, moreAwaitedCalls: requireNonnegativeSafeInteger(readOwn(value, "moreAwaitedCalls"), `${label}.moreAwaitedCalls`) };
    }
    case WaitingCause.FreePlace:
      return { cause, ...told(["follows", "followsDueAt"]), follows: decodeAwaitedStep(readOwn(value, "follows"), `${label}.follows`),
        followsDueAt: decodeCanonicalUtcInstant(readOwn(value, "followsDueAt"), `${label}.followsDueAt`) };
    case WaitingCause.EarlierDates:
      return { cause, ...told(["follows"]), follows: decodeAwaitedStep(readOwn(value, "follows"), `${label}.follows`) };
    case WaitingCause.EarlierSignals:
      return { cause, ...told([]) };
  }
}

function decodeAwaitedStep(value: unknown, label: string): PublicAwaitedStep {
  requireObject(value, label);
  requireExactKeys(value, label, ["occurrence", ...nameKey(value)]);
  return { occurrence: decodeStepOccurrence(readOwn(value, "occurrence"), `${label}.occurrence`), ...decodeStepName(value, label) };
}

const nameKey = (value: object): readonly string[] => Object.hasOwn(value, "stepName") ? ["stepName"] : [];

function decodeStepName(value: object, label: string): Readonly<{ stepName?: string }> {
  return Object.hasOwn(value, "stepName") ? { stepName: requireNonemptyString(readOwn(value, "stepName"), `${label}.stepName`) } : {};
}
