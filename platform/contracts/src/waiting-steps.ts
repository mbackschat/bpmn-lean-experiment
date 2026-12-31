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
import { UndecodableValueError } from "./undecodable-value-error.js";

/** A run of a step as the engine names it; of a step of a called Process, the instance is the called one. */
type StepOccurrence = PublicHeldStepId["occurrence"];

/** A step that is due and has not run yet; `dueAt` is when it was due. */
export type WaitingStep = DeepReadonly<{ occurrence: StepOccurrence; dueAt: string }>;

/**
 * What an instance's engine told of its steps that are due and wait, since the instance has done nearly as much as the engine lets
 * it do while a step of it has not finished, as its engine observation and its stored image carry it. `first` is the one due first
 * and `moreSteps` counts the others. `awaitedCalls` are runs of steps that have not finished, at most `awaitedCallsTold`, and
 * `moreAwaitedCalls` counts the others: the waiting steps go on once all of them have finished.
 */
export type WaitingStepsReading = DeepReadonly<{
  first: WaitingStep;
  moreSteps: number;
  awaitedCalls: [StepOccurrence, ...StepOccurrence[]];
  moreAwaitedCalls: number;
}>;

/** Stands for the waiting steps of an instance where what was told or stored of them cannot be read. */
export const waitingStepsNotKnown = "notKnown" as const;

/** What is known of the waiting steps of an instance that has some, or may have. */
export type InstanceWaitingSteps = WaitingStepsReading | typeof waitingStepsNotKnown;

export type PublicAwaitedStep = DeepReadonly<{ occurrence: StepOccurrence; stepName?: string }>;

/**
 * What the list of incidents tells of one instance with waiting steps: the step that was due first, how many others wait, and the
 * first of the steps that have not finished, each once. `moreAwaitedCalls` counts the runs that have not finished beyond one of
 * each step named.
 */
export type PublicWaitingInstance = DeepReadonly<{
  hostingInstance: PublicProcessInstanceIdentity;
  occurrence: StepOccurrence;
  dueAt: string;
  moreSteps: number;
  awaitedSteps: [PublicAwaitedStep, ...PublicAwaitedStep[]];
  moreAwaitedCalls: number;
}> & LaterActionMark & Readonly<{ stepName?: string }>;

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

export function decodeWaitingStepsReading(value: unknown, label = "waiting steps"): WaitingStepsReading {
  requireObject(value, label);
  requireExactKeys(value, label, ["awaitedCalls", "first", "moreAwaitedCalls", "moreSteps"]);
  const awaitedCalls = decodeNonempty(readOwn(value, "awaitedCalls"), `${label}.awaitedCalls`, decodeStepOccurrence);
  if (awaitedCalls.length > awaitedCallsTold) throw new UndecodableValueError(`${label}.awaitedCalls must have at most ${awaitedCallsTold} entries`);
  return {
    first: decodeWaitingStep(readOwn(value, "first"), `${label}.first`),
    moreSteps: requireNonnegativeSafeInteger(readOwn(value, "moreSteps"), `${label}.moreSteps`),
    awaitedCalls,
    moreAwaitedCalls: requireNonnegativeSafeInteger(readOwn(value, "moreAwaitedCalls"), `${label}.moreAwaitedCalls`),
  };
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
    const { first: { occurrence, dueAt }, moreSteps, awaitedCalls, moreAwaitedCalls } = reading;
    const [step, ...steps] = eachStepOnce(awaitedCalls);
    const awaitedSteps: PublicWaitingInstance["awaitedSteps"] = [{ occurrence: step }, ...steps.slice(0, awaitedStepsNamed - 1).map((other) => ({ occurrence: other }))];
    instances.push({
      hostingInstance: structuredClone(hostingInstance),
      occurrence,
      dueAt,
      moreSteps,
      awaitedSteps,
      moreAwaitedCalls: awaitedCalls.length + moreAwaitedCalls - awaitedSteps.length,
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

function eachStepOnce([first, ...rest]: WaitingStepsReading["awaitedCalls"]): [StepOccurrence, ...StepOccurrence[]] {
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

function decodeNonempty<Item>(value: unknown, label: string, decode: (item: unknown, label: string) => Item): [Item, ...Item[]] {
  if (!Array.isArray(value)) throw new UndecodableValueError(`${label} must be an array`);
  const [first, ...rest] = Array.from(value, (item: unknown, index) => decode(item, `${label}[${index}]`));
  if (first === undefined) throw new UndecodableValueError(`${label} must not be empty`);
  return [first, ...rest];
}

function decodeWaitingStep(value: unknown, label: string): WaitingStep {
  requireObject(value, label);
  requireExactKeys(value, label, ["dueAt", "occurrence"]);
  return {
    occurrence: decodeStepOccurrence(readOwn(value, "occurrence"), `${label}.occurrence`),
    dueAt: decodeCanonicalUtcInstant(readOwn(value, "dueAt"), `${label}.dueAt`),
  };
}

function decodePublicWaitingInstance(value: unknown, label: string): PublicWaitingInstance {
  requireObject(value, label);
  requireExactKeys(value, label, ["awaitedSteps", "dueAt", "hostingInstance", "moreAwaitedCalls", "moreSteps", "occurrence", ...nameKey(value)]);
  const awaitedSteps = decodeNonempty(readOwn(value, "awaitedSteps"), `${label}.awaitedSteps`, decodeAwaitedStep);
  if (awaitedSteps.length > awaitedStepsNamed) throw new UndecodableValueError(`${label}.awaitedSteps must have at most ${awaitedStepsNamed} entries`);
  return {
    hostingInstance: decodePublicProcessInstanceIdentity(readOwn(value, "hostingInstance"), `${label}.hostingInstance`),
    occurrence: decodeStepOccurrence(readOwn(value, "occurrence"), `${label}.occurrence`),
    dueAt: decodeCanonicalUtcInstant(readOwn(value, "dueAt"), `${label}.dueAt`),
    moreSteps: requireNonnegativeSafeInteger(readOwn(value, "moreSteps"), `${label}.moreSteps`),
    awaitedSteps,
    moreAwaitedCalls: requireNonnegativeSafeInteger(readOwn(value, "moreAwaitedCalls"), `${label}.moreAwaitedCalls`),
    ...decodeStepName(value, label),
  };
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
