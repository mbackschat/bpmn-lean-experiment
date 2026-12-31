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
 * The steps of one instance that are due and wait, since the instance has done nearly as much as the engine lets it do while a call
 * has not ended, as its engine observation and its stored image carry them. `awaitedCalls` are the steps whose calls have not
 * ended: the waiting steps go on once all of them have. `moreSteps` counts the waiting steps that `steps` does not list.
 */
export type WaitingStepsReading = DeepReadonly<{
  awaitedCalls: [StepOccurrence, ...StepOccurrence[]];
  steps: [WaitingStep, ...WaitingStep[]];
  moreSteps: number;
}>;

export type PublicAwaitedStep = DeepReadonly<{ occurrence: StepOccurrence; stepName?: string }>;

/**
 * One waiting step in the list of incidents. `awaitedSteps` names the first of the steps whose calls have not ended, each once
 * however often it was called, and `moreAwaitedSteps` counts the others. `severalCalls` is present exactly when more than one call
 * has not ended.
 */
export type PublicWaitingStep = DeepReadonly<{
  hostingInstance: PublicProcessInstanceIdentity;
  occurrence: StepOccurrence;
  dueAt: string;
  awaitedSteps: [PublicAwaitedStep, ...PublicAwaitedStep[]];
  moreAwaitedSteps: number;
  severalCalls?: true;
}> & LaterActionMark & Readonly<{ stepName?: string }>;

/** The waiting steps of all open instances, the one due first first, at most `waitingStepsShown`; `moreSteps` counts the others. */
export type PublicWaitingSteps = DeepReadonly<{ steps: [PublicWaitingStep, ...PublicWaitingStep[]]; moreSteps: number }>;

export const waitingStepsShown = 64;
export const awaitedStepsNamed = 3;

export function decodeWaitingStepsReading(value: unknown, label = "waiting steps"): WaitingStepsReading {
  requireObject(value, label);
  requireExactKeys(value, label, ["awaitedCalls", "moreSteps", "steps"]);
  const awaitedCalls = decodeNonempty(readOwn(value, "awaitedCalls"), `${label}.awaitedCalls`, decodeStepOccurrence);
  const steps = decodeNonempty(readOwn(value, "steps"), `${label}.steps`, decodeWaitingStep);
  // The list of all instances may name no step twice, so one instance that does is refused alone.
  if (new Set(steps.map(({ occurrence }) => JSON.stringify(occurrence))).size !== steps.length) {
    throw new UndecodableValueError(`${label}.steps must name each step once`);
  }
  return {
    awaitedCalls,
    steps,
    moreSteps: requireNonnegativeSafeInteger(readOwn(value, "moreSteps"), `${label}.moreSteps`),
  };
}

/** The readings of all open instances as one list, `null` where no step waits. */
export function publicWaitingSteps(
  readings: readonly (LaterActionMark & Readonly<{ hostingInstance: PublicProcessInstanceIdentity; reading: WaitingStepsReading | undefined }>)[],
): PublicWaitingSteps | null {
  let unlisted = 0;
  const all: PublicWaitingStep[] = [];
  for (const { hostingInstance, reading, mayBeOver } of readings) {
    if (reading === undefined) continue;
    unlisted += reading.moreSteps;
    const [first, ...others] = eachStepOnce(reading.awaitedCalls);
    for (const { occurrence, dueAt } of reading.steps) {
      all.push({
        hostingInstance: structuredClone(hostingInstance),
        occurrence,
        dueAt,
        awaitedSteps: [{ occurrence: first }, ...others.slice(0, awaitedStepsNamed - 1).map((other) => ({ occurrence: other }))],
        moreAwaitedSteps: Math.max(0, others.length + 1 - awaitedStepsNamed),
        ...(reading.awaitedCalls.length > 1 ? { severalCalls: true as const } : {}),
        ...(mayBeOver === undefined ? {} : { mayBeOver }),
      });
    }
  }
  const [first, ...rest] = all.sort(compareWaitingSteps).slice(0, waitingStepsShown);
  return first === undefined ? null : { steps: [first, ...rest], moreSteps: unlisted + all.length - rest.length - 1 };
}

/** Decodes a snapshot's waiting steps, which the snapshot carries only when it has some. */
export function decodePublicWaitingSteps(value: unknown, label: string): PublicWaitingSteps {
  requireObject(value, label);
  requireExactKeys(value, label, ["moreSteps", "steps"]);
  const steps = decodeNonempty(readOwn(value, "steps"), `${label}.steps`, (item, own) => decodeListEntry(item, own, decodePublicWaitingStep));
  if (steps.length > waitingStepsShown) throw new UndecodableValueError(`${label}.steps must have at most ${waitingStepsShown} entries`);
  if (steps.some((step, index) => index > 0 && compareWaitingSteps(steps[index - 1]!, step) >= 0)) {
    throw new UndecodableValueError(`${label}.steps must begin with the step that was due first, in canonical strict order`);
  }
  return { steps, moreSteps: requireNonnegativeSafeInteger(readOwn(value, "moreSteps"), `${label}.moreSteps`) };
}

function eachStepOnce([first, ...rest]: WaitingStepsReading["awaitedCalls"]): [StepOccurrence, ...StepOccurrence[]] {
  const step = ({ processInstanceId, elementId }: StepOccurrence): string => JSON.stringify([processInstanceId, elementId]);
  const [, ...others] = new Map([first, ...rest].map((call) => [step(call), call])).values();
  return [first, ...others];
}

// Canonical instants compare as text in the order of time.
function compareWaitingSteps(left: PublicWaitingStep, right: PublicWaitingStep): number {
  return compareStrings(left.dueAt, right.dueAt) ||
    compareStrings(left.hostingInstance.processInstanceId, right.hostingInstance.processInstanceId) ||
    compareStrings(left.occurrence.processInstanceId, right.occurrence.processInstanceId) ||
    compareStrings(left.occurrence.elementId, right.occurrence.elementId) ||
    left.occurrence.activation - right.occurrence.activation ||
    compareStrings(left.occurrence.role ?? "", right.occurrence.role ?? "");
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

function decodePublicWaitingStep(value: unknown, label: string): PublicWaitingStep {
  requireObject(value, label);
  const hasSeveral = Object.hasOwn(value, "severalCalls");
  requireExactKeys(value, label, ["awaitedSteps", "dueAt", "hostingInstance", "moreAwaitedSteps", "occurrence", ...(hasSeveral ? ["severalCalls"] : []), ...nameKey(value)]);
  if (hasSeveral && readOwn(value, "severalCalls") !== true) throw new UndecodableValueError(`${label}.severalCalls must be true where it is present`);
  return {
    hostingInstance: decodePublicProcessInstanceIdentity(readOwn(value, "hostingInstance"), `${label}.hostingInstance`),
    occurrence: decodeStepOccurrence(readOwn(value, "occurrence"), `${label}.occurrence`),
    dueAt: decodeCanonicalUtcInstant(readOwn(value, "dueAt"), `${label}.dueAt`),
    awaitedSteps: decodeNonempty(readOwn(value, "awaitedSteps"), `${label}.awaitedSteps`, decodeAwaitedStep),
    moreAwaitedSteps: requireNonnegativeSafeInteger(readOwn(value, "moreAwaitedSteps"), `${label}.moreAwaitedSteps`),
    ...(hasSeveral ? { severalCalls: true as const } : {}),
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
