import type { DeepReadonly } from "@bpmn-lean/contract-types";

import {
  compareStrings,
  readOwn,
  requireExactKeys,
  requireNonemptyString,
  requireNonnegativeSafeInteger,
  requireNullableNonemptyString,
  requireObject,
  requirePositiveSafeInteger,
} from "./decoder-primitives.js";
import { decodeCanonicalUtcInstant } from "./canonical-instant.js";
import type { LaterActionMark } from "./later-action-mark.js";
import { decodePublicProcessInstanceIdentity } from "./process-instance-identity-decoder.js";
import type { PublicProcessInstanceIdentity } from "./process-instances.js";
import { requireBoolean } from "./work-task-snapshot-decoders.js";
import { UndecodableValueError } from "./undecodable-value-error.js";

/** What is missing. Only a handler can be `Unanswered` or `WorkerLost`, never a Script. */
export const UntakenStepReason = {
  /** No Worker took the step since it became due; an earlier run of it that failed or was held may have been taken. */
  NotTaken: "notTaken",
  /** An attempt ended without a result, as where its Worker died, and no Worker took the next one. */
  NextAttemptNotTaken: "nextAttemptNotTaken",
  /** Workers took a Script again and again, the last time without a process to evaluate it in. */
  NotBegun: "notBegun",
  /** Workers called the handler again and again, or for longer than an hour, and got no answer in time. */
  Unanswered: "unanswered",
  /** Workers called the handler again and again without a result, and the last one gave no sign of life any more: it ended or hangs. */
  WorkerLost: "workerLost",
} as const;

export type UntakenStepReason = typeof UntakenStepReason[keyof typeof UntakenStepReason];

/** Which Worker a step waits for: the one that serves this protocol and operation, or `null` for Scripts, which every Worker of the engine evaluates. */
export type UntakenStepHandler = DeepReadonly<{ protocol: string; operation: string }> | null;

/** A step of a model. `calledProcessId` is the called Process it belongs to, `null` for one of the hosting instance's own Process. */
export type UntakenElement = DeepReadonly<{ elementId: string; calledProcessId: string | null }>;

/** The steps of one instance that wait for one handler for one reason. */
export type UntakenSteps = DeepReadonly<{
  handler: UntakenStepHandler;
  reason: UntakenStepReason;
  /** At least so many: a step the engine has not handed out yet is not seen. */
  steps: number;
  /** Since when the one that waits longest does; for `NotBegun`, `Unanswered` and `WorkerLost` at the latest, since the engine cannot tell their beginning. */
  since: string;
  elements: [UntakenElement, ...UntakenElement[]];
  /** Whether only some of the open steps of `elements` wait so; which ones is not known. */
  among: boolean;
}>;

/** What one instance's reading told. Not `known` means that at least one step could not be judged, so what is told may lack some. */
export type UntakenStepsReading = DeepReadonly<{ known: boolean; untaken: UntakenSteps[] }>;

/** Where a step waits: in instances of this definition version, there in its own Process or in one it called; `among` as in `UntakenSteps`. */
export type PublicUntakenPlace = DeepReadonly<{ processId: string; version: number; calledProcessId: string | null; elementId: string; among: boolean }>;

/** What one handler's steps wait for over all open instances. Every count is a minimum. */
export type PublicUntakenHandler = DeepReadonly<{
  handler: UntakenStepHandler;
  reason: UntakenStepReason;
  steps: number;
  instances: number;
  since: string;
  /** The first of the steps by definition version, at most `untakenPlacesShown`; `morePlaces` counts the others. */
  places: [PublicUntakenPlace, ...PublicUntakenPlace[]];
  morePlaces: number;
  /** The instance whose step waits longest. */
  example: PublicProcessInstanceIdentity;
  /** Of how many of `instances` the steps may be over, as `LaterActionMark` says it of an entry; present exactly when there are any. */
  mayBeOverInstances?: number;
}>;

/**
 * The steps no Worker has taken. `handlers` begins with the longest wait and has at most `untakenHandlersShown` entries;
 * `moreHandlers` counts the others. `unknownInstances` counts the instances for which it is not known, or not in full.
 */
export type PublicUntakenSteps = DeepReadonly<{
  handlers: PublicUntakenHandler[];
  moreHandlers: number;
  unknownInstances: number;
}>;

export const untakenHandlersShown = 100;
export const untakenPlacesShown = 3;

/** Decodes the reading of one instance as its engine observation and its stored image carry it. */
export function decodeUntakenStepsReading(value: unknown, label = "untaken steps"): UntakenStepsReading {
  requireObject(value, label);
  requireExactKeys(value, label, ["known", "untaken"]);
  const untaken = readOwn(value, "untaken");
  if (!Array.isArray(untaken)) throw new UndecodableValueError(`${label}.untaken must be an array`);
  return {
    known: requireBoolean(readOwn(value, "known"), `${label}.known`),
    untaken: Array.from(untaken, (item: unknown, index) => decodeUntakenSteps(item, `${label}.untaken[${index}]`)),
  };
}

/** The readings of all open instances as one, `null` where every one is known and none has such a step. A missing reading is an unknown one. */
export function publicUntakenSteps(
  readings: readonly (LaterActionMark & Readonly<{ hostingInstance: PublicProcessInstanceIdentity; reading: UntakenStepsReading | null }>)[],
): PublicUntakenSteps | null {
  const lines = new Map<string, UntakenInstance[]>();
  let unknownInstances = 0;
  for (const { hostingInstance, reading, mayBeOver = false } of readings) {
    if (reading?.known !== true) unknownInstances += 1;
    for (const untaken of reading?.untaken ?? []) {
      const key = lineKey(untaken);
      const line = lines.get(key);
      if (line === undefined) lines.set(key, [{ hostingInstance, untaken, mayBeOver }]);
      else line.push({ hostingInstance, untaken, mayBeOver });
    }
  }
  const handlers = [...lines.values()].map(publicHandler).sort(compareHandlers);
  if (handlers.length === 0 && unknownInstances === 0) return null;
  return {
    handlers: handlers.slice(0, untakenHandlersShown),
    moreHandlers: Math.max(0, handlers.length - untakenHandlersShown),
    unknownInstances,
  };
}

/** Decodes a snapshot's untaken steps, which the snapshot carries only when it has some or does not know. */
export function decodePublicUntakenSteps(value: unknown, label: string): PublicUntakenSteps {
  requireObject(value, label);
  requireExactKeys(value, label, ["handlers", "moreHandlers", "unknownInstances"]);
  const items = readOwn(value, "handlers");
  if (!Array.isArray(items)) throw new UndecodableValueError(`${label}.handlers must be an array`);
  const handlers = Array.from(items, (item: unknown, index) => decodePublicHandler(item, `${label}.handlers[${index}]`));
  const moreHandlers = requireNonnegativeSafeInteger(readOwn(value, "moreHandlers"), `${label}.moreHandlers`);
  const unknownInstances = requireNonnegativeSafeInteger(readOwn(value, "unknownInstances"), `${label}.unknownInstances`);
  if (handlers.some((handler, index) => index > 0 && compareHandlers(handlers[index - 1]!, handler) >= 0)) {
    throw new UndecodableValueError(`${label}.handlers must begin with the longest wait, in canonical strict order`);
  }
  if (handlers.length > untakenHandlersShown || (moreHandlers > 0 && handlers.length < untakenHandlersShown)) {
    throw new UndecodableValueError(`${label}.handlers must name the first ${untakenHandlersShown} handlers`);
  }
  if (handlers.length === 0 && unknownInstances === 0) throw new UndecodableValueError(`${label} must not be empty`);
  return { handlers, moreHandlers, unknownInstances };
}

/** What one instance adds to a line. */
type UntakenInstance = Readonly<{ hostingInstance: PublicProcessInstanceIdentity; untaken: UntakenSteps; mayBeOver: boolean }>;

function publicHandler(line: readonly UntakenInstance[]): PublicUntakenHandler {
  const places = new Map<string, PublicUntakenPlace>();
  for (const { hostingInstance: { definition: { processId, version } }, untaken: { elements, among } } of line) {
    for (const { elementId, calledProcessId } of elements) {
      const key = JSON.stringify([processId, version, calledProcessId, elementId]);
      // One instance that is sure of the step is enough.
      places.set(key, { processId, version, calledProcessId, elementId, among: among && places.get(key)?.among !== false });
    }
  }
  const [longest] = line.toSorted((left, right) => compareStrings(left.untaken.since, right.untaken.since) ||
    compareStrings(left.hostingInstance.processInstanceId, right.hostingInstance.processInstanceId));
  const [first, ...rest] = [...places.values()].sort(comparePlaces);
  if (longest === undefined || first === undefined) throw new TypeError("a line of untaken steps names no step");
  const { handler, reason, since } = longest.untaken;
  const mayBeOverInstances = line.filter(({ mayBeOver }) => mayBeOver).length;
  return {
    handler,
    reason,
    steps: line.reduce((sum, { untaken: { steps } }) => sum + steps, 0),
    instances: line.length,
    since,
    places: [first, ...rest.slice(0, untakenPlacesShown - 1)],
    morePlaces: Math.max(0, places.size - untakenPlacesShown),
    example: structuredClone(longest.hostingInstance),
    ...(mayBeOverInstances === 0 ? {} : { mayBeOverInstances }),
  };
}

function lineKey({ handler, reason }: Pick<UntakenSteps, "handler" | "reason">): string {
  return JSON.stringify([handler === null ? null : [handler.protocol, handler.operation], reason]);
}

// Canonical instants compare as text in the order of time.
function compareHandlers(left: PublicUntakenHandler, right: PublicUntakenHandler): number {
  return compareStrings(left.since, right.since) || compareStrings(lineKey(left), lineKey(right));
}

function comparePlaces(left: PublicUntakenPlace, right: PublicUntakenPlace): number {
  return compareStrings(left.processId, right.processId) || left.version - right.version ||
    compareStrings(left.calledProcessId ?? "", right.calledProcessId ?? "") || compareStrings(left.elementId, right.elementId);
}

function decodeUntakenSteps(value: unknown, label: string): UntakenSteps {
  requireObject(value, label);
  requireExactKeys(value, label, ["among", "elements", "handler", "reason", "since", "steps"]);
  const items = readOwn(value, "elements");
  if (!Array.isArray(items)) throw new UndecodableValueError(`${label}.elements must be an array`);
  const [first, ...rest] = Array.from(items, (item: unknown, index) => decodeElement(item, `${label}.elements[${index}]`));
  if (first === undefined || new Set([first, ...rest].map((element) => JSON.stringify(element))).size !== items.length) {
    throw new UndecodableValueError(`${label}.elements must name each step once`);
  }
  return {
    ...decodeHandlerAndReason(value, label),
    steps: requirePositiveSafeInteger(readOwn(value, "steps"), `${label}.steps`),
    since: decodeCanonicalUtcInstant(readOwn(value, "since"), `${label}.since`),
    elements: [first, ...rest],
    among: requireBoolean(readOwn(value, "among"), `${label}.among`),
  };
}

function decodePublicHandler(value: unknown, label: string): PublicUntakenHandler {
  requireObject(value, label);
  const isMarked = Object.hasOwn(value, "mayBeOverInstances");
  requireExactKeys(value, label, ["example", "handler", "instances", ...(isMarked ? ["mayBeOverInstances"] : []), "morePlaces", "places", "reason", "since", "steps"]);
  const items = readOwn(value, "places");
  if (!Array.isArray(items)) throw new UndecodableValueError(`${label}.places must be an array`);
  const [first, ...rest] = Array.from(items, (item: unknown, index) => decodePlace(item, `${label}.places[${index}]`));
  if (first === undefined || rest.length >= untakenPlacesShown) throw new UndecodableValueError(`${label}.places must name one to ${untakenPlacesShown} steps`);
  const places = [first, ...rest] as const;
  if (places.some((place, index) => index > 0 && comparePlaces(places[index - 1]!, place) >= 0)) {
    throw new UndecodableValueError(`${label}.places must use canonical strict ascending order`);
  }
  const steps = requirePositiveSafeInteger(readOwn(value, "steps"), `${label}.steps`);
  const instances = requirePositiveSafeInteger(readOwn(value, "instances"), `${label}.instances`);
  if (instances > steps) throw new UndecodableValueError(`${label}.instances must have a step each`);
  const mayBeOverInstances = isMarked ? requirePositiveSafeInteger(readOwn(value, "mayBeOverInstances"), `${label}.mayBeOverInstances`) : 0;
  if (mayBeOverInstances > instances) throw new UndecodableValueError(`${label}.mayBeOverInstances must be among its instances`);
  return {
    ...decodeHandlerAndReason(value, label),
    steps,
    instances,
    since: decodeCanonicalUtcInstant(readOwn(value, "since"), `${label}.since`),
    places: [first, ...rest],
    morePlaces: requireNonnegativeSafeInteger(readOwn(value, "morePlaces"), `${label}.morePlaces`),
    example: decodePublicProcessInstanceIdentity(readOwn(value, "example"), `${label}.example`),
    ...(isMarked ? { mayBeOverInstances } : {}),
  };
}

function decodeElement(value: unknown, label: string): UntakenElement {
  requireObject(value, label);
  requireExactKeys(value, label, ["calledProcessId", "elementId"]);
  return {
    elementId: requireNonemptyString(readOwn(value, "elementId"), `${label}.elementId`),
    calledProcessId: requireNullableNonemptyString(readOwn(value, "calledProcessId"), `${label}.calledProcessId`),
  };
}

function decodePlace(value: unknown, label: string): PublicUntakenPlace {
  requireObject(value, label);
  requireExactKeys(value, label, ["among", "calledProcessId", "elementId", "processId", "version"]);
  return {
    processId: requireNonemptyString(readOwn(value, "processId"), `${label}.processId`),
    version: requirePositiveSafeInteger(readOwn(value, "version"), `${label}.version`),
    calledProcessId: requireNullableNonemptyString(readOwn(value, "calledProcessId"), `${label}.calledProcessId`),
    elementId: requireNonemptyString(readOwn(value, "elementId"), `${label}.elementId`),
    among: requireBoolean(readOwn(value, "among"), `${label}.among`),
  };
}

function decodeHandler(value: unknown, label: string): UntakenStepHandler {
  if (value === null) return null;
  requireObject(value, label);
  requireExactKeys(value, label, ["operation", "protocol"]);
  return {
    protocol: requireNonemptyString(readOwn(value, "protocol"), `${label}.protocol`),
    operation: requireNonemptyString(readOwn(value, "operation"), `${label}.operation`),
  };
}

function decodeHandlerAndReason(value: object, label: string): Pick<UntakenSteps, "handler" | "reason"> {
  const handler = decodeHandler(readOwn(value, "handler"), `${label}.handler`);
  const reason = decodeReason(readOwn(value, "reason"), `${label}.reason`);
  if (handler === null && (reason === UntakenStepReason.Unanswered || reason === UntakenStepReason.WorkerLost)) throw new UndecodableValueError(`${label}.handler must name who does not answer`);
  return { handler, reason };
}

function decodeReason(value: unknown, label: string): UntakenStepReason {
  const reason = Object.values(UntakenStepReason).find((known) => known === value);
  if (reason === undefined) throw new UndecodableValueError(`${label} is not public`);
  return reason;
}
