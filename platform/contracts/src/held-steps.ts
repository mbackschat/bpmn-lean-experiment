import type { DeepReadonly } from "@bpmn-lean/contract-types";

import {
  compareStrings,
  readOwn,
  requireExactKeys,
  requireNonemptyString,
  requireObject,
  requirePositiveSafeInteger,
} from "./decoder-primitives.js";
import { decodeCanonicalUtcInstant } from "./canonical-instant.js";
import type { PublicEffectOccurrenceId } from "./incidents.js";
import { decodeListEntry } from "./later-action-mark.js";
import type { LaterActionMark } from "./later-action-mark.js";
import { decodeListedStep } from "./listed-step-texts.js";
import type { ListedStepTexts } from "./listed-step-texts.js";
import { decodePublicProcessInstanceIdentity } from "./process-instance-identity-decoder.js";
import type { PublicProcessInstanceIdentity } from "./process-instances.js";
import { ScriptFailure } from "./script-failures.js";
import { UndecodableValueError } from "./undecodable-value-error.js";

/** What part of a step's work an occurrence names besides the step itself, which has none. */
export const HeldStepRole = {
  ErrorExit: "errorExit",
  Job: "job",
  MultiInstanceBody: "multiInstanceBody",
} as const;

export type HeldStepRole = typeof HeldStepRole[keyof typeof HeldStepRole];

/** Why the engine holds a step. It names no value and no text of the step's handler. */
export const HeldStepReason = {
  AnswerRefused: "answerRefused",
  AnswerTooLarge: "answerTooLarge",
  AnswerUnreadable: "answerUnreadable",
  /** The step leads to a wait for a Message that is found by a value of the instance, and that value is missing, empty or no text. */
  KeyUnusable: "keyUnusable",
  LimitReached: "limitReached",
  ScriptEnded: ScriptFailure.Ended,
  ScriptHostObject: "scriptHostObject",
  ScriptLanguage: "scriptLanguage",
  ScriptLost: ScriptFailure.Lost,
  ScriptMemory: ScriptFailure.Memory,
  ScriptName: ScriptFailure.Name,
  ScriptResult: "scriptResult",
  ScriptThrew: ScriptFailure.Threw,
  ScriptTime: ScriptFailure.Time,
  ScriptValue: "scriptValue",
  ScriptVarUnnamed: "scriptVarUnnamed",
  StepFailed: "stepFailed",
  /** The step leads to a Script that names more text than the engine hands to one, or may name any. */
  TooMuchForScript: "tooMuchForScript",
  Unknown: "unknown",
} as const;

export type HeldStepReason = typeof HeldStepReason[keyof typeof HeldStepReason];

/** What the attempt of a held step had brought, which the engine did not keep. */
export const HeldStepReceived = {
  Answer: "answer",
  Failure: "failure",
  None: "none",
  Unknown: "unknown",
} as const;

export type HeldStepReceived = typeof HeldStepReceived[keyof typeof HeldStepReceived];

/** One hold: the number no other hold of the instance's life has, and the occurrence, in the instance or in one it called. */
export type PublicHeldStepId = DeepReadonly<{
  life: string;
  number: number;
  occurrence: PublicEffectOccurrenceId & { role?: HeldStepRole };
}>;

/**
 * A step that rests because the engine could not use what its attempt brought, while the rest of its instance goes on. It
 * is no incident: the Process knows nothing of it, and it has neither a Retry nor a generation. `script` is present exactly
 * when the step is a Script, so that one more attempt calls no handler.
 */
export type HeldStep = DeepReadonly<{
  id: PublicHeldStepId;
  heldAt: string;
  reason: HeldStepReason;
  received: HeldStepReceived;
  script?: true;
}>;

export type PublicHeldStep = Readonly<{ hostingInstance: PublicProcessInstanceIdentity; heldStep: HeldStep }>;

export type PublicListedHeldStep = PublicHeldStep & LaterActionMark & ListedStepTexts;

/** Allows the step of exactly this hold one more attempt. */
export type PublicReleaseHeldStepInteraction = DeepReadonly<{ kind: "releaseHeldStep"; heldStepId: PublicHeldStepId }>;

export function decodePublicHeldStepId(value: unknown, label = "held step identity"): PublicHeldStepId {
  requireObject(value, label);
  requireExactKeys(value, label, ["life", "number", "occurrence"]);
  return {
    life: requireNonemptyString(readOwn(value, "life"), `${label}.life`),
    number: requirePositiveSafeInteger(readOwn(value, "number"), `${label}.number`),
    occurrence: decodeStepOccurrence(readOwn(value, "occurrence"), `${label}.occurrence`),
  };
}

/** Decodes the run of a step, as a hold or a waiting step names it. */
export function decodeStepOccurrence(value: unknown, label: string): PublicHeldStepId["occurrence"] {
  requireObject(value, label);
  const hasRole = Object.hasOwn(value, "role");
  requireExactKeys(value, label, ["activation", "elementId", "processInstanceId", ...(hasRole ? ["role"] : [])]);
  return {
    processInstanceId: requireNonemptyString(readOwn(value, "processInstanceId"), `${label}.processInstanceId`),
    elementId: requireNonemptyString(readOwn(value, "elementId"), `${label}.elementId`),
    activation: requirePositiveSafeInteger(readOwn(value, "activation"), `${label}.activation`),
    ...(hasRole ? { role: requireMember(HeldStepRole, readOwn(value, "role"), `${label}.role`) } : {}),
  };
}

/** Decodes the held steps of one instance as its engine observation and its stored image carry them, by ascending number. */
export function decodeHeldSteps(value: unknown, label = "held steps"): readonly HeldStep[] {
  if (!Array.isArray(value)) throw new UndecodableValueError(`${label} must be an array`);
  const steps = Array.from(value, (step: unknown, index) => decodeHeldStep(step, `${label}[${index}]`));
  if (steps.some((step, index) => index > 0 && steps[index - 1]!.id.number >= step.id.number)) {
    throw new UndecodableValueError(`${label} must ascend by number`);
  }
  return steps;
}

/** The held steps of a public snapshot in canonical order, `null` where the snapshot carries none. */
export function publicHeldSteps(steps: readonly PublicListedHeldStep[]): readonly [PublicListedHeldStep, ...PublicListedHeldStep[]] | null {
  const [first, ...rest] = steps.toSorted(comparePublicHeldSteps);
  return first === undefined ? null : [first, ...rest];
}

export function comparePublicHeldSteps(left: PublicHeldStep, right: PublicHeldStep): number {
  return compareStrings(left.hostingInstance.processInstanceId, right.hostingInstance.processInstanceId) ||
    left.heldStep.id.number - right.heldStep.id.number;
}

/** Decodes a snapshot's held steps, which the snapshot carries only when it has some. */
export function decodePublicHeldSteps(value: unknown, label: string): readonly [PublicListedHeldStep, ...PublicListedHeldStep[]] {
  if (!Array.isArray(value)) throw new UndecodableValueError(`${label} must be an array`);
  const [first, ...rest] = Array.from(value, (item: unknown, index) => decodeListedStep(item, `${label}[${index}]`,
    (entry, own) => decodeListEntry(entry, own, decodePublicHeldStep),
    ({ hostingInstance, heldStep }) => heldStep.id.occurrence.processInstanceId !== hostingInstance.processInstanceId));
  if (first === undefined) throw new UndecodableValueError(`${label} must not be empty`);
  let previous = first;
  for (const current of rest) {
    if (comparePublicHeldSteps(previous, current) >= 0) throw new UndecodableValueError(`${label} must use canonical strict ascending order`);
    previous = current;
  }
  return [first, ...rest];
}

/** Whether two identities name one hold. A step that is held again has another number, and an instance started anew another life. */
export function isSameHold(left: PublicHeldStepId, right: PublicHeldStepId): boolean {
  return left.life === right.life && left.number === right.number;
}

function decodePublicHeldStep(value: unknown, label: string): PublicHeldStep {
  requireObject(value, label);
  requireExactKeys(value, label, ["heldStep", "hostingInstance"]);
  return {
    hostingInstance: decodePublicProcessInstanceIdentity(readOwn(value, "hostingInstance"), `${label}.hostingInstance`),
    heldStep: decodeHeldStep(readOwn(value, "heldStep"), `${label}.heldStep`),
  };
}

function decodeHeldStep(value: unknown, label: string): HeldStep {
  requireObject(value, label);
  const isScript = Object.hasOwn(value, "script");
  requireExactKeys(value, label, ["heldAt", "id", "reason", "received", ...(isScript ? ["script"] : [])]);
  if (isScript && readOwn(value, "script") !== true) throw new UndecodableValueError(`${label}.script must be true where it is present`);
  return {
    id: decodePublicHeldStepId(readOwn(value, "id"), `${label}.id`),
    heldAt: decodeCanonicalUtcInstant(readOwn(value, "heldAt"), `${label}.heldAt`),
    reason: requireMember(HeldStepReason, readOwn(value, "reason"), `${label}.reason`),
    received: requireMember(HeldStepReceived, readOwn(value, "received"), `${label}.received`),
    ...(isScript ? { script: true } : {}),
  };
}

function requireMember<Member extends string>(members: Readonly<Record<string, Member>>, value: unknown, label: string): Member {
  const member = Object.values(members).find((candidate) => candidate === value);
  if (member === undefined) throw new UndecodableValueError(`${label} is not public`);
  return member;
}
