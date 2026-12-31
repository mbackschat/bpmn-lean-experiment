import type { DeepReadonly } from "@bpmn-lean/contract-types";

import { readOwn, requireArray, requireExactKeys, requireNonemptyString, requireNonnegativeSafeInteger, requireObject, requirePositiveSafeInteger } from "./decoder-primitives.js";
import { decodeCanonicalUtcInstant } from "./canonical-instant.js";
import { decodeRefusalReason } from "./engine-refusals.js";
import type { EngineRefusalReason } from "./engine-refusals.js";
import { UndecodableValueError } from "./undecodable-value-error.js";
import { requireBoolean } from "./work-task-snapshot-decoders.js";

/** What an operator, a deployment or the installation can want of the timer of a version. */
export const TimerStartWish = {
  /** The version starts instances by itself at its dates. */
  Active: "active",
  /** It starts none by itself. Starts by hand go on, and dates that pass meanwhile are not made up. */
  Held: "held",
} as const;

export type TimerStartWish = typeof TimerStartWish[keyof typeof TimerStartWish];

export const TimerStartState = {
  ...TimerStartWish,
  /** It has no further date. */
  Finished: "finished",
  /** A later version of the process took its place. */
  Replaced: "replaced",
  /** The engine gave it up and starts nothing more. */
  Stopped: "stopped",
} as const;

export type TimerStartState = typeof TimerStartState[keyof typeof TimerStartState];

/** Who decided that a timer is active or held. */
export const TimerStartSetter = {
  /** The setting of the installation. */
  Default: "default",
  /** The version before had the same. */
  Inherited: "inherited",
  /** The request that deployed the version. */
  Deployment: "deployment",
  Operator: "operator",
  /** The engine had another state than the platform's records, as after a restored database, and the platform took it over. */
  Engine: "engine",
  /** The version was deployed before timers started instances by themselves. */
  Update: "update",
  /** The platform had lost this version or the one before it, or could not read the record of that one: the engine's state, and held where the engine had no timer for it. */
  Recovered: "recovered",
} as const;

export type TimerStartSetter = typeof TimerStartSetter[keyof typeof TimerStartSetter];

/** What the engine turned out to lack, as after Temporal was put back to an older state. Nothing starts by itself then until the process is deployed again. */
export const TimerStartEngineLack = {
  /** This version, which is the current one on the platform. */
  Version: "version",
  /** The version that took the place of this one. The engine still runs this one, whose timer is held for that. */
  LaterVersion: "laterVersion",
} as const;

export type TimerStartEngineLack = typeof TimerStartEngineLack[keyof typeof TimerStartEngineLack];

export const TimerStartNotMadeReason = {
  /** The engine refused the start; `refusal` is its code. */
  Refused: "refused",
  /** The date was passed over, as when the engine stood still over several dates and made up only one. */
  Skipped: "skipped",
  /** The engine's answer was lost, so an instance may have begun. */
  AnswerLost: "answerLost",
} as const;

export type TimerStartNotMadeReason = typeof TimerStartNotMadeReason[keyof typeof TimerStartNotMadeReason];

export type TimerStartSchedule = DeepReadonly<
  | { kind: "date"; at: string }
  | { kind: "duration"; ms: number }
  /** `repetitions` is `null` for a cycle without an end. */
  | { kind: "cycle"; periodMs: number; repetitions: number | null }
  | { kind: "cron"; expression: string }
>;

/** The dates for which no instance is known for one reason, counted since the timer's beginning; `atLeast` when there were more. */
export type TimerStartNotMade = DeepReadonly<{
  reason: TimerStartNotMadeReason;
  /** Of `refused` the engine's code, otherwise `null`. */
  refusal: string | null;
  count: number;
  atLeast: boolean;
  firstDueAt: string;
  lastDueAt: string;
}>;

/** That somebody looked at the first `count` of these dates and is done with them. */
export type TimerStartDone = Readonly<{ count: number; actorId: string; at: string }>;

/**
 * `done` is `null` while nobody marked any of these dates; every further one opens the entry again. `refusalReason` is why the engine
 * refused, where the platform has words for its code.
 */
export type PublicTimerStartNotMade = TimerStartNotMade & DeepReadonly<{ refusalReason?: EngineRefusalReason; done: TimerStartDone | null }>;

export const StartByHandState = {
  /** The engine was asked for the instance and has not confirmed it yet. */
  Requested: "requested",
  Started: "started",
} as const;

export type StartByHandState = typeof StartByHandState[keyof typeof StartByHandState];

/** The last start by hand of a version that a timer starts as well. */
export type PublicStartByHand = Readonly<{ state: StartByHandState; processInstanceId: string; actorId: string; at: string }>;

/** How many dates of an entry nobody is done with yet. */
export function openNotMade({ count, done }: Pick<PublicTimerStartNotMade, "count" | "done">): number {
  return Math.max(0, count - (done?.count ?? 0));
}

/** The timer of a definition version. Its version can be the one that starts instances or one that still waits for the engine. */
export type PublicTimerStart = DeepReadonly<{
  processId: string;
  version: number;
  startEventId: string;
  /** `null` for a version deployed before the platform kept it. */
  schedule: TimerStartSchedule | null;
  state: TimerStartState;
  /** What a change must name; every change makes a new one. */
  revision: number;
  /** The engine has not confirmed the state yet, so a held timer may still start an instance and an active one may not. */
  pending: boolean;
  engineLacks: TimerStartEngineLack | null;
  /** When the engine last told this timer; everything it is told of here is that old. `null` before the first time. */
  readAt: string | null;
  /**
   * `actorId` is told of `operator`, but not in the answer to a deployment. `fromVersion` is the version before this one that it was taken
   * over from: of every `inherited`, and of an `engine` where the engine held that earlier version. Otherwise they are `null`.
   */
  setBy: { by: TimerStartSetter; actorId: string | null; fromVersion: number | null; at: string };
  /** The next date, of a held timer the first one it would keep if it were released now; `null` while none is known. */
  nextDueAt: string | null;
  /** The date whose start the engine is asked for now, and whose instance may still begin after a hold; `lastStart` tells it once it began. */
  startingDueAt: string | null;
  lastStart: { dueAt: string; processInstanceId: string } | null;
  /** `null` for none since the platform keeps who asked. */
  lastStartByHand: PublicStartByHand | null;
  notMade: PublicTimerStartNotMade[];
}>;

const handStates: readonly StartByHandState[] = Object.values(StartByHandState);
const wishes: readonly TimerStartWish[] = Object.values(TimerStartWish);
const states: readonly TimerStartState[] = Object.values(TimerStartState);
const setters: readonly TimerStartSetter[] = Object.values(TimerStartSetter);
const lacks: readonly TimerStartEngineLack[] = Object.values(TimerStartEngineLack);
const reasons: readonly TimerStartNotMadeReason[] = Object.values(TimerStartNotMadeReason);

export function decodeTimerStartWish(value: unknown, label: string): TimerStartWish {
  return requireOneOf(wishes, value, label);
}

export function decodePublicTimerStart(value: unknown, label = "timer start"): PublicTimerStart {
  requireObject(value, label);
  requireExactKeys(value, label, [
    "engineLacks", "lastStart", "lastStartByHand", "nextDueAt", "notMade", "pending", "processId", "readAt", "revision", "schedule", "setBy", "startEventId", "startingDueAt", "state", "version",
  ]);
  const schedule = readOwn(value, "schedule");
  const nextDueAt = readOwn(value, "nextDueAt");
  const startingDueAt = readOwn(value, "startingDueAt");
  const lastStart = readOwn(value, "lastStart");
  const lastStartByHand = readOwn(value, "lastStartByHand");
  const engineLacks = readOwn(value, "engineLacks");
  const readAt = readOwn(value, "readAt");
  return {
    processId: requireNonemptyString(readOwn(value, "processId"), `${label}.processId`),
    version: requirePositiveSafeInteger(readOwn(value, "version"), `${label}.version`),
    startEventId: requireNonemptyString(readOwn(value, "startEventId"), `${label}.startEventId`),
    schedule: schedule === null ? null : decodeTimerStartSchedule(schedule, `${label}.schedule`),
    state: requireOneOf(states, readOwn(value, "state"), `${label}.state`),
    revision: requirePositiveSafeInteger(readOwn(value, "revision"), `${label}.revision`),
    pending: requireBoolean(readOwn(value, "pending"), `${label}.pending`),
    engineLacks: engineLacks === null ? null : requireOneOf(lacks, engineLacks, `${label}.engineLacks`),
    readAt: readAt === null ? null : decodeCanonicalUtcInstant(readAt, `${label}.readAt`),
    setBy: decodeSetBy(readOwn(value, "setBy"), `${label}.setBy`),
    nextDueAt: nextDueAt === null ? null : decodeCanonicalUtcInstant(nextDueAt, `${label}.nextDueAt`),
    startingDueAt: startingDueAt === null ? null : decodeCanonicalUtcInstant(startingDueAt, `${label}.startingDueAt`),
    lastStart: lastStart === null ? null : decodeTimerLastStart(lastStart, `${label}.lastStart`),
    lastStartByHand: lastStartByHand === null ? null : decodeStartByHand(lastStartByHand, `${label}.lastStartByHand`),
    notMade: requireArray(readOwn(value, "notMade"), `${label}.notMade`).map((entry, index) => decodePublicNotMade(entry, `${label}.notMade[${index}]`)),
  };
}

export function decodeTimerStartSchedule(value: unknown, label: string): TimerStartSchedule {
  requireObject(value, label);
  switch (readOwn(value, "kind")) {
    case "date":
      requireExactKeys(value, label, ["at", "kind"]);
      return { kind: "date", at: decodeCanonicalUtcInstant(readOwn(value, "at"), `${label}.at`) };
    case "duration":
      requireExactKeys(value, label, ["kind", "ms"]);
      return { kind: "duration", ms: requireNonnegativeSafeInteger(readOwn(value, "ms"), `${label}.ms`) };
    case "cycle": {
      requireExactKeys(value, label, ["kind", "periodMs", "repetitions"]);
      const repetitions = readOwn(value, "repetitions");
      return {
        kind: "cycle", periodMs: requirePositiveSafeInteger(readOwn(value, "periodMs"), `${label}.periodMs`),
        repetitions: repetitions === null ? null : requirePositiveSafeInteger(repetitions, `${label}.repetitions`),
      };
    }
    case "cron":
      requireExactKeys(value, label, ["expression", "kind"]);
      return { kind: "cron", expression: requireNonemptyString(readOwn(value, "expression"), `${label}.expression`) };
    default:
      throw new UndecodableValueError(`${label}.kind is not public`);
  }
}

export function decodeTimerLastStart(value: unknown, label: string): NonNullable<PublicTimerStart["lastStart"]> {
  requireObject(value, label);
  requireExactKeys(value, label, ["dueAt", "processInstanceId"]);
  return {
    dueAt: decodeCanonicalUtcInstant(readOwn(value, "dueAt"), `${label}.dueAt`),
    processInstanceId: requireNonemptyString(readOwn(value, "processInstanceId"), `${label}.processInstanceId`),
  };
}

export function decodeTimerStartsNotMade(value: unknown, label: string): readonly TimerStartNotMade[] {
  return requireArray(value, label).map((entry, index) => decodeNotMade(entry, `${label}[${index}]`));
}

function decodeNotMade(value: unknown, label: string): TimerStartNotMade {
  requireObject(value, label);
  requireExactKeys(value, label, ["atLeast", "count", "firstDueAt", "lastDueAt", "reason", "refusal"]);
  return {
    ...decodeTimerStartReason(value, label),
    count: requirePositiveSafeInteger(readOwn(value, "count"), `${label}.count`),
    atLeast: requireBoolean(readOwn(value, "atLeast"), `${label}.atLeast`),
    firstDueAt: decodeCanonicalUtcInstant(readOwn(value, "firstDueAt"), `${label}.firstDueAt`),
    lastDueAt: decodeCanonicalUtcInstant(readOwn(value, "lastDueAt"), `${label}.lastDueAt`),
  };
}

/** The reason of a date without an instance, with the engine's code where the engine refused it. */
export function decodeTimerStartReason(value: object, label: string): Pick<TimerStartNotMade, "reason" | "refusal"> {
  const reason = requireOneOf(reasons, readOwn(value, "reason"), `${label}.reason`);
  const refusal = readOwn(value, "refusal");
  if ((refusal !== null) !== (reason === TimerStartNotMadeReason.Refused)) throw new UndecodableValueError(`${label}.refusal contradicts its reason`);
  return { reason, refusal: refusal === null ? null : requireNonemptyString(refusal, `${label}.refusal`) };
}

function decodePublicNotMade(value: unknown, label: string): PublicTimerStartNotMade {
  requireObject(value, label);
  const { done, refusalReason: _, ...counted } = value as Readonly<Record<string, unknown>>;
  if (done === undefined) throw new UndecodableValueError(`${label}.done is missing`);
  const entry = decodeNotMade(counted, label);
  const explained = decodeRefusalReason(value, label);
  if (explained.refusalReason !== undefined && entry.refusal === null) throw new UndecodableValueError(`${label}.refusalReason contradicts its reason`);
  return { ...entry, ...explained, done: done === null ? null : decodeDone(done, `${label}.done`) };
}

function decodeDone(value: unknown, label: string): TimerStartDone {
  requireObject(value, label);
  requireExactKeys(value, label, ["actorId", "at", "count"]);
  return {
    count: requirePositiveSafeInteger(readOwn(value, "count"), `${label}.count`),
    actorId: requireNonemptyString(readOwn(value, "actorId"), `${label}.actorId`),
    at: decodeCanonicalUtcInstant(readOwn(value, "at"), `${label}.at`),
  };
}

function decodeStartByHand(value: unknown, label: string): PublicStartByHand {
  requireObject(value, label);
  requireExactKeys(value, label, ["actorId", "at", "processInstanceId", "state"]);
  return {
    state: requireOneOf(handStates, readOwn(value, "state"), `${label}.state`),
    processInstanceId: requireNonemptyString(readOwn(value, "processInstanceId"), `${label}.processInstanceId`),
    actorId: requireNonemptyString(readOwn(value, "actorId"), `${label}.actorId`),
    at: decodeCanonicalUtcInstant(readOwn(value, "at"), `${label}.at`),
  };
}

function decodeSetBy(value: unknown, label: string): PublicTimerStart["setBy"] {
  requireObject(value, label);
  requireExactKeys(value, label, ["actorId", "at", "by", "fromVersion"]);
  const by = requireOneOf(setters, readOwn(value, "by"), `${label}.by`);
  const actorId = readOwn(value, "actorId");
  if (actorId !== null && by !== TimerStartSetter.Operator) throw new UndecodableValueError(`${label}.actorId contradicts who decided`);
  const fromVersion = readOwn(value, "fromVersion");
  if (by !== TimerStartSetter.Engine && (fromVersion !== null) !== (by === TimerStartSetter.Inherited)) throw new UndecodableValueError(`${label}.fromVersion contradicts who decided`);
  return {
    by, actorId: actorId === null ? null : requireNonemptyString(actorId, `${label}.actorId`),
    fromVersion: fromVersion === null ? null : requirePositiveSafeInteger(fromVersion, `${label}.fromVersion`),
    at: decodeCanonicalUtcInstant(readOwn(value, "at"), `${label}.at`),
  };
}

function requireOneOf<Value extends string>(values: readonly Value[], value: unknown, label: string): Value {
  const found = values.find((one) => one === value);
  if (found === undefined) throw new UndecodableValueError(`${label} is not public`);
  return found;
}
