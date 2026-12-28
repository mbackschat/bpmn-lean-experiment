import type { DeepReadonly } from "@bpmn-lean/contract-types";

import { readOwn, requireArray, requireExactKeys, requireNonemptyString, requireObject, requirePositiveSafeInteger } from "./decoder-primitives.js";
import { decodeCanonicalUtcInstant } from "./definition-schedule-decoders.js";
import { decodePublicApiErrorResponse } from "./definition-decoders.js";
import { definitionVersionsPath } from "./definition-routes.js";
import { matchDefinitionVersionSubpath } from "./definition-schedule-routes.js";
import { PublicApiErrorCode, type PublicApiErrorResponse } from "./definitions.js";
import { requireBoolean } from "./work-task-snapshot-decoders.js";

/** How many timers the list names at most, those with something that did not happen first. */
export const maximumListedTimerStarts = 100;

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
} as const;

export type TimerStartSetter = typeof TimerStartSetter[keyof typeof TimerStartSetter];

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
  setBy: { by: TimerStartSetter; actorId: string | null; at: string };
  /** The next date, of a held timer the first one it would keep if it were released now; `null` while none is known. */
  nextDueAt: string | null;
  lastStart: { dueAt: string; processInstanceId: string } | null;
  notMade: TimerStartNotMade[];
}>;

export type TimerStartListResponse = DeepReadonly<{ timerStarts: PublicTimerStart[]; more: boolean }>;

/** `revision` is the one the wish was made on. */
export type PutTimerStartRequest = Readonly<{ state: TimerStartWish; revision: number }>;

export const TimerStartApiErrorCodes = [
  PublicApiErrorCode.InvalidRequest,
  PublicApiErrorCode.MethodNotAllowed,
  PublicApiErrorCode.UnsupportedMediaType,
  PublicApiErrorCode.PayloadTooLarge,
  PublicApiErrorCode.NotFound,
  PublicApiErrorCode.Conflict,
  PublicApiErrorCode.Forbidden,
  PublicApiErrorCode.InternalFailure,
] as const;

const timerStartsBasePath = "/api/v1/timer-starts";

export function timerStartsPath(): string {
  return timerStartsBasePath;
}

/** Whether the path is the list's; a query on it is refused. */
export function matchTimerStartsPath(pathAndQuery: string): boolean {
  const [pathname, query] = pathAndQuery.split("?", 2);
  if (pathname !== timerStartsBasePath) return false;
  if (query !== undefined) throw new TypeError("the list of timers takes no query");
  return true;
}

export function definitionTimerStartPath(processId: string, version: number): string {
  if (!Number.isSafeInteger(version) || version <= 0) throw new RangeError("version must be a positive safe integer");
  return `${definitionVersionsPath(processId)}/${version}/timer-start`;
}

/** Matches only the exact path of a version's timer and decodes its identity. */
export function matchDefinitionTimerStartPath(pathname: string): Readonly<{ processId: string; version: number }> | null {
  return matchDefinitionVersionSubpath(pathname, "timer-start");
}

const wishes: readonly TimerStartWish[] = Object.values(TimerStartWish);
const states: readonly TimerStartState[] = Object.values(TimerStartState);
const setters: readonly TimerStartSetter[] = Object.values(TimerStartSetter);
const reasons: readonly TimerStartNotMadeReason[] = Object.values(TimerStartNotMadeReason);

export function decodeTimerStartWish(value: unknown, label: string): TimerStartWish {
  return requireOneOf(wishes, value, label);
}

export function decodePutTimerStartRequest(value: unknown): PutTimerStartRequest {
  const label = "timer change";
  requireObject(value, label);
  requireExactKeys(value, label, ["revision", "state"]);
  return {
    state: decodeTimerStartWish(readOwn(value, "state"), `${label}.state`),
    revision: requirePositiveSafeInteger(readOwn(value, "revision"), `${label}.revision`),
  };
}

export function decodeTimerStartListResponse(value: unknown): TimerStartListResponse {
  const label = "timer starts";
  requireObject(value, label);
  requireExactKeys(value, label, ["more", "timerStarts"]);
  const timerStarts = requireArray(readOwn(value, "timerStarts"), `${label}.timerStarts`);
  if (timerStarts.length > maximumListedTimerStarts) throw new TypeError(`${label}.timerStarts has too many entries`);
  return {
    timerStarts: timerStarts.map((timer, index) => decodePublicTimerStart(timer, `${label}.timerStarts[${index}]`)),
    more: requireBoolean(readOwn(value, "more"), `${label}.more`),
  };
}

export function decodePublicTimerStart(value: unknown, label = "timer start"): PublicTimerStart {
  requireObject(value, label);
  requireExactKeys(value, label, [
    "lastStart", "nextDueAt", "notMade", "pending", "processId", "revision", "schedule", "setBy", "startEventId", "state", "version",
  ]);
  const schedule = readOwn(value, "schedule");
  const nextDueAt = readOwn(value, "nextDueAt");
  const lastStart = readOwn(value, "lastStart");
  return {
    processId: requireNonemptyString(readOwn(value, "processId"), `${label}.processId`),
    version: requirePositiveSafeInteger(readOwn(value, "version"), `${label}.version`),
    startEventId: requireNonemptyString(readOwn(value, "startEventId"), `${label}.startEventId`),
    schedule: schedule === null ? null : decodeTimerStartSchedule(schedule, `${label}.schedule`),
    state: requireOneOf(states, readOwn(value, "state"), `${label}.state`),
    revision: requirePositiveSafeInteger(readOwn(value, "revision"), `${label}.revision`),
    pending: requireBoolean(readOwn(value, "pending"), `${label}.pending`),
    setBy: decodeSetBy(readOwn(value, "setBy"), `${label}.setBy`),
    nextDueAt: nextDueAt === null ? null : decodeCanonicalUtcInstant(nextDueAt, `${label}.nextDueAt`),
    lastStart: lastStart === null ? null : decodeTimerLastStart(lastStart, `${label}.lastStart`),
    notMade: decodeTimerStartsNotMade(readOwn(value, "notMade"), `${label}.notMade`),
  };
}

export function decodeTimerStartListApiResponse(value: unknown): TimerStartListResponse | PublicApiErrorResponse<typeof TimerStartApiErrorCodes[number]> {
  return isErrorBody(value) ? decodePublicApiErrorResponse(value, TimerStartApiErrorCodes) : decodeTimerStartListResponse(value);
}

export function decodeTimerStartApiResponse(value: unknown): PublicTimerStart | PublicApiErrorResponse<typeof TimerStartApiErrorCodes[number]> {
  return isErrorBody(value) ? decodePublicApiErrorResponse(value, TimerStartApiErrorCodes) : decodePublicTimerStart(value);
}

export function decodeTimerStartSchedule(value: unknown, label: string): TimerStartSchedule {
  requireObject(value, label);
  switch (readOwn(value, "kind")) {
    case "date":
      requireExactKeys(value, label, ["at", "kind"]);
      return { kind: "date", at: decodeCanonicalUtcInstant(readOwn(value, "at"), `${label}.at`) };
    case "duration":
      requireExactKeys(value, label, ["kind", "ms"]);
      return { kind: "duration", ms: requirePositiveSafeInteger(readOwn(value, "ms"), `${label}.ms`) };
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
      throw new TypeError(`${label}.kind is not public`);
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
  const reason = requireOneOf(reasons, readOwn(value, "reason"), `${label}.reason`);
  const refusal = readOwn(value, "refusal");
  if ((refusal !== null) !== (reason === TimerStartNotMadeReason.Refused)) throw new TypeError(`${label}.refusal contradicts its reason`);
  return {
    reason,
    refusal: refusal === null ? null : requireNonemptyString(refusal, `${label}.refusal`),
    count: requirePositiveSafeInteger(readOwn(value, "count"), `${label}.count`),
    atLeast: requireBoolean(readOwn(value, "atLeast"), `${label}.atLeast`),
    firstDueAt: decodeCanonicalUtcInstant(readOwn(value, "firstDueAt"), `${label}.firstDueAt`),
    lastDueAt: decodeCanonicalUtcInstant(readOwn(value, "lastDueAt"), `${label}.lastDueAt`),
  };
}

function decodeSetBy(value: unknown, label: string): PublicTimerStart["setBy"] {
  requireObject(value, label);
  requireExactKeys(value, label, ["actorId", "at", "by"]);
  const by = requireOneOf(setters, readOwn(value, "by"), `${label}.by`);
  const actorId = readOwn(value, "actorId");
  if ((actorId !== null) !== (by === TimerStartSetter.Operator)) throw new TypeError(`${label}.actorId contradicts who decided`);
  return {
    by, actorId: actorId === null ? null : requireNonemptyString(actorId, `${label}.actorId`),
    at: decodeCanonicalUtcInstant(readOwn(value, "at"), `${label}.at`),
  };
}

function requireOneOf<Value extends string>(values: readonly Value[], value: unknown, label: string): Value {
  const found = values.find((one) => one === value);
  if (found === undefined) throw new TypeError(`${label} is not public`);
  return found;
}

function isErrorBody(value: unknown): boolean {
  return value !== null && typeof value === "object" && Object.hasOwn(value, "error");
}
