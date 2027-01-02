/** The requests with which the operations group reads, holds and releases timers and is done with what they did not start. */
import type { DeepReadonly } from "@bpmn-lean/contract-types";

import { readOwn, requireArray, requireExactKeys, requireListKeys, requireObject, requirePositiveSafeInteger } from "./decoder-primitives.js";
import { decodePublicApiErrorResponse } from "./definition-decoders.js";
import { definitionVersionsPath } from "./definition-routes.js";
import { matchDefinitionVersionSubpath } from "./definition-schedule-routes.js";
import { PublicApiErrorCode, type PublicApiErrorResponse } from "./definitions.js";
import { decodePublicTimerStart, decodeTimerStartReason, decodeTimerStartWish } from "./timer-starts.js";
import type { PublicTimerStart, TimerStartNotMade, TimerStartWish } from "./timer-starts.js";
import { requireBoolean } from "./work-task-snapshot-decoders.js";

/** How many timers the list names at most, those that nobody confirmed first, and then those with something that did not happen. */
export const maximumListedTimerStarts = 100;

/** `unnamed` counts the timers that are missing because their record is damaged; it is absent without any. */
export type TimerStartListResponse = DeepReadonly<{ timerStarts: PublicTimerStart[]; more: boolean; unnamed?: number }>;

/** `revision` is the one the wish was made on. */
export type PutTimerStartRequest = Readonly<{ state: TimerStartWish; revision: number }>;

/** `alsoHeld` are the later versions that wait for the engine and were held with it, so that none of them starts work once it is registered. */
export type TimerStartChangeResponse = DeepReadonly<{ timerStart: PublicTimerStart; alsoHeld: number[] }>;

/** Somebody is done with the first `count` dates of one reason; what comes after stays open. */
export type PostTimerStartDoneRequest = Pick<TimerStartNotMade, "reason" | "refusal" | "count">;

/** Of a request for one version's timer, and of a mark on it. */
export type TimerStartResponse = DeepReadonly<{ timerStart: PublicTimerStart }>;

/** `engineUnanswered` (503): of a timer that had ended, the engine, which alone knows whether it runs again, did not answer. */
export const TimerStartApiErrorCodes = [
  PublicApiErrorCode.InvalidRequest,
  PublicApiErrorCode.MethodNotAllowed,
  PublicApiErrorCode.UnsupportedMediaType,
  PublicApiErrorCode.PayloadTooLarge,
  PublicApiErrorCode.NotFound,
  PublicApiErrorCode.Conflict,
  PublicApiErrorCode.Forbidden,
  PublicApiErrorCode.EngineUnanswered,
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

export function definitionTimerStartDonePath(processId: string, version: number): string {
  return `${definitionTimerStartPath(processId, version)}/done`;
}

/** Matches only the exact path under which a version's dates without an instance are marked as done. */
export function matchDefinitionTimerStartDonePath(pathname: string): Readonly<{ processId: string; version: number }> | null {
  const end = "/done";
  return pathname.endsWith(end) ? matchDefinitionTimerStartPath(pathname.slice(0, -end.length)) : null;
}

export function decodePostTimerStartDoneRequest(value: unknown): PostTimerStartDoneRequest {
  const label = "timer done";
  requireObject(value, label);
  requireExactKeys(value, label, ["count", "reason", "refusal"]);
  return { ...decodeTimerStartReason(value, label), count: requirePositiveSafeInteger(readOwn(value, "count"), `${label}.count`) };
}

export function decodeTimerStartResponse(value: unknown): TimerStartResponse {
  const label = "timer answer";
  requireObject(value, label);
  requireExactKeys(value, label, ["timerStart"]);
  return { timerStart: decodePublicTimerStart(readOwn(value, "timerStart"), `${label}.timerStart`) };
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

export function decodeTimerStartChangeResponse(value: unknown): TimerStartChangeResponse {
  const label = "changed timer";
  requireObject(value, label);
  requireExactKeys(value, label, ["alsoHeld", "timerStart"]);
  return {
    timerStart: decodePublicTimerStart(readOwn(value, "timerStart"), `${label}.timerStart`),
    alsoHeld: requireArray(readOwn(value, "alsoHeld"), `${label}.alsoHeld`)
      .map((version, index) => requirePositiveSafeInteger(version, `${label}.alsoHeld[${index}]`)),
  };
}

export function decodeTimerStartListResponse(value: unknown): TimerStartListResponse {
  const label = "timer starts";
  requireObject(value, label);
  const unnamed = requireListKeys(value, label, ["more", "timerStarts"]);
  const timerStarts = requireArray(readOwn(value, "timerStarts"), `${label}.timerStarts`);
  if (timerStarts.length > maximumListedTimerStarts) throw new TypeError(`${label}.timerStarts has too many entries`);
  return {
    timerStarts: timerStarts.map((timer, index) => decodePublicTimerStart(timer, `${label}.timerStarts[${index}]`)),
    more: requireBoolean(readOwn(value, "more"), `${label}.more`),
    ...unnamed,
  };
}

export function decodeTimerStartListApiResponse(value: unknown): TimerStartListResponse | PublicApiErrorResponse<typeof TimerStartApiErrorCodes[number]> {
  return isErrorBody(value) ? decodePublicApiErrorResponse(value, TimerStartApiErrorCodes) : decodeTimerStartListResponse(value);
}

export function decodeTimerStartChangeApiResponse(value: unknown): TimerStartChangeResponse | PublicApiErrorResponse<typeof TimerStartApiErrorCodes[number]> {
  return isErrorBody(value) ? decodePublicApiErrorResponse(value, TimerStartApiErrorCodes) : decodeTimerStartChangeResponse(value);
}

export function decodeTimerStartApiResponse(value: unknown): TimerStartResponse | PublicApiErrorResponse<typeof TimerStartApiErrorCodes[number]> {
  return isErrorBody(value) ? decodePublicApiErrorResponse(value, TimerStartApiErrorCodes) : decodeTimerStartResponse(value);
}

function isErrorBody(value: unknown): boolean {
  return value !== null && typeof value === "object" && Object.hasOwn(value, "error");
}
