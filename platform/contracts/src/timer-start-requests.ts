/** The requests with which the operations group reads, holds and releases timers. */
import type { DeepReadonly } from "@bpmn-lean/contract-types";

import { readOwn, requireArray, requireExactKeys, requireObject, requirePositiveSafeInteger } from "./decoder-primitives.js";
import { decodePublicApiErrorResponse } from "./definition-decoders.js";
import { definitionVersionsPath } from "./definition-routes.js";
import { matchDefinitionVersionSubpath } from "./definition-schedule-routes.js";
import { PublicApiErrorCode, type PublicApiErrorResponse } from "./definitions.js";
import { decodePublicTimerStart, decodeTimerStartWish } from "./timer-starts.js";
import type { PublicTimerStart, TimerStartWish } from "./timer-starts.js";
import { requireBoolean } from "./work-task-snapshot-decoders.js";

/** How many timers the list names at most, those with something that did not happen first. */
export const maximumListedTimerStarts = 100;

export type TimerStartListResponse = DeepReadonly<{ timerStarts: PublicTimerStart[]; more: boolean }>;

/** `revision` is the one the wish was made on. */
export type PutTimerStartRequest = Readonly<{ state: TimerStartWish; revision: number }>;

/** `alsoHeld` are the later versions that wait for the engine and were held with it, so that none of them starts work once it is registered. */
export type TimerStartChangeResponse = DeepReadonly<{ timerStart: PublicTimerStart; alsoHeld: number[] }>;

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
  requireExactKeys(value, label, ["more", "timerStarts"]);
  const timerStarts = requireArray(readOwn(value, "timerStarts"), `${label}.timerStarts`);
  if (timerStarts.length > maximumListedTimerStarts) throw new TypeError(`${label}.timerStarts has too many entries`);
  return {
    timerStarts: timerStarts.map((timer, index) => decodePublicTimerStart(timer, `${label}.timerStarts[${index}]`)),
    more: requireBoolean(readOwn(value, "more"), `${label}.more`),
  };
}

export function decodeTimerStartListApiResponse(value: unknown): TimerStartListResponse | PublicApiErrorResponse<typeof TimerStartApiErrorCodes[number]> {
  return isErrorBody(value) ? decodePublicApiErrorResponse(value, TimerStartApiErrorCodes) : decodeTimerStartListResponse(value);
}

export function decodeTimerStartChangeApiResponse(value: unknown): TimerStartChangeResponse | PublicApiErrorResponse<typeof TimerStartApiErrorCodes[number]> {
  return isErrorBody(value) ? decodePublicApiErrorResponse(value, TimerStartApiErrorCodes) : decodeTimerStartChangeResponse(value);
}

function isErrorBody(value: unknown): boolean {
  return value !== null && typeof value === "object" && Object.hasOwn(value, "error");
}
