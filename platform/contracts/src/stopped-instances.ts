import type { DeepReadonly } from "@bpmn-lean/contract-types";

import { readOwn, requireExactKeys, requireListKeys, requireNonnegativeSafeInteger, requireObject } from "./decoder-primitives.js";
import { decodePublicApiErrorResponse } from "./definition-decoders.js";
import { decodeCanonicalUtcInstant } from "./canonical-instant.js";
import { PublicApiErrorCode, type PublicApiErrorResponse } from "./definitions.js";
import { decodeProcessStop } from "./execution-publication-decoders.js";
import type { ProcessStop, ProcessStopReason } from "./execution-publications.js";
import { decodePublicProcessInstanceIdentity } from "./process-instance-identity-decoder.js";
import type { PublicProcessInstanceIdentity } from "./process-instances.js";

/** How many stopped instances one answer names at most; `nextCursor` leads to the ones before them. */
export const maximumNamedStoppedInstances = 50;

/** `stopReason` is `null` where the engine gave none, where the platform read the stop before it kept reasons, and for every other `stopped`. */
export type PublicStoppedInstance = DeepReadonly<{
  instance: PublicProcessInstanceIdentity;
  stopped: ProcessStop;
  stopReason: ProcessStopReason | null;
  /**
   * When the platform read for the first time that it stopped, which is later than the stop itself: moments where recovery Workers
   * follow each instance, and else when somebody looked.
   */
  noticedAt: string;
}>;

/** The instances that go on no more although their Process did not end, since the platform began. */
export type PublicStoppedInstances = DeepReadonly<{
  count: number;
  /** The one that was noticed last first. */
  named: PublicStoppedInstance[];
  /** How many of this answer cannot be named because their record cannot be read; absent without any. */
  unnamed?: number;
  /** Names the ones noticed before these, `null` where there are none. */
  nextCursor: string | null;
  /** Whether the platform follows each instance by itself. Local mode learns of a stop when somebody opens the instance or its metrics. */
  everyInstance: boolean;
}>;

export const StoppedInstancesApiErrorCodes = [
  PublicApiErrorCode.InvalidRequest,
  PublicApiErrorCode.MethodNotAllowed,
  PublicApiErrorCode.Forbidden,
  PublicApiErrorCode.InternalFailure,
] as const;

const stoppedInstancesBasePath = "/api/v1/stopped-instances";

/** The newest ones, or those after `cursor`, which an answer gave as its `nextCursor`. */
export function stoppedInstancesPath(cursor?: string): string {
  return cursor === undefined ? stoppedInstancesBasePath : `${stoppedInstancesBasePath}?cursor=${requireCursor(cursor, "cursor")}`;
}

/** The request of the collection's path, `null` for another path; `TypeError` for any query but one cursor. */
export function matchStoppedInstancesPath(pathAndQuery: string): Readonly<{ cursor: string | null }> | null {
  const at = pathAndQuery.indexOf("?");
  if ((at < 0 ? pathAndQuery : pathAndQuery.slice(0, at)) !== stoppedInstancesBasePath) return null;
  if (at < 0) return { cursor: null };
  const query = pathAndQuery.slice(at + 1);
  if (!query.startsWith("cursor=")) throw new TypeError("the stopped instances take a cursor alone");
  return { cursor: requireCursor(query.slice("cursor=".length), "cursor") };
}

/** Opaque to its reader, and in letters that a path takes as they are. */
function requireCursor(value: unknown, label: string): string {
  if (typeof value !== "string" || !/^v1\.[A-Za-z0-9_-]+$/u.test(value)) throw new TypeError(`${label} is no cursor of the stopped instances`);
  return value;
}

export function decodePublicStoppedInstances(value: unknown): PublicStoppedInstances {
  const label = "stopped instances";
  requireObject(value, label);
  const unnamed = requireListKeys(value, label, ["count", "everyInstance", "named", "nextCursor"]);
  const count = requireNonnegativeSafeInteger(readOwn(value, "count"), `${label}.count`);
  const items = readOwn(value, "named");
  if (!Array.isArray(items) || items.length + (unnamed.unnamed ?? 0) > Math.min(count, maximumNamedStoppedInstances)) throw new TypeError(`${label}.named names more than it counts or may name`);
  const everyInstance = readOwn(value, "everyInstance");
  if (typeof everyInstance !== "boolean") throw new TypeError(`${label}.everyInstance must be a boolean`);
  const named = items.map((item: unknown, index) => decodeStoppedInstance(item, `${label}.named[${index}]`));
  if (named.some(({ noticedAt }, index) => index > 0 && named[index - 1]!.noticedAt < noticedAt)) throw new TypeError(`${label}.named must begin with the one noticed last`);
  const next = readOwn(value, "nextCursor");
  return { count, named, ...unnamed, nextCursor: next === null ? null : requireCursor(next, `${label}.nextCursor`), everyInstance };
}

export function decodeStoppedInstancesApiResponse(
  value: unknown,
): PublicStoppedInstances | PublicApiErrorResponse<typeof StoppedInstancesApiErrorCodes[number]> {
  return value !== null && typeof value === "object" && Object.hasOwn(value, "error")
    ? decodePublicApiErrorResponse(value, StoppedInstancesApiErrorCodes)
    : decodePublicStoppedInstances(value);
}

function decodeStoppedInstance(value: unknown, label: string): PublicStoppedInstance {
  requireObject(value, label);
  requireExactKeys(value, label, ["instance", "noticedAt", "stopReason", "stopped"]);
  const reason = readOwn(value, "stopReason");
  const { stopped, stopReason } = decodeProcessStop(readOwn(value, "stopped"), reason === null ? undefined : reason, label);
  return {
    instance: decodePublicProcessInstanceIdentity(readOwn(value, "instance"), `${label}.instance`), stopped, stopReason: stopReason ?? null,
    noticedAt: decodeCanonicalUtcInstant(readOwn(value, "noticedAt"), `${label}.noticedAt`),
  };
}
