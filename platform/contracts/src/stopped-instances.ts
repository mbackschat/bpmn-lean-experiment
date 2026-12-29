import type { DeepReadonly } from "@bpmn-lean/contract-types";

import { readOwn, requireExactKeys, requireNonnegativeSafeInteger, requireObject } from "./decoder-primitives.js";
import { decodePublicApiErrorResponse } from "./definition-decoders.js";
import { PublicApiErrorCode, type PublicApiErrorResponse } from "./definitions.js";
import { decodeProcessStop } from "./execution-publication-decoders.js";
import type { ProcessStop, ProcessStopReason } from "./execution-publications.js";
import { decodePublicProcessInstanceIdentity } from "./process-instance-decoders.js";
import type { PublicProcessInstanceIdentity } from "./process-instances.js";

/** How many stopped instances are named at most. */
export const maximumNamedStoppedInstances = 50;

/** How many of the newest instances are searched for them, over all definition versions with a stopped one. */
export const searchedStoppedInstances = 10_000;

/** `stopReason` is `null` where the engine gave none, where the platform read the stop before it kept reasons, and for every other `stopped`. */
export type PublicStoppedInstance = DeepReadonly<{
  instance: PublicProcessInstanceIdentity;
  stopped: ProcessStop;
  stopReason: ProcessStopReason | null;
}>;

/** The instances that go on no more although their Process did not end, since the platform began. */
export type PublicStoppedInstances = DeepReadonly<{
  count: number;
  /** The ones that were found, the instance that began last first; `count` may tell of more. */
  named: PublicStoppedInstance[];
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

export function stoppedInstancesPath(): string {
  return stoppedInstancesBasePath;
}

/** Whether the path is the collection's; a query on it is refused. */
export function matchStoppedInstancesPath(pathAndQuery: string): boolean {
  const [pathname, query] = pathAndQuery.split("?", 2);
  if (pathname !== stoppedInstancesBasePath) return false;
  if (query !== undefined) throw new TypeError("the stopped instances take no query");
  return true;
}

export function decodePublicStoppedInstances(value: unknown): PublicStoppedInstances {
  const label = "stopped instances";
  requireObject(value, label);
  requireExactKeys(value, label, ["count", "everyInstance", "named"]);
  const count = requireNonnegativeSafeInteger(readOwn(value, "count"), `${label}.count`);
  const items = readOwn(value, "named");
  if (!Array.isArray(items) || items.length > Math.min(count, maximumNamedStoppedInstances)) throw new TypeError(`${label}.named names more than it counts or may name`);
  const everyInstance = readOwn(value, "everyInstance");
  if (typeof everyInstance !== "boolean") throw new TypeError(`${label}.everyInstance must be a boolean`);
  return { count, named: items.map((item: unknown, index) => decodeStoppedInstance(item, `${label}.named[${index}]`)), everyInstance };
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
  requireExactKeys(value, label, ["instance", "stopReason", "stopped"]);
  const reason = readOwn(value, "stopReason");
  const { stopped, stopReason } = decodeProcessStop(readOwn(value, "stopped"), reason === null ? undefined : reason, label);
  return { instance: decodePublicProcessInstanceIdentity(readOwn(value, "instance"), `${label}.instance`), stopped, stopReason: stopReason ?? null };
}
