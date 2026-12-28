import type { DeepReadonly } from "@bpmn-lean/contract-types";

import { compareStrings, readOwn, requireExactKeys, requireNonnegativeSafeInteger, requireObject } from "./decoder-primitives.js";
import { decodeCanonicalUtcInstant } from "./definition-schedule-decoders.js";
import { PublicApiErrorCode, type PublicApiErrorResponse } from "./definitions.js";
import { decodePublicApiErrorResponse } from "./definition-decoders.js";
import { decodePublicProcessInstanceIdentity } from "./process-instance-decoders.js";
import type { PublicProcessInstanceIdentity } from "./process-instances.js";

/** How the first failed attempt of the engine at a step ended; what became of the later ones is not told. */
export const FailingInstanceReason = {
  Failed: "failed",
  /** The engine's Worker took the step and gave no result in time. */
  NotFinished: "notFinished",
  /** The release of the engine that took the step cannot continue what an earlier one began. */
  OtherRelease: "otherRelease",
} as const;

export type FailingInstanceReason = typeof FailingInstanceReason[keyof typeof FailingInstanceReason];

/** An instance whose step the engine itself fails to carry out, at least five times in a row. */
export type PublicFailingInstance = DeepReadonly<{
  instance: PublicProcessInstanceIdentity;
  /** Whether its start was not confirmed yet, so no list of instances shows it. */
  start: boolean;
  reason: FailingInstanceReason;
  /** Since when the step waits to be carried out, `null` where it is not known. */
  since: string | null;
}>;

/**
 * The instances the engine fails to carry on, the longest waiting first and those without a time last. `unnamed` counts the
 * ones of which the platform knows no instance, as an unconfirmed Message start; `more` says that there are others beyond these.
 */
export type PublicFailingInstances = DeepReadonly<{
  instances: PublicFailingInstance[];
  unnamed: number;
  more: boolean;
}>;

export const FailingInstancesApiErrorCodes = [
  PublicApiErrorCode.InvalidRequest,
  PublicApiErrorCode.MethodNotAllowed,
  PublicApiErrorCode.Forbidden,
  PublicApiErrorCode.InternalFailure,
] as const;

const failingInstancesBasePath = "/api/v1/failing-instances";

export function failingInstancesPath(): string {
  return failingInstancesBasePath;
}

/** Whether the path is the collection's; a query on it is refused. */
export function matchFailingInstancesPath(pathAndQuery: string): boolean {
  const [pathname, query] = pathAndQuery.split("?", 2);
  if (pathname !== failingInstancesBasePath) return false;
  if (query !== undefined) throw new TypeError("the failing instances take no query");
  return true;
}

// Canonical instants compare as text in the order of time.
export function compareFailingInstances(left: PublicFailingInstance, right: PublicFailingInstance): number {
  return Number(left.since === null) - Number(right.since === null) || compareStrings(left.since ?? "", right.since ?? "") ||
    compareStrings(left.instance.processInstanceId, right.instance.processInstanceId);
}

export function decodePublicFailingInstances(value: unknown): PublicFailingInstances {
  const label = "failing instances";
  requireObject(value, label);
  requireExactKeys(value, label, ["instances", "more", "unnamed"]);
  const items = readOwn(value, "instances");
  if (!Array.isArray(items)) throw new TypeError(`${label}.instances must be an array`);
  const instances = Array.from(items, (item: unknown, index) => decodeFailingInstance(item, `${label}.instances[${index}]`));
  if (instances.some((instance, index) => index > 0 && compareFailingInstances(instances[index - 1]!, instance) >= 0)) {
    throw new TypeError(`${label}.instances must begin with the longest wait, in canonical strict order`);
  }
  return {
    instances,
    unnamed: requireNonnegativeSafeInteger(readOwn(value, "unnamed"), `${label}.unnamed`),
    more: requireBoolean(readOwn(value, "more"), `${label}.more`),
  };
}

export function decodeFailingInstancesApiResponse(
  value: unknown,
): PublicFailingInstances | PublicApiErrorResponse<typeof FailingInstancesApiErrorCodes[number]> {
  return value !== null && typeof value === "object" && Object.hasOwn(value, "error")
    ? decodePublicApiErrorResponse(value, FailingInstancesApiErrorCodes)
    : decodePublicFailingInstances(value);
}

function decodeFailingInstance(value: unknown, label: string): PublicFailingInstance {
  requireObject(value, label);
  requireExactKeys(value, label, ["instance", "reason", "since", "start"]);
  const reason = Object.values(FailingInstanceReason).find((known) => known === readOwn(value, "reason"));
  if (reason === undefined) throw new TypeError(`${label}.reason is not public`);
  const since = readOwn(value, "since");
  return {
    instance: decodePublicProcessInstanceIdentity(readOwn(value, "instance"), `${label}.instance`),
    start: requireBoolean(readOwn(value, "start"), `${label}.start`),
    reason,
    since: since === null ? null : decodeCanonicalUtcInstant(since, `${label}.since`),
  };
}

function requireBoolean(value: unknown, label: string): boolean {
  if (typeof value !== "boolean") throw new TypeError(`${label} must be a boolean`);
  return value;
}
