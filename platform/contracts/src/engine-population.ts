import type { DeepReadonly } from "@bpmn-lean/contract-types";

import { readOwn, requireExactKeys, requireNonemptyString, requireObject } from "./decoder-primitives.js";
import { decodePublicApiErrorResponse } from "./definition-decoders.js";
import { decodeCanonicalUtcInstant } from "./definition-schedule-decoders.js";
import { PublicApiErrorCode, type PublicApiErrorResponse } from "./definitions.js";

/** What the platform finds at the engine's address, held against the engine it knows. */
export const EnginePopulationLook = {
  /** The engine it knows, or a copy of it. */
  Same: "same",
  /** An engine that runs under the same address and is not the one it knows. */
  Other: "other",
  /** Temporal holds no engine there. */
  Absent: "absent",
  /** The engine there has ended. */
  Ended: "ended",
  /** Nothing was answered, so nothing is known at the moment. */
  Unanswered: "unanswered",
} as const;

export type EnginePopulationLook = typeof EnginePopulationLook[keyof typeof EnginePopulationLook];

/** The engine the platform's store belongs to. `known` is `null` while it never met one. */
export type PublicEnginePopulation = DeepReadonly<{
  look: EnginePopulationLook;
  namespace: string;
  taskQueue: string;
  known: {
    /** The first Run of the engine's ingress in Temporal, which no other engine has. */
    firstRunId: string;
    recordedAt: string;
    /** Since when it is found without another finding between, `null` where the last answer was another one. */
    sameSince: string | null;
    /** The start of the ingress's Run that was the present one when the engine was seen at its furthest, at `seenAt`. */
    runStartedAt: string;
    seenAt: string;
    /** Since when Temporal shows an older state of the engine than that, `null` while it does not. */
    olderSince: string | null;
  } | null;
}>;

export const EnginePopulationApiErrorCodes = [
  PublicApiErrorCode.InvalidRequest,
  PublicApiErrorCode.MethodNotAllowed,
  PublicApiErrorCode.Forbidden,
  PublicApiErrorCode.InternalFailure,
] as const;

const enginePopulationBasePath = "/api/v1/engine-population";

export function enginePopulationPath(): string {
  return enginePopulationBasePath;
}

/** Whether the path is this resource's; a query on it is refused. */
export function matchEnginePopulationPath(pathAndQuery: string): boolean {
  const [pathname, query] = pathAndQuery.split("?", 2);
  if (pathname !== enginePopulationBasePath) return false;
  if (query !== undefined) throw new TypeError("the engine population takes no query");
  return true;
}

const looks: readonly EnginePopulationLook[] = Object.values(EnginePopulationLook);

export function decodePublicEnginePopulation(value: unknown): PublicEnginePopulation {
  const label = "engine population";
  requireObject(value, label);
  requireExactKeys(value, label, ["known", "look", "namespace", "taskQueue"]);
  const look = looks.find((one) => one === readOwn(value, "look"));
  if (look === undefined) throw new TypeError(`${label}.look is not public`);
  const known = decodeKnown(readOwn(value, "known"), `${label}.known`);
  const found = look === EnginePopulationLook.Same;
  if (known === null ? found || look === EnginePopulationLook.Other
    : look !== EnginePopulationLook.Unanswered && (known.sameSince !== null) !== found) {
    throw new TypeError(`${label}.look contradicts what is known`);
  }
  return {
    look, known,
    namespace: requireNonemptyString(readOwn(value, "namespace"), `${label}.namespace`),
    taskQueue: requireNonemptyString(readOwn(value, "taskQueue"), `${label}.taskQueue`),
  };
}

export function decodeEnginePopulationApiResponse(
  value: unknown,
): PublicEnginePopulation | PublicApiErrorResponse<typeof EnginePopulationApiErrorCodes[number]> {
  return value !== null && typeof value === "object" && Object.hasOwn(value, "error")
    ? decodePublicApiErrorResponse(value, EnginePopulationApiErrorCodes)
    : decodePublicEnginePopulation(value);
}

function decodeKnown(value: unknown, label: string): PublicEnginePopulation["known"] {
  if (value === null) return null;
  requireObject(value, label);
  requireExactKeys(value, label, ["firstRunId", "olderSince", "recordedAt", "runStartedAt", "sameSince", "seenAt"]);
  const instant = (key: string): string => decodeCanonicalUtcInstant(readOwn(value, key), `${label}.${key}`);
  const instantOrNull = (key: string): string | null => readOwn(value, key) === null ? null : instant(key);
  return {
    firstRunId: requireNonemptyString(readOwn(value, "firstRunId"), `${label}.firstRunId`),
    recordedAt: instant("recordedAt"), sameSince: instantOrNull("sameSince"),
    runStartedAt: instant("runStartedAt"), seenAt: instant("seenAt"), olderSince: instantOrNull("olderSince"),
  };
}
