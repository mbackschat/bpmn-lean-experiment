import type { DeepReadonly } from "@bpmn-lean/contract-types";

import { readOwn, requireExactKeys, requireNonnegativeSafeInteger, requireObject, requirePositiveSafeInteger } from "./decoder-primitives.js";
import { decodeCanonicalUtcInstant } from "./definition-schedule-decoders.js";
import { decodePublicApiErrorResponse } from "./definition-decoders.js";
import { PublicApiErrorCode, type PublicApiErrorResponse } from "./definitions.js";

/** The highest number the platform counts to here; it stands for itself and for every higher one. */
export const maximumCountedHistories = 10_000;

/** What is taken where Temporal does not tell for how long it keeps an ended Run: the shortest time it can be set to. */
export const assumedRetentionMs = 86_400_000;

/** The histories that lack steps for good, and those that may come to lack some. Counts alone: a long outage puts every instance here. */
export type PublicHistoryLosses = DeepReadonly<{
  /** Instances of which the platform can no longer reach some steps; ended ones count too. */
  withGap: number;
  /** `null` where the platform does not store when it read a history, as in local mode. */
  atRisk: {
    /** Instances not known to have ended whose history was last read whole longer ago than half the retention period. */
    instances: number;
    /** When the one of them that waits longest was last read whole, `null` for none and where nobody knows it. */
    oldestReadAt: string | null;
  } | null;
  /** For how long Temporal keeps an ended Run, `null` where it did not tell it and `assumedRetentionMs` was taken. */
  retentionMs: number | null;
}>;

export const HistoryLossesApiErrorCodes = [
  PublicApiErrorCode.InvalidRequest,
  PublicApiErrorCode.MethodNotAllowed,
  PublicApiErrorCode.Forbidden,
  PublicApiErrorCode.InternalFailure,
] as const;

const historyLossesBasePath = "/api/v1/history-losses";

export function historyLossesPath(): string {
  return historyLossesBasePath;
}

/** Whether the path is this resource's; a query on it is refused. */
export function matchHistoryLossesPath(pathAndQuery: string): boolean {
  const [pathname, query] = pathAndQuery.split("?", 2);
  if (pathname !== historyLossesBasePath) return false;
  if (query !== undefined) throw new TypeError("the history losses take no query");
  return true;
}

export function decodePublicHistoryLosses(value: unknown): PublicHistoryLosses {
  const label = "history losses";
  requireObject(value, label);
  requireExactKeys(value, label, ["atRisk", "retentionMs", "withGap"]);
  const retentionMs = readOwn(value, "retentionMs");
  return {
    withGap: requireCount(readOwn(value, "withGap"), `${label}.withGap`),
    atRisk: decodeAtRisk(readOwn(value, "atRisk"), `${label}.atRisk`),
    retentionMs: retentionMs === null ? null : requirePositiveSafeInteger(retentionMs, `${label}.retentionMs`),
  };
}

export function decodeHistoryLossesApiResponse(
  value: unknown,
): PublicHistoryLosses | PublicApiErrorResponse<typeof HistoryLossesApiErrorCodes[number]> {
  return value !== null && typeof value === "object" && Object.hasOwn(value, "error")
    ? decodePublicApiErrorResponse(value, HistoryLossesApiErrorCodes)
    : decodePublicHistoryLosses(value);
}

function decodeAtRisk(value: unknown, label: string): PublicHistoryLosses["atRisk"] {
  if (value === null) return null;
  requireObject(value, label);
  requireExactKeys(value, label, ["instances", "oldestReadAt"]);
  const instances = requireCount(readOwn(value, "instances"), `${label}.instances`);
  const oldestReadAt = readOwn(value, "oldestReadAt");
  if (instances === 0 && oldestReadAt !== null) throw new TypeError(`${label}.oldestReadAt belongs to no instance`);
  return { instances, oldestReadAt: oldestReadAt === null ? null : decodeCanonicalUtcInstant(oldestReadAt, `${label}.oldestReadAt`) };
}

function requireCount(value: unknown, label: string): number {
  const count = requireNonnegativeSafeInteger(value, label);
  if (count > maximumCountedHistories) throw new TypeError(`${label} is higher than the platform counts`);
  return count;
}
