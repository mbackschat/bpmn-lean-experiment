import type { DeepReadonly } from "@bpmn-lean/contract-types";

import { readOwn, requireExactKeys, requireNonnegativeSafeInteger, requireObject, requirePositiveSafeInteger } from "./decoder-primitives.js";
import { decodeCanonicalUtcInstant } from "./definition-schedule-decoders.js";
import { decodePublicApiErrorResponse } from "./definition-decoders.js";
import { PublicApiErrorCode, type PublicApiErrorResponse } from "./definitions.js";
import { decodePublicProcessInstanceIdentity } from "./process-instance-decoders.js";
import type { PublicProcessInstanceIdentity } from "./process-instances.js";

/** The highest number the platform counts to here; it stands for itself and for every higher one. */
export const maximumCountedHistories = 10_000;

/** How many instances each list names at most. */
export const maximumNamedHistories = 50;

/** What is taken where Temporal does not tell for how long it keeps an ended Run: the shortest time it can be set to. */
export const assumedRetentionMs = 86_400_000;

/** How many instances there are, and the first `maximumNamedHistories` of them. */
export type PublicHistoryInstances = DeepReadonly<{
  count: number;
  first: PublicProcessInstanceIdentity[];
}>;

/** The histories that lack steps, those that may come to lack some, and those that are not read on. */
export type PublicHistoryLosses = DeepReadonly<{
  /** Instances of which the platform can no longer reach some steps, the gap noticed last first; ended ones count too. */
  withGap: PublicHistoryInstances;
  /** What only recovery Workers have, so `null` in local mode. An instance is in one of the three at most. */
  recovery: {
    /** A number alone, since a long outage puts every running instance here. */
    atRisk: {
      /** Instances not known to have ended whose history was last read whole longer ago than half the retention period. */
      instances: number;
      /** When the one of them that waits longest was last read whole, `null` for none and where nobody knows it. */
      oldestReadAt: string | null;
    };
    /** Instances the engine does not know, the one missed last first, and `since` when the first of all, `null` for none. They are asked for again and again. */
    unknown: { count: number; first: PublicProcessInstanceIdentity[]; since: string | null };
    /** Instances whose history the platform reads no further, because it contradicts what is stored; the newest instance first. */
    givenUp: PublicHistoryInstances;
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
  requireExactKeys(value, label, ["recovery", "retentionMs", "withGap"]);
  const retentionMs = readOwn(value, "retentionMs");
  return {
    withGap: decodeInstances(readOwn(value, "withGap"), `${label}.withGap`),
    recovery: decodeRecovery(readOwn(value, "recovery"), `${label}.recovery`),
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

function decodeUnknown(value: unknown, label: string): NonNullable<PublicHistoryLosses["recovery"]>["unknown"] {
  requireObject(value, label);
  requireExactKeys(value, label, ["count", "first", "since"]);
  const listed = decodeInstances({ count: readOwn(value, "count"), first: readOwn(value, "first") }, label);
  const since = readOwn(value, "since");
  if ((listed.count === 0) !== (since === null)) throw new TypeError(`${label}.since belongs to the instances`);
  return { ...listed, since: since === null ? null : decodeCanonicalUtcInstant(since, `${label}.since`) };
}

function decodeInstances(value: unknown, label: string): PublicHistoryInstances {
  requireObject(value, label);
  requireExactKeys(value, label, ["count", "first"]);
  const count = requireCount(readOwn(value, "count"), `${label}.count`);
  const first = readOwn(value, "first");
  if (!Array.isArray(first) || first.length !== Math.min(count, maximumNamedHistories)) throw new TypeError(`${label}.first does not name the instances it counts`);
  return { count, first: first.map((instance: unknown, index) => decodePublicProcessInstanceIdentity(instance, `${label}.first[${index}]`)) };
}

function decodeRecovery(value: unknown, label: string): PublicHistoryLosses["recovery"] {
  if (value === null) return null;
  requireObject(value, label);
  requireExactKeys(value, label, ["atRisk", "givenUp", "unknown"]);
  return {
    atRisk: decodeAtRisk(readOwn(value, "atRisk"), `${label}.atRisk`),
    unknown: decodeUnknown(readOwn(value, "unknown"), `${label}.unknown`),
    givenUp: decodeInstances(readOwn(value, "givenUp"), `${label}.givenUp`),
  };
}

function decodeAtRisk(value: unknown, label: string): NonNullable<PublicHistoryLosses["recovery"]>["atRisk"] {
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
