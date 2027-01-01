import type { DeepReadonly } from "@bpmn-lean/contract-types";

import { readOwn, requireExactKeys, requireListKeys, requireNonnegativeSafeInteger, requireObject, requirePositiveSafeInteger } from "./decoder-primitives.js";
import { decodeCanonicalUtcInstant } from "./canonical-instant.js";
import { decodePublicApiErrorResponse } from "./definition-decoders.js";
import { PublicApiErrorCode, type PublicApiErrorResponse } from "./definitions.js";
import { decodePublicProcessInstanceIdentity } from "./process-instance-identity-decoder.js";
import type { PublicProcessInstanceIdentity } from "./process-instances.js";
import { requireBoolean } from "./work-task-snapshot-decoders.js";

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
  /** How many would stand among `first` and cannot be named because their record cannot be read; absent without any. */
  unnamed?: number;
}>;

/** An index of the database that holds fewer entries than its table, so that each look that finds entries by it can lack some without a mark. */
export type ActionHistoryIndexLoss = Readonly<{
  /** Both with their schema, as `REINDEX TABLE` takes them. */
  index: string;
  table: string;
  /** How many entries it lacks, `null` where the database cannot read it or does not use it. */
  entries: number | null;
}>;

/** Before both action histories were checked once, `checkedAt` is null and there is only whether the first check is long overdue, also one that never began. */
export type PublicActionHistoryCheck = Readonly<{ checkedAt: null; isLate: boolean }> | Readonly<{
  checkedAt: string;
  /** Whether a day went by without a check. */
  isLate: boolean;
  /** Whether the two records of each action could be compared. If not, nobody knows how far one of them goes, and the numbers are what was found until then. */
  isCompared: boolean;
  entries: number;
  damaged: number;
  missing: number;
  /** How many of these the history marks only where a page reaches them: those beyond the first 1,000 that the check names. */
  unmarked: number;
  indexLosses: readonly ActionHistoryIndexLoss[];
  /** The tables, with their schema, of which the check could not count some index, because the database cannot read an entry of the table. Nobody knows whether these indexes lack entries. */
  uncountedTables: readonly string[];
}>;

/** The histories that lack steps, those that may come to lack some, and those that are not read on. */
export type PublicHistoryLosses = DeepReadonly<{
  /** Instances of which the platform can no longer reach some steps, the gap noticed last first; ended ones count too. */
  withGap: PublicHistoryInstances;
  /** What only recovery Workers have, so `null` in local mode. An instance is in both only where its steps alone were given up. */
  recovery: {
    /** A number alone, since a long outage puts every running instance here. */
    atRisk: {
      /** Instances that the engine knows, as far as anybody asked, and whose history was last read whole longer ago than half the retention period. */
      instances: number;
      /** When the one of them that waits longest was last read whole, `null` for none and where nobody knows it. */
      oldestReadAt: string | null;
    };
    /** Instances whose execution or steps the platform reads no further, because they contradict what is stored or cannot be read; the newest instance first. */
    givenUp: PublicHistoryInstances;
    /** What the daily check of the action history found last. */
    actionHistory: PublicActionHistoryCheck;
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
    withGap: decodePublicHistoryInstances(readOwn(value, "withGap"), `${label}.withGap`),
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

export function decodePublicHistoryInstances(value: unknown, label: string): PublicHistoryInstances {
  requireObject(value, label);
  const unnamed = requireListKeys(value, label, ["count", "first"]);
  const count = requireCount(readOwn(value, "count"), `${label}.count`);
  const first = readOwn(value, "first");
  if (!Array.isArray(first) || first.length + (unnamed.unnamed ?? 0) !== Math.min(count, maximumNamedHistories)) throw new TypeError(`${label}.first does not name the instances it counts`);
  return { count, first: first.map((instance: unknown, index) => decodePublicProcessInstanceIdentity(instance, `${label}.first[${index}]`)), ...unnamed };
}

function decodeRecovery(value: unknown, label: string): PublicHistoryLosses["recovery"] {
  if (value === null) return null;
  requireObject(value, label);
  requireExactKeys(value, label, ["actionHistory", "atRisk", "givenUp"]);
  return {
    atRisk: decodeAtRisk(readOwn(value, "atRisk"), `${label}.atRisk`),
    givenUp: decodePublicHistoryInstances(readOwn(value, "givenUp"), `${label}.givenUp`),
    actionHistory: decodeActionHistoryCheck(readOwn(value, "actionHistory"), `${label}.actionHistory`),
  };
}

function decodeActionHistoryCheck(value: unknown, label: string): PublicActionHistoryCheck {
  requireObject(value, label);
  const isLate = requireBoolean(readOwn(value, "isLate"), `${label}.isLate`);
  if (readOwn(value, "checkedAt") === null) {
    requireExactKeys(value, label, ["checkedAt", "isLate"]);
    return { checkedAt: null, isLate };
  }
  requireExactKeys(value, label, ["checkedAt", "damaged", "entries", "indexLosses", "isCompared", "isLate", "missing", "uncountedTables", "unmarked"]);
  const [entries, damaged, missing, unmarked] = (["entries", "damaged", "missing", "unmarked"] as const)
    .map((key) => requireNonnegativeSafeInteger(readOwn(value, key), `${label}.${key}`)) as [number, number, number, number];
  if (damaged + missing > entries || unmarked > damaged + missing) throw new TypeError(`${label} counts more damage than there can be`);
  return {
    checkedAt: decodeCanonicalUtcInstant(readOwn(value, "checkedAt"), `${label}.checkedAt`),
    isLate, isCompared: requireBoolean(readOwn(value, "isCompared"), `${label}.isCompared`),
    entries, damaged, missing, unmarked, indexLosses: decodeIndexLosses(readOwn(value, "indexLosses"), `${label}.indexLosses`),
    uncountedTables: decodeTables(readOwn(value, "uncountedTables"), `${label}.uncountedTables`),
  };
}

function decodeIndexLosses(value: unknown, label: string): readonly ActionHistoryIndexLoss[] {
  if (!Array.isArray(value)) throw new TypeError(`${label} must be an array`);
  return value.map((loss: unknown, position) => {
    const at = `${label}[${position}]`;
    requireObject(loss, at);
    requireExactKeys(loss, at, ["entries", "index", "table"]);
    const [index, table] = ["index", "table"].map((key) => requireRelation(readOwn(loss, key), `${at}.${key}`)) as [string, string];
    const entries = readOwn(loss, "entries");
    return { index, table, entries: entries === null ? null : requirePositiveSafeInteger(entries, `${at}.entries`) };
  });
}

function decodeTables(value: unknown, label: string): readonly string[] {
  if (!Array.isArray(value)) throw new TypeError(`${label} must be an array`);
  return value.map((name: unknown, position) => requireRelation(name, `${label}[${position}]`));
}

function requireRelation(name: unknown, label: string): string {
  if (typeof name !== "string" || !/^[a-z_]+\.[a-z_]+$/u.test(name)) throw new TypeError(`${label} is no name`);
  return name;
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
