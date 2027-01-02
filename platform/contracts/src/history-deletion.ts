import type { DeepReadonly } from "@bpmn-lean/contract-types";

import { decodeCanonicalUtcInstant } from "./canonical-instant.js";
import { readOwn, requireArray, requireExactKeys, requireNonemptyString, requireNonnegativeSafeInteger, requireObject, requirePositiveSafeInteger } from "./decoder-primitives.js";
import { decodePublicApiErrorResponse } from "./definition-decoders.js";
import { PublicApiErrorCode, type PublicApiErrorResponse } from "./definitions.js";
import { maximumCountedHistories } from "./history-losses.js";
import { requireBoolean } from "./work-task-snapshot-decoders.js";

/** How many days a default can name at most, as in a model. */
export const maximumHistoryDays = 2_147_483_647;

/** How many changes of the setting an answer tells, the last one first. */
export const maximumNamedDeletionChanges = 20;

/** How many versions whose days were not understood, and how many whose file was not read, an answer names. */
export const maximumNamedDeletionVersions = 10;

/** How far ahead `dueSoon` looks. */
export const deletionSoonDays = 30;

/** The longest body of a change. */
export const historyDeletionBodyByteLimit = 1_024;

/** What somebody wants the deletion of ended instances to be. `defaultDays` is for the instances of versions whose model names no days, `null` keeps these. */
export type HistoryDeletionWish = Readonly<{ isOn: boolean; defaultDays: number | null }>;

/** Whether `next` lets instances go that stay by `before`. Only then a person is asked first, and the platform waits before it deletes anything. */
export function letsMoreGo(before: HistoryDeletionWish, next: HistoryDeletionWish): boolean {
  return next.isOn && (!before.isOn || (next.defaultDays !== null && (before.defaultDays === null || next.defaultDays < before.defaultDays)));
}

/** Ended instances that stay for one reason, and the first versions with such. One whose name is damaged is not named. */
export type PublicStayingInstances = DeepReadonly<{ instances: number; versions: { processId: string; version: number }[] }>;

/** One change of the setting. The last one is the setting; without any it is off and has no default. */
export type PublicHistoryDeletionChange = DeepReadonly<HistoryDeletionWish & {
  revision: number;
  actorId: string;
  changedAt: string;
  /** From when on ended instances may be deleted, `null` while it is off. */
  deletesFrom: string | null;
}>;

/** What a recovery Worker counted at `countedAt`. Each number stands for itself below `maximumCountedHistories`, and that one for every higher one, too. */
export type PublicHistoryDeletionCount = DeepReadonly<{
  countedAt: string;
  /** The change of the setting that it was made for, 0 for none. */
  revision: number;
  /** Ended instances past the days of their version, or past the default where the model names none. */
  due: number;
  /** Those that will be within `deletionSoonDays` more. */
  dueSoon: number;
  /** Ended instances that stay because their model names no days and there is no default. */
  withoutDays: number;
  /** Ended instances that stay because the days of their version were not understood. */
  notUnderstood: PublicStayingInstances;
  /** Ended instances that stay because nobody has read the file of their version for its days, or can read it. */
  notRead: PublicStayingInstances;
  /** Ended instances that stay because the platform neither has their whole history nor gave up the rest of it, so that they have no time of their end. */
  notWhole: number;
}>;

/** `null` where the platform keeps its data in local mode, which never deletes an instance. */
export type PublicHistoryDeletion = DeepReadonly<{
  deletion: {
    /** Whether this release can delete at all. Where it cannot, nobody can turn the deletion on. */
    canBeTurnedOn: boolean;
    changes: PublicHistoryDeletionChange[];
    /** `null` until a recovery Worker has counted for the first time. */
    counted: PublicHistoryDeletionCount | null;
  } | null;
}>;

export const HistoryDeletionApiErrorCodes = [
  PublicApiErrorCode.InvalidRequest,
  PublicApiErrorCode.MethodNotAllowed,
  PublicApiErrorCode.Forbidden,
  PublicApiErrorCode.InternalFailure,
] as const;

/** `conflict`: somebody else changed the setting since. `deletionNotAvailable`: the deletion cannot be turned on here. Neither changed anything. */
export const HistoryDeletionChangeApiErrorCodes = [
  ...HistoryDeletionApiErrorCodes,
  PublicApiErrorCode.UnsupportedMediaType,
  PublicApiErrorCode.PayloadTooLarge,
  PublicApiErrorCode.Conflict,
  PublicApiErrorCode.DeletionNotAvailable,
] as const;

const basePath = "/api/v1/history-deletion";
const changesPath = `${basePath}/changes/`;

export function historyDeletionPath(): string {
  return basePath;
}

/** Whether the path is this resource's; a query on it is refused. */
export function matchHistoryDeletionPath(pathAndQuery: string): boolean {
  const [pathname, query] = pathAndQuery.split("?", 2);
  if (pathname !== basePath) return false;
  if (query !== undefined) throw new TypeError("the history deletion takes no query");
  return true;
}

/** The change `revision`, which whoever makes it numbers one higher than the last one that they saw. */
export function historyDeletionChangePath(revision: number): string {
  return `${changesPath}${String(requirePositiveSafeInteger(revision, "revision"))}`;
}

/** The number of the change that the path names, `null` for another path. */
export function matchHistoryDeletionChangePath(pathAndQuery: string): number | null {
  if (!pathAndQuery.startsWith(changesPath)) return null;
  const text = pathAndQuery.slice(changesPath.length);
  if (!/^[1-9][0-9]*$/u.test(text)) throw new TypeError("the change is no number");
  return requirePositiveSafeInteger(Number(text), "revision");
}

export function decodeHistoryDeletionWish(value: unknown): HistoryDeletionWish {
  const label = "history deletion change request";
  requireObject(value, label);
  requireExactKeys(value, label, ["defaultDays", "isOn"]);
  return decodeWish(value, label);
}

export function decodePublicHistoryDeletionChange(value: unknown, label = "history deletion change"): PublicHistoryDeletionChange {
  requireObject(value, label);
  requireExactKeys(value, label, ["actorId", "changedAt", "defaultDays", "deletesFrom", "isOn", "revision"]);
  const wish = decodeWish(value, label);
  const deletesFrom = readOwn(value, "deletesFrom");
  if ((deletesFrom !== null) !== wish.isOn) throw new TypeError(`${label}.deletesFrom does not go with isOn`);
  return {
    ...wish,
    revision: requirePositiveSafeInteger(readOwn(value, "revision"), `${label}.revision`),
    actorId: requireNonemptyString(readOwn(value, "actorId"), `${label}.actorId`),
    changedAt: decodeCanonicalUtcInstant(readOwn(value, "changedAt"), `${label}.changedAt`),
    deletesFrom: deletesFrom === null ? null : decodeCanonicalUtcInstant(deletesFrom, `${label}.deletesFrom`),
  };
}

export function decodePublicHistoryDeletion(value: unknown): PublicHistoryDeletion {
  const label = "history deletion";
  requireObject(value, label);
  requireExactKeys(value, label, ["deletion"]);
  const deletion = readOwn(value, "deletion");
  if (deletion === null) return { deletion };
  requireObject(deletion, `${label}.deletion`);
  requireExactKeys(deletion, `${label}.deletion`, ["canBeTurnedOn", "changes", "counted"]);
  const counted = readOwn(deletion, "counted");
  const changes = requireArray(readOwn(deletion, "changes"), `${label}.changes`).map((change, index) => decodePublicHistoryDeletionChange(change, `${label}.changes[${index}]`));
  if (changes.length > maximumNamedDeletionChanges) throw new TypeError(`${label}.changes names too many`);
  if (changes.some(({ revision }, index) => index > 0 && revision !== changes[index - 1]!.revision - 1)) throw new TypeError(`${label}.changes are not in order`);
  return {
    deletion: {
      canBeTurnedOn: requireBoolean(readOwn(deletion, "canBeTurnedOn"), `${label}.canBeTurnedOn`), changes,
      counted: counted === null ? null : decodeCounted(counted, `${label}.counted`),
    },
  };
}

export function decodeHistoryDeletionApiResponse(value: unknown): PublicHistoryDeletion | PublicApiErrorResponse<typeof HistoryDeletionApiErrorCodes[number]> {
  return hasError(value) ? decodePublicApiErrorResponse(value, HistoryDeletionApiErrorCodes) : decodePublicHistoryDeletion(value);
}

export function decodeHistoryDeletionChangeApiResponse(
  value: unknown,
): PublicHistoryDeletionChange | PublicApiErrorResponse<typeof HistoryDeletionChangeApiErrorCodes[number]> {
  return hasError(value) ? decodePublicApiErrorResponse(value, HistoryDeletionChangeApiErrorCodes) : decodePublicHistoryDeletionChange(value);
}

function decodeWish(value: object, label: string): HistoryDeletionWish {
  const days = readOwn(value, "defaultDays");
  const defaultDays = days === null ? null : requireNonnegativeSafeInteger(days, `${label}.defaultDays`);
  if (defaultDays !== null && defaultDays > maximumHistoryDays) throw new TypeError(`${label}.defaultDays is higher than a model can name`);
  return { isOn: requireBoolean(readOwn(value, "isOn"), `${label}.isOn`), defaultDays };
}

function decodeCounted(value: unknown, label: string): PublicHistoryDeletionCount {
  requireObject(value, label);
  requireExactKeys(value, label, ["countedAt", "due", "dueSoon", "notRead", "notUnderstood", "notWhole", "revision", "withoutDays"]);
  const count = (of: object, key: string): number => {
    const counted = requireNonnegativeSafeInteger(readOwn(of, key), `${label}.${key}`);
    if (counted > maximumCountedHistories) throw new TypeError(`${label}.${key} is higher than the platform counts`);
    return counted;
  };
  const staying = (key: string): PublicStayingInstances => {
    const stay = readOwn(value, key);
    requireObject(stay, `${label}.${key}`);
    requireExactKeys(stay, `${label}.${key}`, ["instances", "versions"]);
    const instances = count(stay, "instances");
    const versions = requireArray(readOwn(stay, "versions"), `${label}.${key}.versions`).map((version, index) => {
      const at = `${label}.${key}.versions[${index}]`;
      requireObject(version, at);
      requireExactKeys(version, at, ["processId", "version"]);
      return { processId: requireNonemptyString(readOwn(version, "processId"), `${at}.processId`), version: requirePositiveSafeInteger(readOwn(version, "version"), `${at}.version`) };
    });
    if (versions.length > Math.min(instances, maximumNamedDeletionVersions)) throw new TypeError(`${label}.${key}.versions does not go with its instances`);
    return { instances, versions };
  };
  return {
    countedAt: decodeCanonicalUtcInstant(readOwn(value, "countedAt"), `${label}.countedAt`),
    revision: requireNonnegativeSafeInteger(readOwn(value, "revision"), `${label}.revision`),
    due: count(value, "due"), dueSoon: count(value, "dueSoon"), withoutDays: count(value, "withoutDays"), notUnderstood: staying("notUnderstood"), notRead: staying("notRead"), notWhole: count(value, "notWhole"),
  };
}

function hasError(value: unknown): boolean {
  return value !== null && typeof value === "object" && Object.hasOwn(value, "error");
}
