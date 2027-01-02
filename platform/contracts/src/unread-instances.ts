import {
  compareStrings,
  readOwn,
  requireExactKeys,
  requireNonnegativeSafeInteger,
  requireObject,
  requirePositiveSafeInteger,
} from "./decoder-primitives.js";
import { currentListSizes } from "./list-size.js";
import { decodePublicProcessInstanceIdentity } from "./process-instance-identity-decoder.js";
import type { PublicProcessInstanceIdentity } from "./process-instances.js";
import { UndecodableValueError } from "./undecodable-value-error.js";

/** Why a list lacks an open instance, or may lack a part of what it has. */
export const UnreadCause = {
  /**
   * The instance was registered after the list was read, or an operator did something with it after it was read: a Retry, a
   * Cancel or the release of a held step. One of the next readings asks for it. What was read before is in the list, without what
   * the action ended, and each entry says that it may be over.
   */
  NotReadYet: "notReadYet",
  /**
   * One of its tasks was completed after it was read, and nothing else was done with it. The list has everything else that was read of
   * it. This happens all the time where people work, so it has a cause of its own.
   */
  TaskCompleted: "taskCompleted",
  /** The engine did not answer. */
  Unanswered: "unanswered",
  /** The engine does not know the instance. */
  Unknown: "unknown",
  /** The engine answered with what does not follow its contract, or the platform cannot use or store what it has of the instance. */
  Unreadable: "unreadable",
} as const;

export type UnreadCause = typeof UnreadCause[keyof typeof UnreadCause];

/** The causes that only mean that a reading is to come. The others are failures. */
export type AwaitedReading = typeof UnreadCause.NotReadYet | typeof UnreadCause.TaskCompleted;

export function isFailedReading(cause: UnreadCause): cause is Exclude<UnreadCause, AwaitedReading> {
  return cause !== UnreadCause.NotReadYet && cause !== UnreadCause.TaskCompleted;
}

/**
 * One open instance a list lacks. `sinceEpochMs` is its first failed reading after the last good one, for one that something was
 * done with the last reading before, and for one that was never read the time the list is from.
 */
export type PublicUnreadInstance = Readonly<{
  hostingInstance: PublicProcessInstanceIdentity;
  cause: UnreadCause;
  sinceEpochMs: number;
}>;

export type PublicUnreadCause = Readonly<{
  cause: UnreadCause;
  /** A number above `currentListSizes.countedInstances` says only that there are more, and not how many. */
  processInstances: number;
  sinceEpochMs: number;
}>;

/**
 * What a list lacks. A list that carries it is incomplete, so neither its length nor its emptiness is a total. The causes
 * are for every reader of the list; the instances are named only where the reader may see every instance, and only those whose
 * reading failed, at most `currentListSizes.namedInstances` of them. Named are those that failed the longest ago, and
 * `omittedInstances` counts the others. `unnamed` counts those of the unreadable ones whose own registration is damaged, so
 * that nobody can say which they are. Both counts are present exactly when there are any, and only for a reader who is told
 * the names.
 */
export type PublicUnreadInstances = Readonly<{
  causes: readonly [PublicUnreadCause, ...PublicUnreadCause[]];
  instances?: readonly [PublicUnreadInstance, ...PublicUnreadInstance[]];
  omittedInstances?: number;
  unnamed?: number;
}>;

/**
 * The note of a list, `null` where every open instance was read. `unnamedSinceEpochMs` has one time for each instance without a name, and `counted`
 * what somebody else has counted of the causes that only mean that a reading is to come, since nobody names those instances.
 */
export function publicUnreadInstances(
  unread: readonly PublicUnreadInstance[],
  unnamedSinceEpochMs: readonly number[] = [],
  counted: readonly (PublicUnreadCause & Readonly<{ cause: AwaitedReading }>)[] = [],
): PublicUnreadInstances | null {
  const failed = unread.filter(({ cause }) => isFailedReading(cause));
  const instances = failed.toSorted((left, right) => left.sinceEpochMs - right.sinceEpochMs || compareUnread(left, right))
    .slice(0, currentListSizes.namedInstances).toSorted(compareUnread);
  const omitted = failed.length - instances.length;
  const each = [...unread, ...unnamedSinceEpochMs.map((sinceEpochMs) => ({ cause: UnreadCause.Unreadable, sinceEpochMs }))].map(({ cause, sinceEpochMs }) => ({ cause, processInstances: 1, sinceEpochMs }));
  const causes = causesOf([...each, ...counted]);
  if (!isNonempty(causes)) return null;
  return {
    causes,
    ...(isNonempty(instances) ? { instances } : {}),
    ...(omitted === 0 ? {} : { omittedInstances: omitted }),
    ...(unnamedSinceEpochMs.length === 0 ? {} : { unnamed: unnamedSinceEpochMs.length }),
  };
}

export function decodePublicUnreadInstances(value: unknown, label: string): PublicUnreadInstances {
  requireObject(value, label);
  const named = Object.hasOwn(value, "instances");
  const omits = Object.hasOwn(value, "omittedInstances");
  const lacksNames = Object.hasOwn(value, "unnamed");
  requireExactKeys(value, label, ["causes", ...(named ? ["instances"] : []), ...(omits ? ["omittedInstances"] : []), ...(lacksNames ? ["unnamed"] : [])]);
  const causes = decodeItems(readOwn(value, "causes"), `${label}.causes`, decodePublicUnreadCause);
  if (!isNonempty(causes) || !isStrictlyAscending(causes, (left, right) => compareStrings(left.cause, right.cause))) {
    throw new UndecodableValueError(`${label}.causes must be nonempty, in canonical strict ascending order`);
  }
  if (!named && !omits && !lacksNames) return { causes };
  const omittedInstances = omits ? requirePositiveSafeInteger(readOwn(value, "omittedInstances"), `${label}.omittedInstances`) : 0;
  const unnamed = lacksNames ? requirePositiveSafeInteger(readOwn(value, "unnamed"), `${label}.unnamed`) : 0;
  const instances = named ? decodeItems(readOwn(value, "instances"), `${label}.instances`, decodePublicUnreadInstance) : [];
  if (isNonempty(instances) !== named || (omits && !named) || !isStrictlyAscending(instances, compareUnread) || !agree(causes, instances, unnamed, omittedInstances)) {
    throw new UndecodableValueError(`${label}.instances must be in canonical strict ascending order and agree with the causes`);
  }
  return { causes, ...(isNonempty(instances) ? { instances } : {}), ...(omits ? { omittedInstances } : {}), ...(lacksNames ? { unnamed } : {}) };
}

/**
 * Whether the causes of failed readings count exactly the named instances, `unnamed` unreadable ones and `omitted` ones, of
 * which nothing else tells the cause and the time.
 */
function agree(causes: readonly PublicUnreadCause[], instances: readonly PublicUnreadInstance[], unnamed: number, omitted: number): boolean {
  const failed = causes.filter(({ cause }) => isFailedReading(cause));
  if (failed.reduce((sum, { processInstances }) => sum + processInstances, 0) !== instances.length + unnamed + omitted) return false;
  if (unnamed > 0 && !failed.some(({ cause }) => cause === UnreadCause.Unreadable)) return false;
  if (!instances.every((instance) => failed.some(({ cause }) => cause === instance.cause))) return false;
  return failed.every(({ cause, processInstances, sinceEpochMs }) => {
    const times = instances.filter((instance) => instance.cause === cause).map((instance) => instance.sinceEpochMs);
    const known = times.length + (cause === UnreadCause.Unreadable ? unnamed : 0);
    const first = Math.min(...times);
    return known <= processInstances && first >= sinceEpochMs && (first === sinceEpochMs || times.length < processInstances);
  });
}

export function decodeUnreadCause(value: unknown, label: string): UnreadCause {
  const cause = Object.values(UnreadCause).find((known) => known === value);
  if (cause === undefined) throw new UndecodableValueError(`${label} is not a known cause`);
  return cause;
}

function decodePublicUnreadCause(value: object, label: string): PublicUnreadCause {
  requireExactKeys(value, label, ["cause", "processInstances", "sinceEpochMs"]);
  return {
    cause: decodeUnreadCause(readOwn(value, "cause"), `${label}.cause`),
    processInstances: requirePositiveSafeInteger(readOwn(value, "processInstances"), `${label}.processInstances`),
    sinceEpochMs: requireNonnegativeSafeInteger(readOwn(value, "sinceEpochMs"), `${label}.sinceEpochMs`),
  };
}

function decodePublicUnreadInstance(value: object, label: string): PublicUnreadInstance {
  requireExactKeys(value, label, ["cause", "hostingInstance", "sinceEpochMs"]);
  return {
    hostingInstance: decodePublicProcessInstanceIdentity(readOwn(value, "hostingInstance"), `${label}.hostingInstance`),
    cause: decodeUnreadCause(readOwn(value, "cause"), `${label}.cause`),
    sinceEpochMs: requireNonnegativeSafeInteger(readOwn(value, "sinceEpochMs"), `${label}.sinceEpochMs`),
  };
}

function decodeItems<Item>(value: unknown, label: string, decode: (value: object, label: string) => Item): readonly Item[] {
  if (!Array.isArray(value)) throw new UndecodableValueError(`${label} must be an array`);
  return Array.from(value, (item: unknown, index) => {
    const itemLabel = `${label}[${index}]`;
    requireObject(item, itemLabel);
    return decode(item, itemLabel);
  });
}

/** One entry for each cause that any of `parts` has. */
function causesOf(parts: readonly PublicUnreadCause[]): readonly PublicUnreadCause[] {
  return Object.values(UnreadCause).toSorted(compareStrings).flatMap((cause) => {
    const same = parts.filter((item) => item.cause === cause);
    return same.length === 0 ? [] : [{
      cause, processInstances: same.reduce((sum, { processInstances }) => sum + processInstances, 0), sinceEpochMs: same.reduce((first, { sinceEpochMs }) => Math.min(first, sinceEpochMs), Infinity),
    }];
  });
}

function compareUnread(left: PublicUnreadInstance, right: PublicUnreadInstance): number {
  return compareStrings(left.hostingInstance.processInstanceId, right.hostingInstance.processInstanceId);
}

function isStrictlyAscending<Item>(items: readonly Item[], compare: (left: Item, right: Item) => number): boolean {
  return items.every((item, index) => index === 0 || compare(items[index - 1]!, item) < 0);
}

function isNonempty<Item>(items: readonly Item[]): items is readonly [Item, ...Item[]] {
  return items.length > 0;
}
