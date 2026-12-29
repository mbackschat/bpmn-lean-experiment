import {
  compareStrings,
  readOwn,
  requireExactKeys,
  requireNonnegativeSafeInteger,
  requireObject,
  requirePositiveSafeInteger,
} from "./decoder-primitives.js";
import { decodePublicProcessInstanceIdentity } from "./process-instance-decoders.js";
import type { PublicProcessInstanceIdentity } from "./process-instances.js";

/** Why a list lacks an open instance. */
export const UnreadCause = {
  /** The instance was registered after the list was read, and the next reading, which is under way, asks for it. */
  NotReadYet: "notReadYet",
  /** The engine did not answer. */
  Unanswered: "unanswered",
  /** The engine does not know the instance. */
  Unknown: "unknown",
  /** The engine answered with what does not follow its contract, or the platform cannot use or store what it has of the instance. */
  Unreadable: "unreadable",
} as const;

export type UnreadCause = typeof UnreadCause[keyof typeof UnreadCause];

/** One open instance a list lacks. `sinceEpochMs` is its first failed reading after the last good one, and for one not read yet the time the list is from. */
export type PublicUnreadInstance = Readonly<{
  hostingInstance: PublicProcessInstanceIdentity;
  cause: UnreadCause;
  sinceEpochMs: number;
}>;

export type PublicUnreadCause = Readonly<{
  cause: UnreadCause;
  processInstances: number;
  sinceEpochMs: number;
}>;

/**
 * What a list lacks. A list that carries it is incomplete, so neither its length nor its emptiness is a total. The causes
 * are for every reader of the list; the instances are named only where the reader may see every instance. `unnamed` counts
 * those of the unreadable ones whose own registration is damaged, so that nobody can say which they are; it is present
 * exactly when there are any, and only beside the names or in their place.
 */
export type PublicUnreadInstances = Readonly<{
  causes: readonly [PublicUnreadCause, ...PublicUnreadCause[]];
  instances?: readonly [PublicUnreadInstance, ...PublicUnreadInstance[]];
  unnamed?: number;
}>;

/** The note of a list, `null` where every open instance was read. `unnamedSinceEpochMs` has one time for each instance without a name. */
export function publicUnreadInstances(
  unread: readonly PublicUnreadInstance[],
  unnamedSinceEpochMs: readonly number[] = [],
): PublicUnreadInstances | null {
  const instances = unread.toSorted(compareUnread);
  const causes = causesOf([...instances, ...unnamedSinceEpochMs.map((sinceEpochMs) => ({ cause: UnreadCause.Unreadable, sinceEpochMs }))]);
  if (!isNonempty(causes)) return null;
  return {
    causes,
    ...(isNonempty(instances) ? { instances } : {}),
    ...(unnamedSinceEpochMs.length === 0 ? {} : { unnamed: unnamedSinceEpochMs.length }),
  };
}

export function decodePublicUnreadInstances(value: unknown, label: string): PublicUnreadInstances {
  requireObject(value, label);
  const named = Object.hasOwn(value, "instances");
  const lacksNames = Object.hasOwn(value, "unnamed");
  requireExactKeys(value, label, ["causes", ...(named ? ["instances"] : []), ...(lacksNames ? ["unnamed"] : [])]);
  const causes = decodeItems(readOwn(value, "causes"), `${label}.causes`, decodePublicUnreadCause);
  if (!isNonempty(causes) || !isStrictlyAscending(causes, (left, right) => compareStrings(left.cause, right.cause))) {
    throw new TypeError(`${label}.causes must be nonempty, in canonical strict ascending order`);
  }
  if (!named && !lacksNames) return { causes };
  const unnamed = lacksNames ? requirePositiveSafeInteger(readOwn(value, "unnamed"), `${label}.unnamed`) : 0;
  const instances = named ? decodeItems(readOwn(value, "instances"), `${label}.instances`, decodePublicUnreadInstance) : [];
  if ((named && !isNonempty(instances)) || !isStrictlyAscending(instances, compareUnread) || !agree(causes, instances, unnamed)) {
    throw new TypeError(`${label}.instances must be in canonical strict ascending order and agree with the causes`);
  }
  return { causes, ...(isNonempty(instances) ? { instances } : {}), ...(lacksNames ? { unnamed } : {}) };
}

/** Whether the causes count exactly the named instances and `unnamed` unreadable ones, whose time only the cause itself tells. */
function agree(causes: readonly PublicUnreadCause[], instances: readonly PublicUnreadInstance[], unnamed: number): boolean {
  const unreadable = causes.find(({ cause }) => cause === UnreadCause.Unreadable);
  if (unnamed > 0 && unreadable === undefined) return false;
  const counted = causesOf([
    ...instances,
    ...Array.from({ length: Math.min(unnamed, unreadable?.processInstances ?? 0) }, () => ({ cause: UnreadCause.Unreadable, sinceEpochMs: unreadable!.sinceEpochMs })),
  ]);
  return JSON.stringify(counted) === JSON.stringify(causes);
}

export function decodeUnreadCause(value: unknown, label: string): UnreadCause {
  const cause = Object.values(UnreadCause).find((known) => known === value);
  if (cause === undefined) throw new TypeError(`${label} is not a known cause`);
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
  if (!Array.isArray(value)) throw new TypeError(`${label} must be an array`);
  return Array.from(value, (item: unknown, index) => {
    const itemLabel = `${label}[${index}]`;
    requireObject(item, itemLabel);
    return decode(item, itemLabel);
  });
}

function causesOf(instances: readonly Pick<PublicUnreadInstance, "cause" | "sinceEpochMs">[]): readonly PublicUnreadCause[] {
  return Object.values(UnreadCause).toSorted(compareStrings).flatMap((cause) => {
    const since = instances.filter((item) => item.cause === cause).map(({ sinceEpochMs }) => sinceEpochMs);
    return since.length === 0 ? [] : [{ cause, processInstances: since.length, sinceEpochMs: Math.min(...since) }];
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
