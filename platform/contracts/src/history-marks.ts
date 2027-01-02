import type { DeepReadonly } from "@bpmn-lean/contract-types";

import { decodeCanonicalUtcInstant } from "./canonical-instant.js";
import { readOwn, requireExactKeys, requireNonnegativeSafeInteger, requireObject, requirePositiveSafeInteger } from "./decoder-primitives.js";
import { UndecodableValueError } from "./undecodable-value-error.js";
import { requireBoolean } from "./work-task-snapshot-decoders.js";

/** Why a place of the action history is marked. The platform stores each entry in two records. */
export const HistoryMarkKind = {
  /** The entry is shown, from the one record that is whole. */
  OneRecord: "oneRecord",
  /** The two records tell the entry differently, and nobody can say which is right. */
  InDoubt: "inDoubt",
  /** Neither record can be read here. */
  Unreadable: "unreadable",
  /** Neither record has the entry any more. */
  Missing: "missing",
  /** The entries were deleted with their ended instances. That is no damage. */
  Deleted: "deleted",
  /** The entry is whole and shown, and the recovery Worker has not copied it into the second record yet. */
  NotCopied: "notCopied",
} as const;
export type HistoryMarkKind = typeof HistoryMarkKind[keyof typeof HistoryMarkKind];

/**
 * A mark beside the `events` of a history. `position` is the index of the event that it is about with `oneRecord` and `notCopied`, otherwise
 * the index of the event before which it stands, and their number behind the last.
 */
export type HistoryMark<Event> = DeepReadonly<
  | { kind: EventMarkKind; position: number }
  /** `versions` is empty where the reader may not see whom they name. */
  | { kind: typeof HistoryMarkKind.InDoubt; position: number; versions: Event[] }
  | { kind: typeof HistoryMarkKind.Unreadable | typeof HistoryMarkKind.Missing | typeof HistoryMarkKind.Deleted; position: number; count: number }
>;

/** The marks of an event that is shown. */
export type EventMarkKind = typeof HistoryMarkKind.OneRecord | typeof HistoryMarkKind.NotCopied;

export function isEventMark<Event>(mark: HistoryMark<Event>): mark is Extract<HistoryMark<Event>, Readonly<{ kind: EventMarkKind }>> {
  return mark.kind === HistoryMarkKind.OneRecord || mark.kind === HistoryMarkKind.NotCopied;
}

/** What an answer was made from. */
export const HistoryComparison = {
  /** Both records of every entry were compared. */
  Compared: "compared",
  /** The local mode reads one record, and checks it by itself. */
  OneRecordRead: "oneRecordRead",
  /** One of the two records is lost or cannot be read, and the other, which holds every entry by its own count, was not compared. */
  OneRecordUsable: "oneRecordUsable",
} as const;
export type HistoryComparison = typeof HistoryComparison[keyof typeof HistoryComparison];

/** What came of the last daily check. */
export const HistoryCheckState = {
  /** None has ended yet. */
  None: "none",
  /** It could not compare the two records, since how far one of them goes is lost or cannot be read. */
  NotComparable: "notComparable",
  /** It compared every entry up to a number. */
  Compared: "compared",
} as const;
export type HistoryCheckState = typeof HistoryCheckState[keyof typeof HistoryCheckState];

/** `beganAt` is when it began, since what was damaged after that need not be known, and `isLate` whether a day went by in which none ended. */
export type LastHistoryCheck = Readonly<
  | { state: typeof HistoryCheckState.None; isLate: boolean }
  | { state: typeof HistoryCheckState.NotComparable; beganAt: string; isLate: boolean }
  | {
    state: typeof HistoryCheckState.Compared;
    /** The number of the last entry that it compared. */
    through: number;
    beganAt: string;
    isLate: boolean;
    /** How many entries it found damaged or missing that are neither marked nor counted in the answer, because it names only the first 1,000. */
    unmarked: number;
  }
>;

/** How whole a history is. Every answer carries it, because that a history opens says nothing about it. */
export type HistoryCompleteness = DeepReadonly<{
  comparison: HistoryComparison;
  /** Entries known to be damaged: at least one record of each is, or differs, those whose place no record can read included. */
  damaged: number;
  missing: number;
  /** Entries that the second record does not hold yet. They are marked and shown, but with `oneRecordUsable` they are only counted. */
  notCopied: number;
  /** How many of the indexes by which the answer can have found its entries lacked some at the last daily check, so that entries can be missing here without a mark; absent without any. */
  incompleteIndexes?: number;
  /**
   * Whether entries of the history were deleted with their ended instances, whomever they concerned; absent if none was. Only a history without a
   * filter marks their places, since nothing is left that tells whom an entry concerned.
   */
  hasDeleted?: true;
  /** Absent where the look compared every entry. */
  older?: {
    /** How many of the newest entries it compared, whomever they concern. Of the others it read those that it shows and those known to be damaged. */
    newestCompared: number;
    /** The number of the last entry that is not among the newest. Only the daily check compares those up to it. */
    upTo: number;
    lastCheck: LastHistoryCheck;
  };
}>;

/** How many damaged or missing entries the last check counted that the answer itself does not. */
export function unmarkedEntries({ older }: HistoryCompleteness): number {
  return older?.lastCheck.state === HistoryCheckState.Compared ? older.lastCheck.unmarked : 0;
}

/** An entry that is not copied yet is no damage. */
export function isHistoryWhole(completeness: HistoryCompleteness): boolean {
  const { comparison, damaged, missing, incompleteIndexes } = completeness;
  return damaged + missing + unmarkedEntries(completeness) === 0 && incompleteIndexes === undefined && comparison !== HistoryComparison.OneRecordUsable;
}

function decodeHistoryCompleteness(value: unknown, label: string): HistoryCompleteness {
  requireObject(value, label);
  const [hasOlder, hasIncompleteIndexes, hasDeleted] = ["older", "incompleteIndexes", "hasDeleted"].map((key) => Object.hasOwn(value, key)) as [boolean, boolean, boolean];
  requireExactKeys(value, label, ["comparison", "damaged", "missing", "notCopied", ...(hasOlder ? ["older"] : []), ...(hasIncompleteIndexes ? ["incompleteIndexes"] : []), ...(hasDeleted ? ["hasDeleted"] : [])]);
  if (hasDeleted && readOwn(value, "hasDeleted") !== true) throw new UndecodableValueError(`${label}.hasDeleted must be true or absent`);
  return {
    comparison: memberOf(HistoryComparison, readOwn(value, "comparison"), `${label}.comparison`),
    damaged: requireNonnegativeSafeInteger(readOwn(value, "damaged"), `${label}.damaged`),
    missing: requireNonnegativeSafeInteger(readOwn(value, "missing"), `${label}.missing`),
    notCopied: requireNonnegativeSafeInteger(readOwn(value, "notCopied"), `${label}.notCopied`),
    ...(hasIncompleteIndexes ? { incompleteIndexes: requirePositiveSafeInteger(readOwn(value, "incompleteIndexes"), `${label}.incompleteIndexes`) } : {}),
    ...(hasDeleted ? { hasDeleted } : {}),
    ...(hasOlder ? { older: decodeOlderEntries(readOwn(value, "older"), `${label}.older`) } : {}),
  };
}

function decodeOlderEntries(value: unknown, label: string): NonNullable<HistoryCompleteness["older"]> {
  requireObject(value, label);
  requireExactKeys(value, label, ["lastCheck", "newestCompared", "upTo"]);
  return {
    newestCompared: requirePositiveSafeInteger(readOwn(value, "newestCompared"), `${label}.newestCompared`),
    upTo: requirePositiveSafeInteger(readOwn(value, "upTo"), `${label}.upTo`),
    lastCheck: decodeLastCheck(readOwn(value, "lastCheck"), `${label}.lastCheck`),
  };
}

function decodeLastCheck(value: unknown, label: string): LastHistoryCheck {
  requireObject(value, label);
  const state = memberOf(HistoryCheckState, readOwn(value, "state"), `${label}.state`);
  const isLate = () => requireBoolean(readOwn(value, "isLate"), `${label}.isLate`);
  const beganAt = () => decodeCanonicalUtcInstant(readOwn(value, "beganAt"), `${label}.beganAt`);
  switch (state) {
    case HistoryCheckState.None:
      requireExactKeys(value, label, ["isLate", "state"]);
      return { state, isLate: isLate() };
    case HistoryCheckState.NotComparable:
      requireExactKeys(value, label, ["beganAt", "isLate", "state"]);
      return { state, beganAt: beganAt(), isLate: isLate() };
    case HistoryCheckState.Compared:
      requireExactKeys(value, label, ["beganAt", "isLate", "state", "through", "unmarked"]);
      return {
        state, through: requireNonnegativeSafeInteger(readOwn(value, "through"), `${label}.through`), beganAt: beganAt(), isLate: isLate(),
        unmarked: requireNonnegativeSafeInteger(readOwn(value, "unmarked"), `${label}.unmarked`),
      };
  }
}

/** The `marks` and the `completeness` of an answer with `eventCount` events. A history that says it is whole has no mark of damage. */
export function decodeMarkedHistory<Event>(
  value: object, label: string, eventCount: number, decodeEvent: (value: unknown, label: string) => Event,
): Readonly<{ marks: readonly HistoryMark<Event>[]; completeness: HistoryCompleteness }> {
  const marks = decodeHistoryMarks(readOwn(value, "marks"), `${label}.marks`, eventCount, decodeEvent);
  const completeness = decodeHistoryCompleteness(readOwn(value, "completeness"), `${label}.completeness`);
  const isMarked = (kind: HistoryMarkKind) => marks.some((mark) => mark.kind === kind);
  const isDamageMarked = marks.some(({ kind }) => kind !== HistoryMarkKind.NotCopied && kind !== HistoryMarkKind.Deleted);
  const isNotCopied = completeness.notCopied > 0 || isDamageMarked;
  if ((isDamageMarked && isHistoryWhole(completeness)) || (isMarked(HistoryMarkKind.NotCopied) && !isNotCopied) || (isMarked(HistoryMarkKind.Deleted) && completeness.hasDeleted !== true)) throw new UndecodableValueError(`${label}.completeness contradicts its marks`);
  return { marks, completeness };
}

/** Decodes the marks beside `eventCount` events, which stand in the order of their positions. */
function decodeHistoryMarks<Event>(
  value: unknown, label: string, eventCount: number, decodeEvent: (value: unknown, label: string) => Event,
): readonly HistoryMark<Event>[] {
  if (!Array.isArray(value)) throw new UndecodableValueError(`${label} must be an array`);
  let last = 0;
  return value.map((mark: unknown, index) => {
    const decoded = decodeHistoryMark(mark, `${label}[${index}]`, decodeEvent);
    const limit = isEventMark(decoded) ? eventCount - 1 : eventCount;
    if (decoded.position < last || decoded.position > limit) throw new UndecodableValueError(`${label}[${index}].position is out of place`);
    last = decoded.position;
    return decoded as HistoryMark<Event>;
  });
}

function decodeHistoryMark<Event>(value: unknown, label: string, decodeEvent: (value: unknown, label: string) => Event): HistoryMark<unknown> {
  requireObject(value, label);
  const kind = memberOf(HistoryMarkKind, readOwn(value, "kind"), `${label}.kind`);
  const position = requireNonnegativeSafeInteger(readOwn(value, "position"), `${label}.position`);
  switch (kind) {
    case HistoryMarkKind.OneRecord:
    case HistoryMarkKind.NotCopied:
      requireExactKeys(value, label, ["kind", "position"]);
      return { kind, position };
    case HistoryMarkKind.InDoubt: {
      requireExactKeys(value, label, ["kind", "position", "versions"]);
      const versions = readOwn(value, "versions");
      if (!Array.isArray(versions) || versions.length > 2) throw new UndecodableValueError(`${label}.versions must be an array of two at most`);
      return { kind, position, versions: versions.map((version: unknown, index) => decodeEvent(version, `${label}.versions[${index}]`)) };
    }
    case HistoryMarkKind.Unreadable:
    case HistoryMarkKind.Missing:
    case HistoryMarkKind.Deleted:
      requireExactKeys(value, label, ["count", "kind", "position"]);
      return { kind, position, count: requirePositiveSafeInteger(readOwn(value, "count"), `${label}.count`) };
  }
}

function memberOf<Value extends string>(members: Readonly<Record<string, Value>>, value: unknown, label: string): Value {
  const member = Object.values(members).find((one) => one === value);
  if (member === undefined) throw new UndecodableValueError(`${label} is not known`);
  return member;
}
