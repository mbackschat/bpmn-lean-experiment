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
  | { kind: typeof HistoryMarkKind.Unreadable | typeof HistoryMarkKind.Missing; position: number; count: number }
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

/** How whole a history is. Every answer carries it, because that a history opens says nothing about it. */
export type HistoryCompleteness = DeepReadonly<{
  comparison: HistoryComparison;
  /** Entries known to be damaged: at least one record of each is, or differs, those whose place no record can read included. */
  damaged: number;
  missing: number;
  /** Entries that the second record does not hold yet. They are marked and shown, but with `oneRecordUsable` they are only counted. */
  notCopied: number;
  /** Absent where the look compared every entry. */
  older?: {
    /** How many of the newest entries it compared, whomever they concern. Of the others it read those that it shows and those known to be damaged. */
    newestCompared: number;
    /** The last daily check, which compared every entry up to the number `through`. Null where none has ended, or it could not compare them. */
    lastCheck: {
      through: number;
      /** What was damaged after this need not be known. */
      beganAt: string;
      /** Whether a day went by without a check. */
      isLate: boolean;
      /** How many entries it found damaged or missing that are neither marked nor counted here: more than it names, or such that the database cannot read. */
      unmarked: number;
    } | null;
  };
}>;

/** An entry that is not copied yet is no damage. */
export function isHistoryWhole({ comparison, damaged, missing, older }: HistoryCompleteness): boolean {
  return damaged === 0 && missing === 0 && (older?.lastCheck?.unmarked ?? 0) === 0 && comparison !== HistoryComparison.OneRecordUsable;
}

function decodeHistoryCompleteness(value: unknown, label: string): HistoryCompleteness {
  requireObject(value, label);
  const hasOlder = Object.hasOwn(value, "older");
  requireExactKeys(value, label, ["comparison", "damaged", "missing", "notCopied", ...(hasOlder ? ["older"] : [])]);
  return {
    comparison: memberOf(HistoryComparison, readOwn(value, "comparison"), `${label}.comparison`),
    damaged: requireNonnegativeSafeInteger(readOwn(value, "damaged"), `${label}.damaged`),
    missing: requireNonnegativeSafeInteger(readOwn(value, "missing"), `${label}.missing`),
    notCopied: requireNonnegativeSafeInteger(readOwn(value, "notCopied"), `${label}.notCopied`),
    ...(hasOlder ? { older: decodeOlderEntries(readOwn(value, "older"), `${label}.older`) } : {}),
  };
}

function decodeOlderEntries(value: unknown, label: string): NonNullable<HistoryCompleteness["older"]> {
  requireObject(value, label);
  requireExactKeys(value, label, ["lastCheck", "newestCompared"]);
  const lastCheck = readOwn(value, "lastCheck");
  const newestCompared = requirePositiveSafeInteger(readOwn(value, "newestCompared"), `${label}.newestCompared`);
  if (lastCheck === null) return { newestCompared, lastCheck };
  requireObject(lastCheck, `${label}.lastCheck`);
  requireExactKeys(lastCheck, `${label}.lastCheck`, ["beganAt", "isLate", "through", "unmarked"]);
  return {
    newestCompared,
    lastCheck: {
      through: requireNonnegativeSafeInteger(readOwn(lastCheck, "through"), `${label}.lastCheck.through`),
      beganAt: decodeCanonicalUtcInstant(readOwn(lastCheck, "beganAt"), `${label}.lastCheck.beganAt`),
      isLate: requireBoolean(readOwn(lastCheck, "isLate"), `${label}.lastCheck.isLate`),
      unmarked: requireNonnegativeSafeInteger(readOwn(lastCheck, "unmarked"), `${label}.lastCheck.unmarked`),
    },
  };
}

/** The `marks` and the `completeness` of an answer with `eventCount` events. A history that says it is whole has no mark. */
export function decodeMarkedHistory<Event>(
  value: object, label: string, eventCount: number, decodeEvent: (value: unknown, label: string) => Event,
): Readonly<{ marks: readonly HistoryMark<Event>[]; completeness: HistoryCompleteness }> {
  const marks = decodeHistoryMarks(readOwn(value, "marks"), `${label}.marks`, eventCount, decodeEvent);
  const completeness = decodeHistoryCompleteness(readOwn(value, "completeness"), `${label}.completeness`);
  const isDamageMarked = marks.some(({ kind }) => kind !== HistoryMarkKind.NotCopied);
  if ((isDamageMarked && isHistoryWhole(completeness)) || (marks.length > 0 && !isDamageMarked && completeness.notCopied === 0)) throw new UndecodableValueError(`${label}.completeness contradicts its marks`);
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
      requireExactKeys(value, label, ["count", "kind", "position"]);
      return { kind, position, count: requirePositiveSafeInteger(readOwn(value, "count"), `${label}.count`) };
  }
}

function memberOf<Value extends string>(members: Readonly<Record<string, Value>>, value: unknown, label: string): Value {
  const member = Object.values(members).find((one) => one === value);
  if (member === undefined) throw new UndecodableValueError(`${label} is not known`);
  return member;
}
