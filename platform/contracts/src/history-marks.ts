import type { DeepReadonly } from "@bpmn-lean/contract-types";

import { readOwn, requireExactKeys, requireNonnegativeSafeInteger, requireObject, requirePositiveSafeInteger } from "./decoder-primitives.js";
import { UndecodableValueError } from "./undecodable-value-error.js";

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
} as const;
export type HistoryMarkKind = typeof HistoryMarkKind[keyof typeof HistoryMarkKind];

/**
 * A mark beside the `events` of a history. `position` is the index of the event that it is about with `oneRecord`, otherwise the index of
 * the event before which it stands, and their number behind the last.
 */
export type HistoryMark<Event> = DeepReadonly<
  | { kind: typeof HistoryMarkKind.OneRecord; position: number }
  /** `versions` is empty where the reader may not see whom they name. */
  | { kind: typeof HistoryMarkKind.InDoubt; position: number; versions: Event[] }
  | { kind: typeof HistoryMarkKind.Unreadable | typeof HistoryMarkKind.Missing; position: number; count: number }
>;

/** What an answer was made from. */
export const HistoryComparison = {
  /** Both records of every entry were compared. */
  Compared: "compared",
  /** The local mode reads one record, and checks it by itself. */
  OneRecordRead: "oneRecordRead",
} as const;
export type HistoryComparison = typeof HistoryComparison[keyof typeof HistoryComparison];

/** How whole a history is. Every answer carries it, because that a history opens says nothing about it. */
export type HistoryCompleteness = DeepReadonly<{
  comparison: HistoryComparison;
  /** Entries of which at least one record is damaged or differs, those whose place no record can read included. */
  damaged: number;
  missing: number;
}>;

export function isHistoryWhole({ damaged, missing }: HistoryCompleteness): boolean {
  return damaged === 0 && missing === 0;
}

function decodeHistoryCompleteness(value: unknown, label: string): HistoryCompleteness {
  requireObject(value, label);
  requireExactKeys(value, label, ["comparison", "damaged", "missing"]);
  return {
    comparison: memberOf(HistoryComparison, readOwn(value, "comparison"), `${label}.comparison`),
    damaged: requireNonnegativeSafeInteger(readOwn(value, "damaged"), `${label}.damaged`),
    missing: requireNonnegativeSafeInteger(readOwn(value, "missing"), `${label}.missing`),
  };
}

/** The `marks` and the `completeness` of an answer with `eventCount` events. A history that says it is whole has no mark. */
export function decodeMarkedHistory<Event>(
  value: object, label: string, eventCount: number, decodeEvent: (value: unknown, label: string) => Event,
): Readonly<{ marks: readonly HistoryMark<Event>[]; completeness: HistoryCompleteness }> {
  const marks = decodeHistoryMarks(readOwn(value, "marks"), `${label}.marks`, eventCount, decodeEvent);
  const completeness = decodeHistoryCompleteness(readOwn(value, "completeness"), `${label}.completeness`);
  if (marks.length > 0 && isHistoryWhole(completeness)) throw new UndecodableValueError(`${label}.completeness contradicts its marks`);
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
    const limit = decoded.kind === HistoryMarkKind.OneRecord ? eventCount - 1 : eventCount;
    if (decoded.position < last || decoded.position > limit) throw new UndecodableValueError(`${label}[${index}].position is out of place`);
    last = decoded.position;
    return decoded as HistoryMark<Event>;
  });
}

function decodeHistoryMark<Event>(value: unknown, label: string, decodeEvent: (value: unknown, label: string) => Event) {
  requireObject(value, label);
  const kind = memberOf(HistoryMarkKind, readOwn(value, "kind"), `${label}.kind`);
  const position = requireNonnegativeSafeInteger(readOwn(value, "position"), `${label}.position`);
  switch (kind) {
    case HistoryMarkKind.OneRecord:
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
