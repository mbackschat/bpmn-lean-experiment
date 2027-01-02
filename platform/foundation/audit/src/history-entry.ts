import { DiagnosedFailure, FailureDiagnosis, HistoryMarkKind, isHistoryWhole } from "@bpmn-lean/platform-contracts";
import type { AuditOrder, EventMarkKind, HistoryCompleteness, HistoryMark } from "@bpmn-lean/platform-contracts";

import type { AuditFilter } from "./audit-filter.js";
import { equalAuditBytes } from "./postgresql-audit-values.js";

/** One place of a history in its order, with what can be shown there. */
export type HistoryEntry<Event> = Readonly<{ ordinal: number }> & Readonly<
  | { kind: "whole"; event: Event }
  | { kind: EventMarkKind; event: Event }
  | { kind: typeof HistoryMarkKind.InDoubt; versions: readonly Event[] }
  | { kind: typeof HistoryMarkKind.Unreadable | typeof HistoryMarkKind.Missing }
  /** So many neighbours, of which `ordinal` is the last in the order of the answer. */
  | { kind: typeof HistoryMarkKind.Deleted; count: number }
>;

export type HistoryReading<Event> = Readonly<{
  entries: readonly HistoryEntry<Event>[];
  completeness: HistoryCompleteness;
}>;

/** Above it, a record is not damaged here and there but lost as a whole. */
export const maximumDifferingEntries = 1_000;

/** Tells that a look found the history otherwise than those before, unless it is whole and copied now; `completeness` is that of the whole history. */
export type HistoryDamageReport = (completeness: HistoryCompleteness) => void;

/** Every event names the instance in whose place the engine runs it. */
export type HostedEvent = Readonly<{ hostingProcessInstanceId: string }>;

/** What one record holds of an entry: the event if it is whole, null if it is damaged, undefined if it is gone. */
export type HistoryCopy<Event> = Event | null | undefined;

/** What `read` makes of the row of an entry; `row` is null where it stands there twice and undefined where it is gone. */
export function copyOfRow<Row, Event>(row: Row | null | undefined, read: (row: Row) => HistoryCopy<Event>): HistoryCopy<Event> {
  return row === undefined ? undefined : row === null ? null : read(row);
}

export function readableCopy<Event>(read: () => Event): Event | null {
  try {
    return read();
  } catch {
    return null;
  }
}

/** Whether the first record names the process of `event` beside it. An event from before that column was added can have none (migration 0052). */
export function namesItsProcess(stored: unknown, { hostingProcessInstanceId }: HostedEvent): boolean {
  return stored === null || equalAuditBytes(stored, Buffer.from(hostingProcessInstanceId));
}

/** What the two records of one entry say together. Nobody decides between two whole ones that differ. */
export function judgedEntry<Event>(ordinal: number, first: HistoryCopy<Event>, second: HistoryCopy<Event>): HistoryEntry<Event> {
  if (first && second) {
    return JSON.stringify(first) === JSON.stringify(second)
      ? { ordinal, kind: "whole", event: first }
      : { ordinal, kind: HistoryMarkKind.InDoubt, versions: [first, second] };
  }
  const event = first ?? second;
  if (event) return { ordinal, kind: HistoryMarkKind.OneRecord, event };
  return { ordinal, kind: first === undefined && second === undefined ? HistoryMarkKind.Missing : HistoryMarkKind.Unreadable };
}

/** Which entries an answer is about, and who reads it. */
export type HistorySelection = Readonly<{
  filters: readonly AuditFilter[];
  order?: AuditOrder;
  afterOrdinal?: number;
  limit: number;
  /** Whether the reader may see only what the filters select, and so no version of an entry that is somebody else's. */
  isSelfOnly: boolean;
}>;

/**
 * `entry` as a reader of `selection` sees it, or null if it does not belong there. It is left out only where everything that can be read of
 * it says so: `isSelectedByColumns` is what the columns of the second record say, which can differ from the event. Where nobody can say
 * whose it is, it stands in every selection.
 */
export function selectedEntry<Event>(entry: HistoryEntry<Event>, selection: HistorySelection, isSelectedByColumns: boolean): HistoryEntry<Event> | null {
  const { ordinal } = entry;
  const { afterOrdinal, order } = selection;
  if (afterOrdinal !== undefined && (order === "newestFirst" ? ordinal >= afterOrdinal : ordinal <= afterOrdinal)) return null;
  if (!("event" in entry || "versions" in entry)) return entry;
  const selects = (event: Event) => {
    const text = JSON.stringify(event);
    return selection.filters.every(({ eventText }) => text.includes(eventText));
  };
  const versions = entry.kind === HistoryMarkKind.InDoubt ? entry.versions : [entry.event];
  const selected = versions.filter(selects);
  if (selected.length === versions.length) return entry;
  if (selected.length === 0 && !isSelectedByColumns) return null;
  return { ordinal, kind: HistoryMarkKind.InDoubt, versions: selection.isSelfOnly ? [] : versions };
}

/** Both lists in the order of `selection`, as one of its length. */
export function mergedEntries<Event>(
  left: readonly HistoryEntry<Event>[], right: readonly HistoryEntry<Event>[], { order, limit }: HistorySelection,
): readonly HistoryEntry<Event>[] {
  const direction = order === "newestFirst" ? -1 : 1;
  return [...left, ...right].toSorted((one, other) => direction * (one.ordinal - other.ordinal)).slice(0, limit);
}

/**
 * `entries` of a history without a filter, in its order, with the deleted ones between them, and behind them up to `through` if they do not fill the page. Only
 * for entries among which no other number is left out.
 */
export function withDeleted<Event>(entries: readonly HistoryEntry<Event>[], { order, afterOrdinal, limit }: HistorySelection, through: number): readonly HistoryEntry<Event>[] {
  const step = order === "newestFirst" ? -1 : 1;
  const all: HistoryEntry<Event>[] = [];
  let before = afterOrdinal ?? (step === 1 ? 0 : through + 1);
  const upTo = (ordinal: number) => {
    const count = step * (ordinal - before) - 1;
    if (count > 0) all.push({ ordinal: ordinal - step, kind: HistoryMarkKind.Deleted, count });
    before = ordinal;
  };
  for (const entry of entries) {
    upTo(entry.ordinal);
    all.push(entry);
  }
  if (entries.length < limit) upTo(step === 1 ? through + 1 : 0);
  return all.slice(0, limit);
}

/** How many of `entries` are damaged, missing and not copied yet. */
export function damageOf(entries: readonly HistoryEntry<unknown>[]): Pick<HistoryCompleteness, "damaged" | "missing" | "notCopied"> {
  const [missing, notCopied, whole, deleted] = [HistoryMarkKind.Missing, HistoryMarkKind.NotCopied, "whole", HistoryMarkKind.Deleted]
    .map((kind) => entries.filter((entry) => entry.kind === kind).length) as [number, number, number, number];
  return { damaged: entries.length - missing - notCopied - whole - deleted, missing, notCopied };
}

/** `entries` in the form of an answer: the events, and the marks beside them, of which neighbours that say the same are one. */
export function markedEvents<Event>(entries: readonly HistoryEntry<Event>[]): Readonly<{ events: readonly Event[]; marks: readonly HistoryMark<Event>[] }> {
  const events: Event[] = [];
  const marks: HistoryMark<Event>[] = [];
  for (const entry of entries) {
    const position = events.length;
    switch (entry.kind) {
      case "whole":
        events.push(entry.event);
        break;
      case HistoryMarkKind.OneRecord:
      case HistoryMarkKind.NotCopied:
        marks.push({ kind: entry.kind, position });
        events.push(entry.event);
        break;
      case HistoryMarkKind.InDoubt:
        marks.push({ kind: entry.kind, position, versions: entry.versions } as HistoryMark<Event>);
        break;
      case HistoryMarkKind.Unreadable:
      case HistoryMarkKind.Missing: {
        const last = marks.at(-1);
        if (last?.kind === entry.kind && last.position === position) marks[marks.length - 1] = { ...last, count: last.count + 1 } as HistoryMark<Event>;
        else marks.push({ kind: entry.kind, position, count: 1 });
        break;
      }
      case HistoryMarkKind.Deleted: {
        const last = marks.at(-1);
        if (last?.kind === entry.kind && last.position === position) marks[marks.length - 1] = { ...last, count: last.count + entry.count };
        else marks.push({ kind: entry.kind, position, count: entry.count });
        break;
      }
    }
  }
  return { events, marks };
}

/** What the log says of a history that is not whole, or not copied as far as it goes. */
export function historyFailure(completeness: HistoryCompleteness): DiagnosedFailure {
  return new DiagnosedFailure(isHistoryWhole(completeness) ? FailureDiagnosis.ActionHistoryUndelivered : FailureDiagnosis.ActionHistoryDamaged);
}
