import { HistoryComparison, HistoryMarkKind, isHistoryWhole } from "@bpmn-lean/platform-contracts";
import type { HistoryCompleteness, HistoryMark } from "@bpmn-lean/platform-contracts";

/** One row of a history: an event, a version of one that is in doubt, or only the note that stands in place of entries. */
export type HistoryRow<Event> = Readonly<{ id: string; event: Event | null; note: string | null }>;

type MarkedEvents<Event> = Readonly<{ events: readonly Event[]; marks: readonly HistoryMark<Event>[] }>;

/** `earlier` with the marks and events of the page that follows it. */
export function joinedHistory<Event>(earlier: MarkedEvents<Event>, next: MarkedEvents<Event>): MarkedEvents<Event> {
  const shifted = next.marks.map((mark) => ({ ...mark, position: mark.position + earlier.events.length }));
  return { events: [...earlier.events, ...next.events], marks: [...earlier.marks, ...shifted] };
}

export function mappedHistory<Event, Shown>({ events, marks }: MarkedEvents<Event>, shown: (event: Event) => Shown): MarkedEvents<Shown> {
  return {
    events: events.map(shown),
    marks: marks.map((mark) => mark.kind === HistoryMarkKind.InDoubt
      ? { ...mark, versions: (mark.versions as readonly Event[]).map(shown) } as HistoryMark<Shown>
      : mark as HistoryMark<Shown>),
  };
}

/** Every event and every mark of a history in its place. */
export function historyRows<Event extends Readonly<{ eventId: string }>>({ events, marks }: MarkedEvents<Event>): readonly HistoryRow<Event>[] {
  const before = new Map<number, HistoryRow<Event>[]>();
  const noted = new Map<number, string>();
  for (const [index, mark] of marks.entries()) {
    if (mark.kind === HistoryMarkKind.OneRecord) noted.set(mark.position, "This entry is damaged in one of its two records. It is shown from the other.");
    else before.set(mark.position, [...before.get(mark.position) ?? [], ...rowsOfMark(mark as Exclude<HistoryMark<Event>, { kind: "oneRecord" }>, `mark-${index}`)]);
  }
  return [
    ...events.flatMap((event, index) => [...before.get(index) ?? [], { id: event.eventId, event, note: noted.get(index) ?? null }]),
    ...before.get(events.length) ?? [],
  ];
}

function rowsOfMark<Event>(mark: Exclude<HistoryMark<Event>, { kind: "oneRecord" }>, id: string): readonly HistoryRow<Event>[] {
  switch (mark.kind) {
    case HistoryMarkKind.InDoubt: {
      const versions = mark.versions as readonly Event[];
      if (versions.length === 0) return [{ id, event: null, note: "One entry here is in doubt: what is stored of it does not agree. It may belong to this selection." }];
      return versions.map((event, index) => ({
        id: `${id}-${index + 1}`, event,
        note: versions.length === 1 ? "This entry is in doubt: what is stored of it does not agree."
          : `Version ${index + 1} of ${versions.length} of one entry. Its records differ, and the platform cannot tell which is right.`,
      }));
    }
    case HistoryMarkKind.Unreadable:
      return [{ id, event: null, note: mark.count === 1 ? "One entry here cannot be read. It may belong to this selection." : `${mark.count} entries here cannot be read. They may belong to this selection.` }];
    case HistoryMarkKind.Missing:
      return [{ id, event: null, note: mark.count === 1 ? "One entry is missing here. It may belong to this selection." : `${mark.count} entries are missing here. They may belong to this selection.` }];
  }
}

/** Whether a history is whole, in a sentence of its own. */
export function completenessText(completeness: HistoryCompleteness): string {
  const { comparison, damaged, missing } = completeness;
  if (isHistoryWhole(completeness)) {
    switch (comparison) {
      case HistoryComparison.Compared: return "All entries of this history were compared with their second record and agree with it.";
      case HistoryComparison.OneRecordRead: return "No entry of this history is missing or unreadable. In local mode they are not compared with their second record.";
    }
  }
  const counts = [counted(damaged, "damaged"), counted(missing, "missing")].filter((text) => text !== null);
  return `This history is incomplete: ${counts.reduce((all, text) => `${all} and ${text}`)}. Each is marked in its place, also where only some entries are shown. No other damage was found. Tell whoever runs the platform.`;
}

function counted(count: number, what: string): string | null {
  return count === 0 ? null : `${count} ${count === 1 ? "entry is" : "entries are"} ${what}`;
}
