import { HistoryComparison, HistoryMarkKind, isEventMark } from "@bpmn-lean/platform-contracts";
import type { EventMarkKind, HistoryCompleteness, HistoryMark } from "@bpmn-lean/platform-contracts";

import { momentText } from "./moment-text.ts";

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
    if (isEventMark(mark)) noted.set(mark.position, notes[mark.kind]);
    else before.set(mark.position, [...before.get(mark.position) ?? [], ...rowsOfMark(mark as StandingMark<Event>, `mark-${index}`)]);
  }
  return [
    ...events.flatMap((event, index) => [...before.get(index) ?? [], { id: event.eventId, event, note: noted.get(index) ?? null }]),
    ...before.get(events.length) ?? [],
  ];
}

/** A mark that stands between two events. */
type StandingMark<Event> = Exclude<HistoryMark<Event>, Readonly<{ kind: EventMarkKind }>>;

const notes = {
  oneRecord: "This entry is damaged in one of its two records. It is shown from the other.",
  notCopied: "This entry is safe and keeps its place. It is not copied into its second record yet.",
} as const satisfies Record<EventMarkKind, string>;

function rowsOfMark<Event>(mark: StandingMark<Event>, id: string): readonly HistoryRow<Event>[] {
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

/** Whether a history is whole, in sentences of its own. `isFiltered` says that it shows a selection other than an instance, which the platform takes from the second record alone. */
export function completenessText(completeness: HistoryCompleteness, isFiltered: boolean): string {
  const { comparison, damaged, missing, notCopied, older } = completeness;
  const counts = [counted(damaged, "damaged"), counted(missing, "missing")].filter((text) => text !== null);
  const unmarked = older?.lastCheck?.unmarked ?? 0;
  const found = unmarked === 0 ? null
    : `the last check found ${unmarked.toLocaleString("en")}${counts.length === 0 ? "" : " more"} damaged or missing ${unmarked === 1 ? "entry, which is" : "entries, which are"} marked only where a page reaches ${unmarked === 1 ? "it" : "them"}`;
  const marked = counts.length === 0 ? null
    : `This history is incomplete: ${counts.reduce((all, text) => `${all} and ${text}`)}. Each is marked in its place, also where only some entries are shown.`;
  const damage = found === null ? marked : marked === null ? `This history is incomplete: ${found}.` : `${marked} Besides, ${found}.`;
  const toldTo = "Tell whoever runs the platform.";
  switch (comparison) {
    case HistoryComparison.Compared: {
      const late = notCopied === 0 ? "" : ` ${counted(notCopied, "not copied into their second record yet")!} and could not be compared. ${notCopied === 1 ? "It is safe and keeps its place, which is marked." : "They are safe and keep their places, which are marked."} If that stays so, tell whoever runs the platform.`;
      const checked = older === undefined ? "" : ` ${olderText(older, isFiltered)}`;
      if (damage !== null) return `${damage} ${toldTo}${late}${checked}`;
      if (older !== undefined) return `This history is complete, as far as it was checked.${late}${checked}`;
      return notCopied === 0 ? "All entries of this history were compared with their second record and agree with it." : `No entry of this history is damaged or missing.${late}`;
    }
    case HistoryComparison.OneRecordRead:
      return damage === null ? "No entry of this history is missing, and none that is shown is damaged. In local mode they are not compared with their second record." : `${damage} ${toldTo}`;
    case HistoryComparison.OneRecordUsable: {
      const hidden = notCopied === 0 ? "" : ` ${String(notCopied)} newer ${notCopied === 1 ? "entry is" : "entries are"} not shown, because only the other record has them.`;
      return `Only one of the two records of this history can be used, so its entries could not be compared.${hidden}${damage === null ? "" : ` ${damage}`} ${toldTo}`;
    }
  }
}

/** What was compared of a history that is too long to compare whole, and when. */
function olderText({ newestCompared, lastCheck }: NonNullable<HistoryCompleteness["older"]>, isFiltered: boolean): string {
  const now = `The newest ${newestCompared.toLocaleString("en")} entries and those shown here were compared with their second record now`;
  if (lastCheck === null) return `${now}. The older ones were not checked yet.${isFiltered ? " One of them that was lost would not show here." : ""}`;
  const at = momentText(new Date(lastCheck.beganAt));
  const late = lastCheck.isLate ? " That should happen every day. Tell whoever runs the platform." : "";
  return `${now}, all others up to number ${lastCheck.through.toLocaleString("en")} on ${at}.${late}${isFiltered ? ` An entry lost since ${at} would not show here yet.` : ""}`;
}

function counted(count: number, what: string): string | null {
  return count === 0 ? null : count === 1 ? `1 entry is ${what.replace("their", "its")}` : `${String(count)} entries are ${what}`;
}
