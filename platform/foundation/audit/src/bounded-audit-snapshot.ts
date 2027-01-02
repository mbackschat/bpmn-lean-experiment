import { HistoryComparison } from "@bpmn-lean/platform-contracts";
import type { HistoryCompleteness, HistoryMark } from "@bpmn-lean/platform-contracts";

import { damageOf, markedEvents } from "./history-entry.js";
import type { HistoryReading } from "./history-entry.js";

export type AuditSnapshotLimits = Readonly<{
  maxEvents: number;
  maxStoredBytes: number;
}>;

export type AuditStreamSnapshot<Event> = Readonly<{
  headEventId: string | null;
  events: ReadonlyArray<Event>;
  marks: ReadonlyArray<HistoryMark<Event>>;
  /** Counts the entries that concern the instance or could, and no other. */
  completeness: HistoryCompleteness;
}>;

export class AuditSnapshotLimitError extends Error {
  constructor() {
    super("audit snapshot limit exceeded");
    this.name = "AuditSnapshotLimitError";
  }
}

/** `reading` holds one entry more than `limits` allow where there are too many. */
export function boundedSnapshot<Event extends Readonly<{ eventId: string }>>(
  { entries, completeness }: HistoryReading<Event>, limits: AuditSnapshotLimits,
): AuditStreamSnapshot<Event> {
  const { events, marks } = markedEvents(entries);
  const shown = entries.flatMap((entry) => "event" in entry ? [entry.event] : "versions" in entry ? entry.versions : []);
  const { notCopied, ...damage } = damageOf(entries);
  // With one usable record the newer entries are in the other alone, and nobody knows whom they concern.
  const counted = completeness.comparison === HistoryComparison.OneRecordUsable ? damage : { ...damage, notCopied };
  const storedBytes = shown.reduce((sum, event) => sum + Buffer.byteLength(JSON.stringify(event)), 0);
  if (entries.length > limits.maxEvents || storedBytes > limits.maxStoredBytes) throw new AuditSnapshotLimitError();
  // None of this instance was deleted, or it would have no snapshot.
  const { hasDeleted: _ofOthers, ...known } = completeness;
  return { headEventId: events.at(-1)?.eventId ?? null, events, marks, completeness: { ...known, ...counted } };
}
