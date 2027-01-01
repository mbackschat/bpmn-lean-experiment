import { isHistoryWhole } from "@bpmn-lean/platform-contracts";

import { markedEvents } from "./history-entry.js";
import type { HistoryReading } from "./history-entry.js";

export type AuditSnapshotLimits = Readonly<{
  maxEvents: number;
  maxStoredBytes: number;
}>;

export type AuditStreamSnapshot<Event> = Readonly<{
  headEventId: string | null;
  events: ReadonlyArray<Event>;
}>;

export class AuditSnapshotLimitError extends Error {
  constructor() {
    super("audit snapshot limit exceeded");
    this.name = "AuditSnapshotLimitError";
  }
}

/** `reading` holds one entry more than `limits` allow where there are too many. */
export function boundedSnapshot<Event extends Readonly<{ eventId: string }>>(
  { entries, completeness }: HistoryReading<Event>, limits: AuditSnapshotLimits, refused: () => Error,
): AuditStreamSnapshot<Event> {
  if (!isHistoryWhole(completeness)) throw refused();
  const { events } = markedEvents(entries);
  const storedBytes = events.reduce((sum, event) => sum + Buffer.byteLength(JSON.stringify(event)), 0);
  if (entries.length > limits.maxEvents || storedBytes > limits.maxStoredBytes) throw new AuditSnapshotLimitError();
  return { headEventId: events.at(-1)?.eventId ?? null, events };
}
