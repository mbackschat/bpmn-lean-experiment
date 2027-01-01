import { isHistoryWhole } from "@bpmn-lean/platform-contracts";
import type { HistoryCompleteness } from "@bpmn-lean/platform-contracts";
import { DataTableCardWidth } from "@bpmn-lean/platform-ui-kit";
import type { DataTableColumn } from "@bpmn-lean/platform-ui-kit";

import styles from "./history-marks.module.css";
import { completenessText } from "./history-rows.ts";
import type { HistoryRow } from "./history-rows.ts";

/** `columns` for the rows of a history, with the notes before them where there are any. */
export function historyColumns<Event>(columns: readonly DataTableColumn<Event & object>[], rows: readonly HistoryRow<Event>[]): readonly DataTableColumn<HistoryRow<Event>>[] {
  const ofEvents = columns.map(({ cell, ...column }): DataTableColumn<HistoryRow<Event>> => ({
    ...column, cell: ({ event }) => event === null ? "—" : cell(event as Event & object),
  }));
  if (rows.every(({ note }) => note === null)) return ofEvents;
  return [{ id: "note", header: "Note", responsiveLabel: "Note", cardWidth: DataTableCardWidth.Full, cell: ({ note }) => note === null ? "" : <strong>{note}</strong> }, ...ofEvents];
}

/** The line on top of every history that says whether it is whole, since one that opens need not be. */
export function HistoryCompletenessLine({ completeness, isFiltered }: Readonly<{ completeness: HistoryCompleteness; isFiltered: boolean }>) {
  const isAssured = isHistoryWhole(completeness) && completeness.older?.lastCheck?.isLate !== true;
  return <p className={isAssured ? styles.whole : styles.damaged} data-ui="history-completeness">{completenessText(completeness, isFiltered)}</p>;
}
