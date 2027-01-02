import { UnsupportedIncidentReason } from "@bpmn-lean/platform-contracts";
import type { PublicUnsupportedIncident, UnsupportedIncident } from "@bpmn-lean/platform-contracts";

import { unshownHeadings } from "./list-search.ts";
import { scriptEndText, scriptWithoutAttemptText } from "./script-end-texts.ts";
import { UnsupportedEntries } from "./unsupported-entries.tsx";

const incidentReasons: Readonly<Record<UnsupportedIncidentReason, string>> = {
  [UnsupportedIncidentReason.Job]: "An asynchronous step failed",
  [UnsupportedIncidentReason.OccurrenceRole]: "It belongs to a Multi-Instance Activity as a whole",
  [UnsupportedIncidentReason.Timer]: "A Timer failed",
};

/** Of a Script that failed the operator is told that instead, since it says what to change. */
const incidentReason = ({ entry: { reason, scriptFailure } }: PublicUnsupportedIncident): string =>
  scriptFailure === undefined ? incidentReasons[reason] : `${scriptEndText[scriptFailure]} ${scriptWithoutAttemptText}`;

/** Stands apart from the tasks' notice, because the texts about Scripts would else be loaded with the start page. */
export function UnsupportedIncidents({ entries }: Readonly<{ entries: readonly PublicUnsupportedIncident[] }>) {
  return <UnsupportedEntries entries={entries} reasonOf={incidentReason} heading={unshownHeadings.incidents} remedy="There is no action here for one of them alone. You can cancel the Process instance under Operations, Process instances." />;
}
