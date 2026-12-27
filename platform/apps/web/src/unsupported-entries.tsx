import { UnsupportedIncidentReason, UnsupportedTaskReason } from "@bpmn-lean/platform-contracts";
import type { PublicUnsupportedEntry, PublicUnsupportedIncident, PublicUnsupportedTask } from "@bpmn-lean/platform-contracts";
import { DataTable, DataTableCardWidth, DataTableResponsiveMode } from "@bpmn-lean/platform-ui-kit";
import type { DataTableColumn } from "@bpmn-lean/platform-ui-kit";

import styles from "./unsupported-entries.module.css";

const taskReasons: Readonly<Record<UnsupportedTaskReason, string>> = {
  [UnsupportedTaskReason.Assignee]: "It is assigned to one person",
  [UnsupportedTaskReason.CandidateUsers]: "It names candidate users",
  [UnsupportedTaskReason.FormFieldKey]: "The name of its form field is not supported",
  [UnsupportedTaskReason.FormFieldType]: "The type of its form field is not supported",
  [UnsupportedTaskReason.FormKey]: "It uses a form key",
  [UnsupportedTaskReason.FormWithoutGroup]: "It has a form but no candidate group",
  [UnsupportedTaskReason.GroupName]: "The name of its candidate group is not supported",
  [UnsupportedTaskReason.SeveralFormFields]: "Its form has several fields",
  [UnsupportedTaskReason.SeveralGroups]: "It has several candidate groups",
};

const incidentReasons: Readonly<Record<UnsupportedIncidentReason, string>> = {
  [UnsupportedIncidentReason.CalledProcess]: "It is in a called Process",
  [UnsupportedIncidentReason.EffectArguments]: "Its effect has input values",
  [UnsupportedIncidentReason.Job]: "An asynchronous step failed",
  [UnsupportedIncidentReason.OccurrenceRole]: "It belongs to a Multi-Instance Activity as a whole",
  [UnsupportedIncidentReason.Timer]: "A Timer failed",
};

export function UnsupportedTasks({ entries }: Readonly<{ entries: readonly PublicUnsupportedTask[] }>) {
  return <UnsupportedEntries entries={entries} reasons={taskReasons} heading="Open tasks that cannot be shown here" />;
}

export function UnsupportedIncidents({ entries }: Readonly<{ entries: readonly PublicUnsupportedIncident[] }>) {
  return <UnsupportedEntries entries={entries} reasons={incidentReasons} heading="Open incidents that cannot be shown here" />;
}

type Row<Reason extends string> = Readonly<{ id: string; notice: PublicUnsupportedEntry<Reason> }>;

/** Two equal notices are two open entries of one step, so a row is named by its place. */
function UnsupportedEntries<Reason extends string>({ entries, reasons, heading }: Readonly<{
  entries: readonly PublicUnsupportedEntry<Reason>[];
  reasons: Readonly<Record<Reason, string>>;
  heading: string;
}>) {
  const columns: readonly DataTableColumn<Row<Reason>>[] = [{
    id: "processId", header: "Process ID", responsiveLabel: "Process ID",
    cell: ({ notice }) => <code>{notice.hostingInstance.definition.processId}</code>,
  }, {
    id: "hostingInstance", header: "Hosting Process instance", responsiveLabel: "Hosting Process instance",
    cell: ({ notice }) => <code>{notice.hostingInstance.processInstanceId}</code>,
  }, {
    id: "element", header: "Step", responsiveLabel: "Step",
    cell: ({ notice: { hostingInstance, entry } }) => (
      <>
        <code>{entry.elementId}</code>
        {entry.processInstanceId === hostingInstance.processInstanceId ? null : <> in called instance <code>{entry.processInstanceId}</code></>}
      </>
    ),
  }, {
    id: "reason", header: "Reason", responsiveLabel: "Reason", cardWidth: DataTableCardWidth.Full,
    cell: ({ notice }) => reasons[notice.entry.reason],
  }];
  return (
    <section className={styles.notices} aria-label={heading}>
      <h3>{heading}</h3>
      <p>They are open in the engine and wait there. This application cannot act on them.</p>
      <DataTable
        aria-label={heading}
        columns={columns}
        responsiveMode={DataTableResponsiveMode.Cards}
        rowId={({ id }) => id}
        rows={entries.map((notice, index) => ({ id: String(index), notice }))}
      />
    </section>
  );
}
