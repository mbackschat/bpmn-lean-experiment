import { UnsupportedTaskReason } from "@bpmn-lean/platform-contracts";
import type { ListedStepTexts, PublicUnsupportedEntry, PublicUnsupportedTask, UnsupportedEntry } from "@bpmn-lean/platform-contracts";
import { DataTable, DataTableCardWidth, DataTableResponsiveMode } from "@bpmn-lean/platform-ui-kit";
import type { DataTableColumn } from "@bpmn-lean/platform-ui-kit";

import { unshownHeadings } from "./list-search.ts";
import { BusinessKeyLines, CalledInstance, ListedStep } from "./listed-step.tsx";
import styles from "./unsupported-entries.module.css";

const taskReasons: Readonly<Record<UnsupportedTaskReason, string>> = {
  [UnsupportedTaskReason.Assignee]: "It is assigned to one person",
  [UnsupportedTaskReason.CandidateUsers]: "It names candidate users",
  [UnsupportedTaskReason.FormFieldKey]: "The name of its form field is not supported",
  [UnsupportedTaskReason.FormFieldType]: "The type of its form field is not supported",
  [UnsupportedTaskReason.FormKey]: "It uses a form key, so its form and the entries it needs belong to another application",
  [UnsupportedTaskReason.FormWithoutGroup]: "It has a form but no candidate group",
  [UnsupportedTaskReason.GroupName]: "The name of its candidate group is not supported",
  [UnsupportedTaskReason.SeveralFormFields]: "Its form has several fields",
  [UnsupportedTaskReason.SeveralGroups]: "It has several candidate groups",
};

/** Whoever reads the list may operate instances, since nobody else is told these tasks. */
const taskRemedy = "Nobody can claim or complete them here. A program that knows the task can complete it, or you can cancel its Process instance under Operations, Process instances. For the instances to come, tell whoever maintains the process model what stands under Reason.";

export function UnsupportedTasks({ entries }: Readonly<{ entries: readonly PublicUnsupportedTask[] }>) {
  return <UnsupportedEntries entries={entries} reasonOf={({ reason }) => taskReasons[reason]} heading={unshownHeadings.tasks} remedy={taskRemedy} />;
}

type Notice<Entry extends UnsupportedEntry<string>> = PublicUnsupportedEntry<Entry> & ListedStepTexts;
type Row<Entry extends UnsupportedEntry<string>> = Readonly<{ id: string; notice: Notice<Entry> }>;

/** Two equal notices are two open entries of one step, so a row is named by its place. */
export function UnsupportedEntries<Entry extends UnsupportedEntry<string>>({ entries, reasonOf, heading, remedy }: Readonly<{
  entries: readonly Notice<Entry>[];
  reasonOf: (entry: Entry) => string;
  heading: string;
  remedy: string;
}>) {
  const columns: readonly DataTableColumn<Row<Entry>>[] = [{
    id: "processId", header: "Process ID", responsiveLabel: "Process ID",
    cell: ({ notice }) => <code>{notice.hostingInstance.definition.processId}</code>,
  }, {
    id: "hostingInstance", header: "Hosting Process instance", responsiveLabel: "Hosting Process instance",
    cell: ({ notice }) => <><code>{notice.hostingInstance.processInstanceId}</code><BusinessKeyLines keys={notice.businessKeys} /></>,
  }, {
    id: "element", header: "Step", responsiveLabel: "Step",
    cell: ({ notice: { hostingInstance, entry, stepName } }) => (
      <>
        <ListedStep elementId={entry.elementId} stepName={stepName} />
        <CalledInstance hosting={hostingInstance.processInstanceId} own={entry.processInstanceId} calledProcess={entry.calledProcess} />
      </>
    ),
  }, {
    id: "reason", header: "Reason", responsiveLabel: "Reason", cardWidth: DataTableCardWidth.Full,
    cell: ({ notice }) => reasonOf(notice.entry),
  }];
  return (
    <section className={styles.notices} aria-label={heading}>
      <h3>{heading}</h3>
      <p>They are open in the engine and wait there. {remedy}</p>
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
