import { UnsupportedTaskReason } from "@bpmn-lean/platform-contracts";
import type { ListedStepTexts, PublicUnsupportedEntry, PublicUnsupportedTask, UnsupportedEntry } from "@bpmn-lean/platform-contracts";
import { DataTable, DataTableCardWidth, DataTableResponsiveMode } from "@bpmn-lean/platform-ui-kit";
import type { DataTableColumn } from "@bpmn-lean/platform-ui-kit";

import { unshownHeadings } from "./list-search.ts";
import { BusinessKeyLines, CalledInstance, ListedStep } from "./listed-step.tsx";
import styles from "./unsupported-entries.module.css";

const taskReasons: Readonly<Record<UnsupportedTaskReason, string>> = {
  [UnsupportedTaskReason.Assignee]: "The name of the person it is for is not supported",
  [UnsupportedTaskReason.CandidateUsers]: "It names candidate users",
  [UnsupportedTaskReason.FormFieldKey]: "The name of its form field is not supported",
  [UnsupportedTaskReason.FormFieldType]: "The type of its form field is not supported",
  [UnsupportedTaskReason.FormKey]: "It uses a form key, so its form and the entries it needs belong to another application",
  [UnsupportedTaskReason.GroupName]: "The name of its candidate group is not supported",
  [UnsupportedTaskReason.SeveralFormFields]: "Its form has several fields",
  [UnsupportedTaskReason.SeveralGroups]: "It has several candidate groups",
};

/** An earlier release showed no task for one person, whatever the name. */
const personNotReadYet = "It is for one person, and the platform has not read it since the update. It does so by itself: change no model and cancel nothing for it";

/** Whoever reads the list may operate instances, since nobody else is told these tasks. */
const taskRemedy = "The platform has no way to claim or complete them, for a person or for a program. Where Reason does not say that it goes by itself, wait until the Process leaves the step by itself, where its model lets it, as by a Timer. Otherwise only cancelling the Process instance is left, under Operations, Process instances. That ends for good what it still had to do, with every instance it called; what its services did is not taken back, and a new instance begins from the start. Until the process model is changed, every further instance that comes to the step waits there as well: tell whoever maintains it what stands under Reason.";

export function UnsupportedTasks({ entries }: Readonly<{ entries: readonly PublicUnsupportedTask[] }>) {
  return <UnsupportedEntries entries={entries} reasonOf={({ entry: { reason }, beforeUpdate }) => beforeUpdate === true && reason === UnsupportedTaskReason.Assignee ? personNotReadYet : taskReasons[reason]} heading={unshownHeadings.tasks} remedy={taskRemedy} />;
}

type Notice = PublicUnsupportedEntry<UnsupportedEntry<string>> & ListedStepTexts;
type Row<Listed extends Notice> = Readonly<{ id: string; notice: Listed }>;

/** Two equal notices are two open entries of one step, so a row is named by its place. */
export function UnsupportedEntries<Listed extends Notice>({ entries, reasonOf, heading, remedy }: Readonly<{
  entries: readonly Listed[];
  reasonOf: (notice: Listed) => string;
  heading: string;
  remedy: string;
}>) {
  const columns: readonly DataTableColumn<Row<Listed>>[] = [{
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
    cell: ({ notice }) => reasonOf(notice),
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
