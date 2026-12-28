import { UnreadCause } from "@bpmn-lean/platform-contracts";
import type { PublicUnreadInstance, PublicUnreadInstances } from "@bpmn-lean/platform-contracts";
import { DataTable, DataTableCardWidth, DataTableResponsiveMode } from "@bpmn-lean/platform-ui-kit";
import type { DataTableColumn } from "@bpmn-lean/platform-ui-kit";

import styles from "./unsupported-entries.module.css";

const summaries: Readonly<Record<UnreadCause, (count: number) => string>> = {
  [UnreadCause.Unanswered]: (count) => count === 1 ? "1 Process instance does not answer" : `${count} Process instances do not answer`,
  [UnreadCause.Unknown]: (count) => count === 1 ? "1 Process instance is not known to the engine" : `${count} Process instances are not known to the engine`,
  [UnreadCause.Unreadable]: (count) => `The state of ${count === 1 ? "1 Process instance" : `${count} Process instances`} cannot be read`,
};

const reasons: Readonly<Record<UnreadCause, string>> = {
  [UnreadCause.Unanswered]: "It does not answer",
  [UnreadCause.Unknown]: "The engine does not know it",
  [UnreadCause.Unreadable]: "Its state cannot be read",
};

const columns: readonly DataTableColumn<PublicUnreadInstance>[] = [{
  id: "processId", header: "Process ID", responsiveLabel: "Process ID",
  cell: ({ hostingInstance }) => <code>{hostingInstance.definition.processId}</code>,
}, {
  id: "instance", header: "Process instance", responsiveLabel: "Process instance",
  cell: ({ hostingInstance }) => <code>{hostingInstance.processInstanceId}</code>,
}, {
  id: "reason", header: "Reason", responsiveLabel: "Reason", cardWidth: DataTableCardWidth.Full,
  cell: ({ cause }) => reasons[cause],
}, {
  id: "since", header: "Since", responsiveLabel: "Since", cardWidth: DataTableCardWidth.Full,
  cell: ({ sinceEpochMs }) => <Since epochMs={sinceEpochMs} />,
}];

/** Says that a list lacks the entries of some instances, and which ones when the server tells it to this person. */
export function UnreadInstances({ unread, entries }: Readonly<{ unread: PublicUnreadInstances; entries: "Tasks" | "Incidents, held steps and untaken steps" }>) {
  const heading = "This list is incomplete";
  return (
    <section className={styles.notices} aria-label={heading}>
      <div role="status">
        <h3>{heading}</h3>
        <p>{entries} of these Process instances may be missing:</p>
        <ul>
          {unread.causes.map(({ cause, processInstances, sinceEpochMs }) => (
            <li key={cause}>{summaries[cause](processInstances)}, since <Since epochMs={sinceEpochMs} />.</li>
          ))}
        </ul>
      </div>
      {unread.instances === undefined ? null : (
        <DataTable
          aria-label="Process instances that could not be read"
          columns={columns}
          responsiveMode={DataTableResponsiveMode.Cards}
          rowId={({ hostingInstance }) => hostingInstance.processInstanceId}
          rows={unread.instances}
        />
      )}
    </section>
  );
}

function Since({ epochMs }: Readonly<{ epochMs: number }>) {
  const since = new Date(epochMs);
  return <time dateTime={since.toISOString()}>{since.toLocaleString()}</time>;
}
