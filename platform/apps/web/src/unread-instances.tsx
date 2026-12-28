import { UnreadCause } from "@bpmn-lean/platform-contracts";
import type { PublicUnreadInstance, PublicUnreadInstances } from "@bpmn-lean/platform-contracts";
import { DataTable, DataTableCardWidth, DataTableResponsiveMode } from "@bpmn-lean/platform-ui-kit";
import type { DataTableColumn } from "@bpmn-lean/platform-ui-kit";

import styles from "./unsupported-entries.module.css";

/** Those of a reading that failed; an instance that only came too late for the list is no failure and has its own line. */
type FailedCause = Exclude<UnreadCause, typeof UnreadCause.NotReadYet>;

const summaries: Readonly<Record<FailedCause, (count: number) => string>> = {
  [UnreadCause.Unanswered]: (count) => count === 1 ? "1 Process instance does not answer" : `${count} Process instances do not answer`,
  [UnreadCause.Unknown]: (count) => count === 1 ? "1 Process instance is not known to the engine" : `${count} Process instances are not known to the engine`,
  [UnreadCause.Unreadable]: (count) => `The state of ${count === 1 ? "1 Process instance" : `${count} Process instances`} cannot be read`,
};

const reasons: Readonly<Record<FailedCause, string>> = {
  [UnreadCause.Unanswered]: "It does not answer",
  [UnreadCause.Unknown]: "The engine does not know it",
  [UnreadCause.Unreadable]: "Its state cannot be read",
};

const columns: readonly DataTableColumn<Failed<PublicUnreadInstance>>[] = [{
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

type Failed<Told extends { cause: UnreadCause }> = Told & Readonly<{ cause: FailedCause }>;

function failed<Told extends { cause: UnreadCause }>(told: Told): told is Failed<Told> {
  return told.cause !== UnreadCause.NotReadYet;
}

/** Whether a list lacks instances that its next reading may bring. */
export function awaitsNewInstances(unread: PublicUnreadInstances | null | undefined): boolean {
  return unread?.causes.some(({ cause }) => cause === UnreadCause.NotReadYet) ?? false;
}

/**
 * The line about instances that began after the list was read. It stands behind the entries, so that they stay in their place
 * when it comes and goes, and is not announced, because on a busy platform it changes with every reading.
 */
export function NewInstances({ unread, entries }: Readonly<{ unread: PublicUnreadInstances | null | undefined; entries: "open tasks" | "incidents, held steps or untaken steps" }>) {
  const count = unread?.causes.find(({ cause }) => cause === UnreadCause.NotReadYet)?.processInstances ?? 0;
  if (count === 0) return null;
  return (
    <div className={styles.notices} data-ui="new-instances">
      <p>{count === 1 ? "1 new Process instance has" : `${count} new Process instances have`} not been read yet. If {count === 1 ? "it has" : "they have"} {entries}, {count === 1 ? "they" : "these"} appear here by themselves.</p>
    </div>
  );
}

/**
 * The line about instances that the platform found in the engine and has not taken up. It stands before the entries, because it can
 * last for as long as a version is missing, and says only what holds for one that has no open task or has ended, too.
 */
export function UnrecordedInstances() {
  return (
    <div className={styles.notices} data-ui="unrecorded-instances">
      <p role="status">The platform found Process instances in the engine that it has not taken up. Their tasks may be missing here. Operators find more about them on the Incidents page.</p>
    </div>
  );
}

/** Says that a list lacks the entries of instances whose reading failed, and which ones when the server tells it to this person. */
export function UnreadInstances({ unread, entries }: Readonly<{ unread: PublicUnreadInstances; entries: "Tasks" | "Incidents, held steps and untaken steps" }>) {
  const heading = "This list is incomplete";
  const causes = unread.causes.filter(failed);
  const instances = unread.instances?.filter(failed);
  if (causes.length === 0) return null;
  return (
    <section className={styles.notices} aria-label={heading}>
      <div role="status">
        <h3>{heading}</h3>
        <p>{entries} of these Process instances may be missing:</p>
        <ul>
          {causes.map(({ cause, processInstances, sinceEpochMs }) => (
            <li key={cause}>{summaries[cause](processInstances)}, since <Since epochMs={sinceEpochMs} />.</li>
          ))}
        </ul>
      </div>
      {instances === undefined ? null : (
        <DataTable
          aria-label="Process instances that could not be read"
          columns={columns}
          responsiveMode={DataTableResponsiveMode.Cards}
          rowId={({ hostingInstance }) => hostingInstance.processInstanceId}
          rows={instances}
        />
      )}
    </section>
  );
}

function Since({ epochMs }: Readonly<{ epochMs: number }>) {
  const since = new Date(epochMs);
  return <time dateTime={since.toISOString()}>{since.toLocaleString()}</time>;
}
