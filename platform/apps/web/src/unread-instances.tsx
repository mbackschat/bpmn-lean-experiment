import { UnreadCause } from "@bpmn-lean/platform-contracts";
import type { PublicAgedReadings, PublicUnreadInstance, PublicUnreadInstances } from "@bpmn-lean/platform-contracts";
import { DataTable, DataTableCardWidth, DataTableResponsiveMode } from "@bpmn-lean/platform-ui-kit";
import type { DataTableColumn } from "@bpmn-lean/platform-ui-kit";
import type { ReactNode } from "react";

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

/** Whether a list lacks instances that no reading has come to yet. */
export function lacksNewInstances(unread: PublicUnreadInstances | null | undefined): boolean {
  return unread?.causes.some(({ cause }) => cause === UnreadCause.NotReadYet) ?? false;
}

/**
 * The line that says how old a list is. It stands before the entries, because a person judges them by it. Only that the
 * engine is silent is announced: on a busy platform the other changes with every reading.
 */
export function AgedReadings({ aged }: Readonly<{ aged: PublicAgedReadings | null | undefined }>) {
  if (aged === null || aged === undefined) return null;
  const { processInstances, ofProcessInstances, oldestEpochMs, nothingReadSinceEpochMs } = aged;
  return (
    <div className={styles.notices} data-ui="aged-readings">
      {nothingReadSinceEpochMs !== null
        ? <p role="status">Nothing has been read from the engine since <Since epochMs={nothingReadSinceEpochMs} />. This list is as it was then, and its oldest reading is from <Since epochMs={oldestEpochMs} />.</p>
        : <p>{`${processInstances} of ${ofProcessInstances} open Process instances ${processInstances === 1 ? "was" : "were"} read some time ago, the oldest at `}<Since epochMs={oldestEpochMs} />. What they show here may have changed since.</p>}
    </div>
  );
}

/** Says how many entries are not shown, and by `children` when they will be. */
export function OmittedEntries({ entries, children }: Readonly<{
  entries: readonly Readonly<{ name: string; shown: number | undefined; omitted: number | undefined }>[];
  children: ReactNode;
}>) {
  const lines = entries.flatMap(({ name, shown = 0, omitted }) =>
    omitted === undefined ? [] : [`${shown} of ${shown + omitted} ${name} are shown.`]);
  return lines.length === 0 ? null : (
    <div className={styles.notices} data-ui="omitted-entries">
      <p>{lines.map((line) => `${line} `)}{children}</p>
    </div>
  );
}

/**
 * The line about instances that no reading of the list has come to yet, most often because they are new. It stands behind the entries, so that they stay in their place
 * when it comes and goes, and is not announced, because on a busy platform it changes with every reading.
 */
export function NewInstances({ unread, entries }: Readonly<{ unread: PublicUnreadInstances | null | undefined; entries: "open tasks" | "incidents, held steps or untaken steps" }>) {
  const count = unread?.causes.find(({ cause }) => cause === UnreadCause.NotReadYet)?.processInstances ?? 0;
  if (count === 0) return null;
  return (
    <div className={styles.notices} data-ui="new-instances">
      <p>{count === 1 ? "1 Process instance has" : `${count} Process instances have`} not been read yet. If {count === 1 ? "it has" : "they have"} {entries}, {count === 1 ? "they" : "these"} are added here by themselves.</p>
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

/**
 * The line about instances of which the platform has lost its own record. It stands before the entries, because it lasts until
 * the database is put back. Nothing here tells whether such an instance has ended.
 */
export function LostRecords({ count, entries, children }: Readonly<{
  count: number | null | undefined; entries: "tasks" | "incidents, held steps and untaken steps"; children: ReactNode;
}>) {
  if (count === null || count === undefined) return null;
  const which = count === 1 ? "If that one is still running, its" : "Where one of them is still running, its";
  return (
    <div className={styles.notices} data-ui="lost-records">
      <p role="status">The platform has lost its record of {count === 1 ? "1 Process instance" : `${count} Process instances`} and cannot tell which. {which} {entries} are missing here. {children}</p>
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
        {unread.unnamed === undefined ? null : (
          <p>{unread.unnamed === 1 ? "The record of 1 of them is damaged, so that it cannot be named here." : `The records of ${unread.unnamed} of them are damaged, so that they cannot be named here.`}</p>
        )}
      </div>
      {instances === undefined || unread.omittedInstances === undefined ? null : (
        <p>{instances.length} of {instances.length + unread.omittedInstances} are named: those that could not be read for the longest time.</p>
      )}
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
