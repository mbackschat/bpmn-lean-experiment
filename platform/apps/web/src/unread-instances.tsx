import { isFailedReading, UnreadCause } from "@bpmn-lean/platform-contracts";
import type { AwaitedReading, PublicAgedReadings, PublicUnreadInstance, PublicUnreadInstances } from "@bpmn-lean/platform-contracts";
import { Button, ButtonVariant, DataTable, DataTableCardWidth, DataTableResponsiveMode } from "@bpmn-lean/platform-ui-kit";
import type { DataTableColumn } from "@bpmn-lean/platform-ui-kit";
import type { ReactNode } from "react";

import { useIsFirstTime } from "./answer-age.ts";
import type { OldAge } from "./answer-age.ts";
import { RefreshNote } from "./refresh-note.tsx";
import styles from "./unsupported-entries.module.css";

/** Those of a reading that failed; an instance that is new or was just changed is no failure and has its own line. */
type FailedCause = Exclude<UnreadCause, AwaitedReading>;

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
  return isFailedReading(told.cause);
}

/** Whether a reading is to come of an instance that is new or was changed, so that the list has more soon. */
export function awaitsReadings(unread: PublicUnreadInstances | null | undefined): boolean {
  return unread?.causes.some(({ cause }) => !isFailedReading(cause)) ?? false;
}

/**
 * The line that says how old a list is. It stands before the entries, because a person judges them by it. Only that the
 * engine is silent is announced: on a busy platform the other changes with every reading.
 *
 * `aged` is what the server tells of a list that was old when it gave it. One that has become so on the page since holds a reading of
 * `oldSinceEpochMs`, and nobody has counted how many more are as old.
 */
export function AgedReadings({ aged, oldSinceEpochMs }: Readonly<{ aged: PublicAgedReadings | null | undefined; oldSinceEpochMs: number | null }>) {
  if (aged === null || aged === undefined) {
    return oldSinceEpochMs === null ? null : (
      <div className={styles.notices} data-ui="aged-readings">
        <p>The oldest reading behind this list is from <Since epochMs={oldSinceEpochMs} />. What the list shows may have changed since.</p>
      </div>
    );
  }
  const { processInstances, ofProcessInstances, oldestEpochMs, nothingReadSinceEpochMs } = aged;
  return (
    <div className={styles.notices} data-ui="aged-readings">
      {nothingReadSinceEpochMs !== null
        ? <p role="status">Nothing has been read from the engine since <Since epochMs={nothingReadSinceEpochMs} />. This list is as it was then, and its oldest reading is from <Since epochMs={oldestEpochMs} />.</p>
        : <p>{`${processInstances} of ${ofProcessInstances} open Process instances ${processInstances === 1 ? "was" : "were"} read some time ago, the oldest at `}<Since epochMs={oldestEpochMs} />. What they show here may have changed since.</p>}
    </div>
  );
}

/**
 * The quiet line about a list that follows what the engine reports: since when it knows each instance from the instance itself. It is no
 * warning and stands behind everything, and is not announced, because it changes with every reading. It holds for a list that a page kept, too,
 * so it stands beside `OldReading` and `NotReadAgain`, which say how old that one is.
 */
export function CheckedInstances({ sinceEpochMs }: Readonly<{ sinceEpochMs: number | null | undefined }>) {
  return sinceEpochMs === null || sinceEpochMs === undefined ? null : (
    <div className={styles.notices} data-ui="checked-instances">
      <p>Every Process instance behind this list was checked by itself at <Since epochMs={sinceEpochMs} /> or later. Between two such checks the platform goes by the changes that the engine reports.</p>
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
 * The line about instances whose next reading is to come, because they are new or an operator just did something with them. Nothing here
 * tells the two apart, so it does not say that one was never read. It stands behind the entries, so that they stay in their place when it
 * comes and goes, and is not announced, because on a busy platform it changes with every reading.
 *
 * An instance of which only a task was completed counts where the list `isEmpty`, which would else seem to say that nothing follows.
 * Beside entries the line would come and go with everybody's work, and those of the instance say it of themselves.
 */
export function NewInstances({ unread, entries, isEmpty }: Readonly<{
  unread: PublicUnreadInstances | null | undefined; entries: "new tasks" | "incidents, held steps, untaken steps and waiting steps"; isEmpty: boolean;
}>) {
  const count = (unread?.causes ?? [])
    .filter(({ cause }) => cause === UnreadCause.NotReadYet || (isEmpty && cause === UnreadCause.TaskCompleted))
    .reduce((sum, { processInstances }) => sum + processInstances, 0);
  if (count === 0) return null;
  const instances = count === 1 ? "1 Process instance" : `${count} Process instances`;
  return (
    <div className={styles.notices} data-ui="new-instances">
      <p>{isEmpty ? `Checking ${instances} for ${entries}.` : `Updating ${instances}. Some entries may have changed.`}</p>
    </div>
  );
}

/** The line about a list, or another part of a page, that the server did not give again. It stands before what is as it was at `sinceMs`. */
export function NotReadAgain({ sinceMs, what = "This list", children }: Readonly<{ sinceMs: number | null; what?: string; children?: ReactNode }>) {
  return sinceMs === null ? null : (
    <div className={styles.notices} data-ui="not-read-again">
      <p role="status">{what} could not be read again since <Since epochMs={sinceMs} />. It is shown as it was then.{children}</p>
    </div>
  );
}

/**
 * The line about an old part of a page, with the button to read it again. Its age goes on counting and is not announced; `nothingNewer`
 * is, which therefore stays the same for as long as nothing newer comes, and names no time that moves. Near the permitted age the line can
 * come and go, so it is announced only the first time.
 */
export function OldPart({ old, what, nothingNewer = null, children, onReadAgain }: Readonly<{
  old: OldAge | null; what: string; nothingNewer?: ReactNode; children: ReactNode; onReadAgain: () => void;
}>) {
  const isFirstTime = useIsFirstTime(old !== null && nothingNewer !== null);
  return old === null ? null : (
    <div className={styles.notices} data-ui="old-part">
      <p>{what} as of <Since epochMs={old.sinceEpochMs} />, {old.words} ago. {children}</p>
      {nothingNewer === null ? null : <p {...(isFirstTime ? { role: "status" } : {})}>{nothingNewer}</p>}
      <div><Button everyPress variant={ButtonVariant.Secondary} onPress={onReadAgain}>Read again</Button></div>
    </div>
  );
}

/** What `OldPart` announces where the server itself gave no answer since `sinceMs`, which is later than the time that the old part is from. `why` is the server's own reason. */
export function NoNewerAnswer({ sinceMs, what, why = null }: Readonly<{ sinceMs: number; what: "answer" | "numbers"; why?: string | null }>) {
  return <>The platform has given no newer {what} since <Since epochMs={sinceMs} />. {why === null ? null : `It says: ${why} `}This page tries again by itself.</>;
}

/** The note about a part of a page that is old and being read again. It takes no room, since it goes as soon as the answer is there. */
export function OldReading({ sinceMs, what = "This list" }: Readonly<{ sinceMs: number | null; what?: string }>) {
  return sinceMs === null ? null : <RefreshNote>{what} is from <Since epochMs={sinceMs} />. It is being read again…</RefreshNote>;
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
 * somebody has dealt with the loss. Nothing here tells whether such an instance has ended, or was recorded again meanwhile.
 */
export function LostRecords({ count, entries, children }: Readonly<{
  count: number | null | undefined;
  entries: "tasks may be missing here" | "tasks may be missing on the Work page" | "incidents, held steps, untaken steps and waiting steps may be missing here";
  children?: ReactNode;
}>) {
  if (count === null || count === undefined) return null;
  return (
    <div className={styles.notices} data-ui="lost-records">
      <p role="status">The platform lost its record of {count === 1 ? "1 Process instance" : `${count} Process instances`} and cannot tell which. {count === 1 ? "Its" : "Their"} {entries}. {children}</p>
    </div>
  );
}

/** Says that a list lacks the entries of instances whose reading failed, and which ones when the server tells it to this person. */
export function UnreadInstances({ unread, entries }: Readonly<{ unread: PublicUnreadInstances; entries: "Tasks" | "Incidents, held steps, untaken steps and waiting steps" }>) {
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
          <p>{unread.unnamed === 1 ? "The platform cannot read its record of 1 of them, so it cannot be named here." : `The platform cannot read its records of ${unread.unnamed} of them, so they cannot be named here.`}</p>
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

export function Since({ epochMs }: Readonly<{ epochMs: number }>) {
  const since = new Date(epochMs);
  return <time dateTime={since.toISOString()}>{since.toLocaleString()}</time>;
}
