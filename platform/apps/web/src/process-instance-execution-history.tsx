import {
  ExecutionInputKind,
  ExecutionRoleKind,
} from "@bpmn-lean/platform-contracts";
import type {
  CommittedTransitionBatch,
  CommittedTransitionRecord,
  ExecutionHistoryGap,
  ExecutionRole,
} from "@bpmn-lean/platform-contracts";

import styles from "./process-instance-execution-history.module.css";

export type ProcessInstanceExecutionHistoryProps = Readonly<{
  batches: readonly CommittedTransitionBatch[];
  gaps: readonly ExecutionHistoryGap[];
  inLocalMode: boolean;
}>;

const rangesNamed = 3;

/** The revisions that `gaps` leave out, in words: the first ranges, and how many more there are. */
export function missingRevisions(gaps: readonly ExecutionHistoryGap[]): string {
  const ranges = gaps.slice(0, rangesNamed).map(({ afterRevision, throughRevision }) =>
    afterRevision + 1 === throughRevision ? String(throughRevision) : `${String(afterRevision + 1)} to ${String(throughRevision)}`);
  return `${gaps.length === 1 && gaps[0]!.afterRevision + 1 === gaps[0]!.throughRevision ? "revision" : "revisions"} ${ranges.reduce((all, next) => `${all}, ${next}`)}${
    gaps.length > rangesNamed ? ` and ${String(gaps.length - rangesNamed)} more range${gaps.length === rangesNamed + 1 ? "" : "s"}` : ""}`;
}

/** Revision-ordered semantic history. Every row is one published kernel micro-step, or what is missing in its place. */
export function ProcessInstanceExecutionHistory({
  batches,
  gaps,
  inLocalMode,
}: ProcessInstanceExecutionHistoryProps) {
  const entries = [
    ...batches.flatMap((batch) => batch.transitions.map((record) => ({ revision: record.revision, commandId: batch.commandId, record }))),
    ...gaps.map((gap) => ({ revision: gap.afterRevision + 1, gap })),
  ].sort((left, right) => left.revision - right.revision);
  return (
    <section className={styles.panel} data-ui="execution-history" aria-labelledby="execution-history-heading">
      <div>
        <p className={styles.eyebrow}>Committed semantic history</p>
        <h3 id="execution-history-heading">History</h3>
        <p className={styles.summary}>Every record is one committed engine step in revision order: what caused it and the element it acted on. Records of one command share its command ID. An element of a called Process has the ID of its own model here, which can be the same as one of this Process.</p>
        {inLocalMode ? (
          <p className={styles.summary} data-ui="local-mode-history">
            In local mode a complete history is not guaranteed. This server reads the steps only when somebody opens the instance, downloads its history or
            asks for the metrics of its version. Steps that Temporal has deleted by then are missing.
          </p>
        ) : null}
      </div>
      <ol className={styles.records}>
        {entries.map((entry) => "gap" in entry ? (
          <li key={entry.revision} className={styles.record} data-gap={entry.revision}>
            <MissingRecords gap={entry.gap} />
          </li>
        ) : (
          <li key={entry.revision} className={styles.record} data-revision={entry.revision}>
            <TransitionRecord commandId={entry.commandId} record={entry.record} />
          </li>
        ))}
      </ol>
    </section>
  );
}

function MissingRecords({ gap }: Readonly<{ gap: ExecutionHistoryGap }>) {
  const noticedAt = new Date(gap.noticedAtEpochMs);
  const range = missingRevisions([gap]);
  return (
    <>
      <div className={styles.recordHeading}>
        <strong>The platform can no longer reach these steps</strong>
        <span>{range[0]!.toUpperCase()}{range.slice(1)}</span>
      </div>
      <dl className={styles.facts}>
        <dt>Noticed</dt><dd><time dateTime={noticedAt.toISOString()}>{noticedAt.toLocaleString()}</time></dd>
        {gap.early === undefined ? null : (
          <>
            <dt>Unexpected</dt>
            <dd>
              Somebody deleted these steps in Temporal before their time, or the platform was connected to another server, or it could not read for how
              long Temporal keeps them, which the log of the recovery Worker then says. The platform looked for them for a day.
            </dd>
          </>
        )}
      </dl>
    </>
  );
}

function TransitionRecord({
  commandId,
  record,
}: Readonly<{ commandId: string; record: CommittedTransitionRecord }>) {
  return (
    <>
      <div className={styles.recordHeading}>
        <strong>{roleTitle(record.role)}</strong>
        <span>Revision {record.revision}</span>
      </div>
      <dl className={styles.facts}>
        <Fact label="Command ID" value={commandId} />
        <RoleFact role={record.role} />
        {record.element === null ? <><dt>Element</dt><dd>None</dd></> : <Fact label="Element" value={record.element} />}
        {record.sourceType === null ? null : <Fact label="Element type" value={record.sourceType} />}
      </dl>
    </>
  );
}

function roleTitle(role: ExecutionRole): string {
  switch (role.kind) {
    case ExecutionRoleKind.Input:
      return inputTitle(role.input);
    case ExecutionRoleKind.Signal:
      return "Signal";
    case ExecutionRoleKind.Arrive:
      return "Sequence Flow arrival";
    case ExecutionRoleKind.Idle:
      return "Scope idle";
  }
}

function inputTitle(input: ExecutionInputKind): string {
  switch (input) {
    case ExecutionInputKind.Start:
      return "Start";
    case ExecutionInputKind.Command:
      return "Command";
    case ExecutionInputKind.Deliver:
      return "Delivery";
    case ExecutionInputKind.TimerFire:
      return "Timer or job firing";
    case ExecutionInputKind.EffectResult:
      return "Effect result";
    case ExecutionInputKind.CancelInstance:
      return "Instance cancellation";
  }
}

function RoleFact({ role }: Readonly<{ role: ExecutionRole }>) {
  switch (role.kind) {
    case ExecutionRoleKind.Input:
      return <Fact label="Input" value={role.input} />;
    case ExecutionRoleKind.Signal:
      return <Fact label="Signal" value={role.signal} />;
    case ExecutionRoleKind.Arrive:
      return <Fact label="Sequence Flow" value={role.flow} />;
    case ExecutionRoleKind.Idle:
      return null;
  }
}

function Fact({ label, value }: Readonly<{ label: string; value: string }>) {
  return <><dt>{label}</dt><dd><code>{value}</code></dd></>;
}
