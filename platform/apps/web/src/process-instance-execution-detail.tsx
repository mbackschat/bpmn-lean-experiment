import { useCallback, useEffect, useRef, useState } from "react";
import type { RefObject } from "react";

import { LocalExecutionHistoryTooLongMessage, localExecutionRevisionLimit, ProcessStatus } from "@bpmn-lean/platform-contracts";
import type {
  ProcessInstanceSearchPage,
  PublicCommittedExecution,
  PublicProcessInstanceIdentity,
  StateInstanceFailure,
  StateOccurrenceId,
} from "@bpmn-lean/platform-contracts";
import {
  Button,
  ButtonVariant,
  InlineDisclosure,
  WorkspaceTabs,
} from "@bpmn-lean/platform-ui-kit";

import { useOldAge, useOldSince } from "./answer-age.ts";
import type { AnswerAge } from "./answer-age.ts";
import { CancelProcessDialog } from "./cancel-process-dialog.tsx";
import type { DefinitionApiClient } from "./definitions-api.ts";
import { retainedIncidentActionLabel } from "./incident-action-operation.ts";
import type { IncidentOperationsApi } from "./incident-operations-api.ts";
import { isCancellable, isKnownOver } from "./instance-cancellation.ts";
import { useInstanceWaits, waitNotes } from "./instance-waits.tsx";
import { MuePreviewAlphaProgress } from "./mue-preview-alpha-progress.tsx";
import type { OperatorAuditApi } from "./operator-audit-api.ts";
import type { ProcessExecutionApi, ShownExecution } from "./process-execution-api.ts";
import { ProcessExecutionDetailLoadKind } from "./process-execution-detail-load.ts";
import type { ProcessExecutionDetailLoadState, ProcessExecutionDetailSelection } from "./process-execution-detail-load.ts";
import { ProcessInstanceExecutionDiagram } from "./process-instance-execution-diagram.tsx";
import { missingRevisions, ProcessInstanceExecutionHistory } from "./process-instance-execution-history.tsx";
import { occurrenceRoleLabel } from "./process-instance-position-identity.ts";
import { ProcessOperatorHistory } from "./process-operator-history.tsx";
import styles from "./process-instance-execution-detail.module.css";
import type { OperationsSearch, WorkspaceNavigation } from "./navigation/route-search.ts";
import { findProcessShowcase } from "./process-showcase-catalog.ts";
import { currentStatus, processStopLabels, releasedLabel, stopReasonText } from "./process-stop-label.ts";
import { ProcessDescriptionLink } from "./process-description-link.tsx";
import { InstanceSignalFailures } from "./signal-failure-note.tsx";
import { NoNewerAnswer, OldPart } from "./partial-lists.tsx";
import { NotReadAgain } from "./unread-instances.tsx";
import { owedFocus, queueFocus } from "./queued-focus.ts";
import type { FocusOwed } from "./queued-focus.ts";
import { useExecutionDownload } from "./use-execution-download.ts";
import type { ExecutionDownload } from "./use-execution-download.ts";
import { useInstanceCancellation } from "./use-instance-cancellation.ts";
import type { InstanceCancellation } from "./use-instance-cancellation.ts";

export { ProcessExecutionDetailLoader, ProcessExecutionDetailLoadKind, rereadDelay } from "./process-execution-detail-load.ts";
export type { ProcessExecutionDetailLoadState, ProcessExecutionDetailSelection } from "./process-execution-detail-load.ts";

export type ProcessInstanceExecutionDetailBoundaryProps = Readonly<{
  navigation?: WorkspaceNavigation<OperationsSearch>;
  /** The export alone: whoever loads the instance also owns that reading, and this page ends no more than its download. */
  api: Pick<ProcessExecutionApi, "getExport">;
  definitionApi: Pick<DefinitionApiClient, "getCalledDefinition" | "getPresentation">;
  incidentApi: Pick<IncidentOperationsApi, "submitAction" | "listFailingInstances" | "getInstanceWaitingSteps">;
  /** Whether the reader is at this page, which stays mounted behind another tab. */
  isActive: boolean;
  operatorAuditApi: OperatorAuditApi;
  onBack: () => void;
  onReadAgain: (shown: ProcessExecutionDetailLoadState) => void;
  state: ProcessExecutionDetailSelection;
  /** Whether the platform found the instance in the engine instead of starting it. */
  takenUp: boolean;
  /** What is told of who started it, `null` for a person who may not see that. */
  startedBy: string | null;
  released: InstanceRelease | null;
  /** Leads to the form that sends a Message, with this instance. Absent for a person who may send it none. */
  onSendMessage?: (processInstanceId: string) => void;
}>;

/** Mounts History, Diagram, and export only after one fresh complete publication succeeds. */
export function ProcessInstanceExecutionDetailBoundary({
  api,
  definitionApi,
  incidentApi,
  isActive,
  operatorAuditApi,
  onBack,
  onReadAgain,
  state,
  takenUp,
  startedBy,
  released,
  navigation,
  onSendMessage,
}: ProcessInstanceExecutionDetailBoundaryProps) {
  if (state === null) return null;
  const instance = state.kind === ProcessExecutionDetailLoadKind.Current
    ? state.instance
    : state.requested;
  return (
    <ProcessInstanceExecutionDetail
      key={instance.processInstanceId}
      api={api}
      definitionApi={definitionApi}
      incidentApi={incidentApi}
      isActive={isActive}
      instance={instance}
      onBack={onBack}
      onReadAgain={() => { onReadAgain(state); }}
      operatorAuditApi={operatorAuditApi}
      state={state}
      takenUp={takenUp}
      startedBy={startedBy}
      released={released}
      {...(navigation === undefined ? {} : { navigation })}
      {...(onSendMessage === undefined ? {} : { onSendMessage })}
    />
  );
}

type ProcessInstanceExecutionDetailProps = Readonly<{
  navigation?: WorkspaceNavigation<OperationsSearch>;
  /** The export alone: whoever loads the instance also owns that reading, and this page ends no more than its download. */
  api: Pick<ProcessExecutionApi, "getExport">;
  definitionApi: Pick<DefinitionApiClient, "getCalledDefinition" | "getPresentation">;
  incidentApi: Pick<IncidentOperationsApi, "submitAction" | "listFailingInstances" | "getInstanceWaitingSteps">;
  isActive: boolean;
  instance: PublicProcessInstanceIdentity;
  onBack: () => void;
  onReadAgain: () => void;
  operatorAuditApi: OperatorAuditApi;
  state: ProcessExecutionDetailLoadState;
  takenUp: boolean;
  startedBy: string | null;
  released: InstanceRelease | null;
  /** Leads to the form that sends a Message, with this instance. Absent for a person who may send it none. */
  onSendMessage?: (processInstanceId: string) => void;
}>;

function ProcessInstanceExecutionDetail({
  api,
  definitionApi,
  incidentApi,
  isActive,
  instance,
  onBack,
  onReadAgain,
  operatorAuditApi,
  state,
  takenUp,
  startedBy,
  released,
  navigation,
  onSendMessage,
}: ProcessInstanceExecutionDetailProps) {
  const showcase = findProcessShowcase(instance.definition);
  const [localTab, setTab] = useState("overview");
  const tab = navigation === undefined ? localTab : navigation.search.view === "audit"
    ? "overview" : navigation.search.view ?? "overview";
  const heading = useRef<HTMLHeadingElement>(null);
  // The loading status takes it, or the heading where the publication arrives before the frame the status waits for, as
  // it does from a server that answers within a few milliseconds.
  const focusOwed = useRef<FocusOwed | null>(null);
  const current = state.kind === ProcessExecutionDetailLoadKind.Current ? state.publication.current : null;
  const isOld = useOldSince(state.kind === ProcessExecutionDetailLoadKind.Current ? changingAge(state.publication, released !== null) : undefined) !== null
    || (state.kind === ProcessExecutionDetailLoadKind.Current && isToldUnanswered(state, released !== null));
  const waits = useInstanceWaits(incidentApi, instance.processInstanceId, current, isActive && tab === "diagram" && current !== null && isCancellable(current) && released === null);
  const download = useExecutionDownload(api, instance, isActive);
  const cancellation = useInstanceCancellation(incidentApi, instance.processInstanceId, current, isActive ? onReadAgain : null);

  useEffect(() => {
    if (state.kind === ProcessExecutionDetailLoadKind.Current) queueFocus(heading.current, focusOwed);
  }, [instance, state.kind]);

  const regainFocus = useCallback(() => { queueFocus(heading.current, focusOwed); }, []);

  function selectTab(next: string): void {
    download.drop();
    setTab(next);
    if (navigation !== undefined && (next === "overview" || next === "history" || next === "diagram" || next === "operator-history")) {
      navigation.navigate({ ...navigation.search, view: next });
    }
  }

  /**
   * Operator history stands selected while it is the only tab, so choosing it changes no selection. Its focus is no
   * choice: it also gets that when the tab the reader was at goes with a failed read.
   */
  function chooseLoneTab(target: EventTarget): void {
    if (state.kind === ProcessExecutionDetailLoadKind.Current || tab === "operator-history") return;
    if ((target as HTMLElement).closest('[data-key="operator-history"]') !== null) selectTab("operator-history");
  }

  const semanticTabs = state.kind === ProcessExecutionDetailLoadKind.Current
    ? [{
        id: "overview",
        label: "Overview",
        content: (
          <ExecutionOverview
            download={download}
            instance={instance}
            isOld={isOld}
            publication={state.publication}
          />
        ),
      }, {
        id: "history",
        label: "History",
        content: <ProcessInstanceExecutionHistory batches={state.publication.batches} gaps={state.publication.gaps} inLocalMode={state.publication.inLocalMode} />,
      }, {
        id: "diagram",
        label: "Diagram",
        content: (
          <ProcessInstanceExecutionDiagram
            api={definitionApi}
            current={state.publication.current}
            definition={instance.definition}
            waitNotes={waitNotes(state.publication.current, released === null ? waits : null)}
          />
        ),
      }]
    : [];
  const selectedTab = state.kind === ProcessExecutionDetailLoadKind.Current
    ? tab
    : "operator-history";
  const tabs = [...semanticTabs, {
    id: "operator-history",
    label: "Operator history",
    content: (
      <ProcessOperatorHistory
        api={operatorAuditApi}
        instance={instance}
        isActive={isActive && selectedTab === "operator-history"}
      />
    ),
  }];
  return (
    <section
      className={styles.workspace}
      data-ui="process-execution-detail"
      data-instance-id={instance.processInstanceId}
      aria-labelledby="process-execution-detail-heading"
      data-watches-presses
      onClickCapture={(event) => { chooseLoneTab(event.target); }}
      onKeyDownCapture={(event) => { if (event.key === "Enter" || event.key === " ") chooseLoneTab(event.target); }}
    >
      <div className={styles.header}>
        <div>
          <p className={styles.eyebrow}>Confirmed Process instance</p>
          <h2 id="process-execution-detail-heading" ref={heading} tabIndex={-1}>
            Process instance {instance.processInstanceId}
          </h2>
          <p><code>{instance.definition.processId}</code></p>
          {startedBy === null ? null : <p data-ui="started-by">{startedBy}</p>}
          {navigation === undefined ? null : <ProcessDescriptionLink definition={instance.definition} />}
        </div>
        <div className={styles.headerActions}>
          <Button everyPress variant={ButtonVariant.Secondary} onPress={onBack}>Back to Process instances</Button>
          {onSendMessage === undefined ? null
            : <SendMessageToInstance cancellation={cancellation} current={current} released={released !== null} onSendMessage={() => { onSendMessage(instance.processInstanceId); }} />}
          <CancelInstance cancellation={cancellation} current={current} isActive={isActive} onDialogLost={regainFocus} processInstanceId={instance.processInstanceId} released={released !== null} />
        </div>
      </div>
      <CancellationNotice cancellation={cancellation} onNoticeLost={regainFocus} />
      {state.kind !== ProcessExecutionDetailLoadKind.Current ? null
        // The button goes with the answer, and the focus is not to go with it.
        : <OldInstanceNote publication={state.publication} answeredAtMs={state.answeredAtMs} unanswered={state.unanswered} why={state.why} released={released !== null} onReadAgain={() => { heading.current?.focus(); onReadAgain(); }} />}
      {takenUp ? <TakenUpNote /> : null}
      {released === null ? null : <ReleasedNote release={released} />}
      {isKnownOver(current, cancellation.notice, released !== null) ? null
        : <InstanceSignalFailures api={incidentApi} isActive={isActive} processInstanceId={instance.processInstanceId} />}
      {showcase?.showcase?.mode === "guided" ? (
        <div className={styles.demonstration}>
          <strong>{showcase.title}</strong>
          <p>In the RC demo, participants and services act automatically. This example may finish before you open it. History shows what happened.</p>
          <p role="status" aria-live="polite">{state.kind === ProcessExecutionDetailLoadKind.Current
            ? demonstrationStatus(state.publication.current, isOld)
            : state.kind === ProcessExecutionDetailLoadKind.Failed ? "Process status unavailable" : "Checking process status…"}</p>
          <Button everyPress variant={ButtonVariant.Secondary} onPress={() => selectTab("history")} isDisabled={state.kind !== ProcessExecutionDetailLoadKind.Current}>View execution history</Button>
        </div>
      ) : null}
      <ExecutionAvailability state={state} focusOwed={focusOwed} />
      {state.kind === ProcessExecutionDetailLoadKind.Failed
        ? <UnknownStateNote cancellation={cancellation} current={current} released={released !== null} />
        : null}
      <WorkspaceTabs
        aria-label="Process instance detail"
        selectedKey={selectedTab}
        onSelectionChange={selectTab}
        tabs={tabs}
      />
    </section>
  );
}

/** The age of what may have changed since. Of an instance that is over nothing changes any more. */
function changingAge({ age, current }: Pick<ShownExecution, "age" | "current">, released: boolean): AnswerAge | undefined {
  return isKnownOver(current, null, released) ? undefined : age;
}

/** Whether the page tells of an instance without an age, as in local mode, that it is not read again. One failure can be a server that is just started anew. */
function isToldUnanswered({ publication: { age, current }, unanswered }: Readonly<{ publication: Pick<ShownExecution, "age" | "current">; unanswered: number }>, released: boolean): boolean {
  return age === undefined && unanswered > 1 && !isKnownOver(current, null, released);
}

/**
 * Says of an instance that was read longer ago than permitted since when it may have gone on. Why the server has nothing newer is not
 * told, since it cannot tell a silent engine from a reading that is late for this one instance. Where the server itself gave no answer since
 * `answeredAtMs`, it says only that, with the reason that the server gave (`why`).
 */
export function OldInstanceNote({ publication, answeredAtMs, unanswered, why, released, onReadAgain }: Readonly<{
  publication: Pick<ShownExecution, "age" | "current">; answeredAtMs: number; unanswered: number; why: string | null; released: boolean; onReadAgain: () => void;
}>) {
  const old = useOldAge(changingAge(publication, released));
  if (isToldUnanswered({ publication, unanswered }, released)) return <NotReadAgain sinceMs={answeredAtMs} what="This Process instance">{why === null ? null : ` The platform says: ${why}`}</NotReadAgain>;
  return (
    <OldPart
      old={old}
      what="This Process instance is shown"
      nothingNewer={unanswered > 0 ? <NoNewerAnswer sinceMs={answeredAtMs} what="answer" why={why} /> : old?.cameOld === true
        ? "Nothing newer can be read at the moment: the engine may not be answering or no longer know this instance, or the platform may be behind with its reading. This page tries again by itself."
        : null}
      onReadAgain={onReadAgain}
    >It may have gone on since.</OldPart>
  );
}

export type InstanceRelease = ProcessInstanceSearchPage["released"][number];

/** Stands also where nothing of the instance can be read, since nothing ever was. */
export function ReleasedNote({ release: { releasedAt, lastReadAt } }: Readonly<{ release: InstanceRelease }>) {
  return (
    <p data-ui="released">
      Temporal did not know this instance, so an operator released it at <Moment at={releasedAt} />, and the platform follows it no more. What became of
      it was not known. {lastReadAt === null ? "Steps may be missing, and nobody knows since when." : <>It was last read at <Moment at={lastReadAt} />: what happened after that is missing.</>} The
      Operator history names who released it.
    </p>
  );
}

function Moment({ at }: Readonly<{ at: string }>) {
  return <time dateTime={at}>{new Date(at).toLocaleString()}</time>;
}

export function TakenUpNote() {
  return (
    <p data-ui="taken-up">
      The platform found this instance in the engine and took it up, probably after its own database was restored from a backup. When it
      was started is not known here. Where steps are missing, the History tab names them.
    </p>
  );
}

/**
 * Offers the cancellation of an instance until it is known to be over, also while nothing can be read of it (`null`): an
 * instance whose history is damaged or given up is the one somebody wants to end, and the server needs none of it. What was
 * read may be older than the end, which the answer then tells. It is one button through all readings, so a dialog opened
 * before gives the focus back to it. The end of the instance closes the dialog for good, and with it the button that would
 * get the focus back, so `onDialogLost` is told. A dialog also closes when the browser leads to another tab, over which it
 * would else stand.
 */
export function CancelInstance({ cancellation, current, isActive, onDialogLost, processInstanceId, released }: Readonly<{
  cancellation: InstanceCancellation;
  current: PublicCommittedExecution | null;
  isActive: boolean;
  onDialogLost: () => void;
  processInstanceId: string;
  released: boolean;
}>) {
  const [asked, setAsked] = useState(false);
  const { busy, notice } = cancellation;
  const over = isKnownOver(current, notice, released);
  const isDialogLost = over && asked;
  useEffect(() => {
    if (!isDialogLost) return;
    setAsked(false);
    onDialogLost();
  }, [isDialogLost, onDialogLost]);
  useEffect(() => { if (!isActive) setAsked(false); }, [isActive]);
  if (over) return null;
  return (
    <>
      <Button isDisabled={busy || notice?.resubmit === true} variant={ButtonVariant.Danger} onPress={() => { setAsked(true); }}>Cancel Process</Button>
      <CancelProcessDialog
        isOpen={asked}
        processInstanceId={processInstanceId}
        onCancel={() => { setAsked(false); }}
        onConfirm={() => {
          setAsked(false);
          cancellation.cancel();
        }}
      />
    </>
  );
}

/** Leads to the form that sends a Message, as long as the instance may still wait for one: also while nothing can be read of it. */
export function SendMessageToInstance({ cancellation: { notice }, current, released, onSendMessage }: Readonly<{
  cancellation: InstanceCancellation;
  current: PublicCommittedExecution | null;
  released: boolean;
  onSendMessage: () => void;
}>) {
  return isKnownOver(current, notice, released) ? null : <Button everyPress variant={ButtonVariant.Secondary} onPress={onSendMessage}>Send a Message</Button>;
}

/** Stands beside a failed reading, unless the end is known or an open cancellation already says that it is not. */
export function UnknownStateNote({ cancellation: { notice }, current, released }: Readonly<{
  cancellation: InstanceCancellation;
  current: PublicCommittedExecution | null;
  released: boolean;
}>) {
  if (current !== null || notice?.end === "open" || isKnownOver(current, notice, released)) return null;
  return <p className={styles.status}>Whether this instance still runs is not known here. You can cancel it all the same: if it is over already, nothing changes and you are told so.</p>;
}

/**
 * Stands above the tabs, so that neither a tab nor a failed reading of the instance hides how the cancellation stands. It
 * takes the focus with each answer, so `onNoticeLost` is told when an open one goes with the end of the instance.
 */
export function CancellationNotice({ cancellation: { busy, notice, resubmit }, onNoticeLost }: Readonly<{
  cancellation: InstanceCancellation;
  onNoticeLost: () => void;
}>) {
  const told = useRef<HTMLParagraphElement>(null);
  const stood = useRef(false);
  useEffect(() => {
    if (notice !== null) requestAnimationFrame(() => { told.current?.focus(); });
    else if (stood.current) onNoticeLost();
    stood.current = notice !== null;
  }, [notice, onNoticeLost]);
  if (notice === null) return null;
  return (
    <>
      <p className={styles[notice.tone]} ref={told} role={notice.tone === "error" ? "alert" : "status"} tabIndex={-1}>{notice.message}</p>
      {notice.resubmit ? (
        <div className={styles.actions}><Button everyPress isDisabled={busy} onPress={resubmit}>{retainedIncidentActionLabel("cancelInstance")}</Button></div>
      ) : null}
    </>
  );
}

function demonstrationStatus({ state: { status }, stopped, released }: PublicCommittedExecution, isOld: boolean): string {
  if (released === true) return `${releasedLabel} — open History to see how far the process came.`;
  if (stopped !== undefined) return `${processStopLabels[stopped]} — open History to see how far the process came.`;
  switch (status) {
    case ProcessStatus.Running: return isOld ? "Process was running when it was last read." : "Process running — progress updates automatically.";
    case ProcessStatus.Completed: return "Process completed — open History to explore the recorded steps.";
    case ProcessStatus.Cancelled: return "Process cancelled — open History to inspect what happened.";
    case ProcessStatus.Failed: return "Process failed — inspect the failure details and History.";
    case ProcessStatus.Terminated: return "Process terminated — open History to see where it ended.";
  }
}

/** From here on local mode warns of its limit, while the history can still be saved. */
const warnFromRevision = 12_000;

export function ExecutionOverview({
  download,
  instance,
  isOld = false,
  publication,
}: Readonly<{
  download: Pick<ExecutionDownload, "hasFailed" | "why" | "isPending" | "start">;
  instance: PublicProcessInstanceIdentity;
  isOld?: boolean;
  publication: ShownExecution;
}>) {
  return (
    <section className={styles.overview} data-ui="execution-overview" aria-labelledby="execution-overview-heading">
      <div>
        <p className={styles.eyebrow}>{isOld ? "Last known state" : "Exact current fact"}</p>
        <h3 id="execution-overview-heading">Overview</h3>
      </div>
      <dl className={styles.facts}>
        <Fact label="Process-instance ID" value={instance.processInstanceId} />
        <Fact label="Process ID" value={instance.definition.processId} />
        <Fact label="Definition version" value={String(instance.definition.version)} />
        <Fact label="Source ID" value={instance.definition.source.id} />
        <Fact label="Source digest" value={instance.definition.source.sha256} />
        <Fact label="Semantic profile" value={instance.definition.semanticProfile} />
        <Fact label="Head revision" value={String(publication.headRevision)} />
        <Fact label={isOld ? "Last known status" : "Current status"} value={currentStatus(publication.current)} />
        {publication.current.stopped === undefined ? null
          : <Fact label="Why it stopped" value={stopReasonText(publication.current.stopped, publication.current.stopReason ?? null)} />}
        <Fact label="Logical time" value={`${publication.current.state.logicalTimeMs} ms`} />
        {publication.gaps.length === 0 ? null : (
          <Fact label="History" value={`Incomplete: ${missingRevisions(publication.gaps)} missing (see the History tab)`} />
        )}
      </dl>
      {publication.current.state.failure === undefined ? null : (
        <FailureDetails failure={publication.current.state.failure} />
      )}
      <MuePreviewAlphaProgress
        batches={publication.batches}
        isWhole={publication.gaps.length === 0}
        current={publication.current}
        definition={instance.definition}
      />
      {publication.inLocalMode && publication.headRevision >= warnFromRevision && isCancellable(publication.current) ? (
        <p className={styles.status}>Above {localExecutionRevisionLimit.toLocaleString("en-US")} revisions local mode no longer shows this history here; you can download it now.</p>
      ) : null}
      <div className={styles.actions}>
        <Button everyPress isPending={download.isPending} onPress={download.start}>Download execution history</Button>
      </div>
      {download.hasFailed ? (
        <p className={styles.error} role="alert">
          The execution history was not downloaded. {download.why === null ? null : `${download.why} `}{download.why === LocalExecutionHistoryTooLongMessage
            ? "The History tab keeps what this page has read until the page is read again."
            : "What this page shows is not affected, and you can read the history in the History tab. Try the download again later. For a very long history it may fail each time."}
        </p>
      ) : null}
    </section>
  );
}

function FailureDetails({ failure }: Readonly<{ failure: StateInstanceFailure }>) {
  return (
    <section className={styles.overview} aria-labelledby="process-failure-heading">
      <h4 id="process-failure-heading">Process failure</h4>
      <dl className={styles.facts}>
        <Fact label="Code" value={failure.code} />
        <dt>Message</dt>
        <dd>{failure.message === null ? <span>Absent (null)</span> : <code>{failure.message}</code>}</dd>
      </dl>
      <FailureOccurrence id="failure-occurrence-heading" label="Failed occurrence" occurrence={failure.occurrence} />
      {failure.related.map(({ name, occurrence }, index) => (
        <FailureOccurrence
          id={`failure-related-heading-${index}`}
          key={JSON.stringify([name, occurrence.processInstanceId, occurrence.elementId, occurrence.activation, occurrence.role ?? null])}
          label={`Related occurrence: ${name}`}
          occurrence={occurrence}
        />
      ))}
      <InlineDisclosure title="Exact failure value">
        <pre>{JSON.stringify(failure, null, 2)}</pre>
      </InlineDisclosure>
    </section>
  );
}

function FailureOccurrence({ id, label, occurrence }: Readonly<{
  id: string;
  label: string;
  occurrence: StateOccurrenceId;
}>) {
  return (
    <section className={styles.overview} aria-labelledby={id}>
      <h5 id={id}>{label}</h5>
      <dl className={styles.facts}>
        <Fact label="Process-instance ID" value={occurrence.processInstanceId} />
        <Fact label="Element ID" value={occurrence.elementId} />
        <Fact label="Activation" value={String(occurrence.activation)} />
        {occurrence.role === undefined ? null : <Fact label="Role" value={occurrenceRoleLabel(occurrence.role)} />}
      </dl>
    </section>
  );
}

function Fact({ label, value }: Readonly<{ label: string; value: string }>) {
  return <><dt>{label}</dt><dd><code>{value}</code></dd></>;
}

function ExecutionAvailability({ state, focusOwed }: Readonly<{
  state: ProcessExecutionDetailLoadState;
  focusOwed: RefObject<FocusOwed | null>;
}>) {
  const status = useRef<HTMLParagraphElement>(null);
  // A failure read again keeps its requested instance, so only the first of a row asks for the focus. It is owed only what
  // the reader asked for: a page that reads by itself takes it from no control the reader is at.
  const awaited = state.kind === ProcessExecutionDetailLoadKind.Current ? null : state.requested;
  const asked = state.kind !== ProcessExecutionDetailLoadKind.Failed || state.asked;
  useEffect(() => {
    if (awaited === null) return;
    if (asked) focusOwed.current = owedFocus();
    queueFocus(status.current, focusOwed);
  }, [asked, focusOwed, awaited, state.kind]);
  switch (state.kind) {
    case ProcessExecutionDetailLoadKind.Current:
      return null;
    case ProcessExecutionDetailLoadKind.Pending:
      return <p className={styles.status} ref={status} role="status" tabIndex={-1}>Loading the complete committed execution publication… Operator history remains independent.</p>;
    case ProcessExecutionDetailLoadKind.Failed:
      return <p className={styles.error} ref={status} role="alert" tabIndex={-1}>Committed execution publication unavailable. {state.message} Overview, History, Diagram, and execution export are suppressed. Operator history remains available.{state.again !== null ? " This page reads it again by itself." : null}</p>;
  }
}
