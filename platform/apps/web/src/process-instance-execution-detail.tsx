import { useEffect, useMemo, useRef, useState } from "react";
import type { RefObject } from "react";

import { ProcessStatus } from "@bpmn-lean/platform-contracts";
import type {
  CurrentCommittedExecution,
  ExecutionPublicationExport,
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

import { CancelProcessDialog } from "./cancel-process-dialog.tsx";
import type { DefinitionApiClient } from "./definitions-api.ts";
import { retainedIncidentActionLabel } from "./incident-action-operation.ts";
import type { IncidentOperationsApi } from "./incident-operations-api.ts";
import { isCancellable } from "./instance-cancellation.ts";
import { LatestRequest } from "./latest-request.ts";
import { MuePreviewAlphaProgress } from "./mue-preview-alpha-progress.tsx";
import type { OperatorAuditApi } from "./operator-audit-api.ts";
import { downloadExecutionPublication } from "./process-execution-api.ts";
import type { ProcessExecutionApi } from "./process-execution-api.ts";
import { ProcessInstanceExecutionDiagram } from "./process-instance-execution-diagram.tsx";
import { ProcessInstanceExecutionHistory } from "./process-instance-execution-history.tsx";
import { occurrenceRoleLabel } from "./process-instance-position-identity.ts";
import { ProcessOperatorHistory } from "./process-operator-history.tsx";
import styles from "./process-instance-execution-detail.module.css";
import type { OperationsSearch, WorkspaceNavigation } from "./navigation/route-search.ts";
import { findProcessShowcase } from "./process-showcase-catalog.ts";
import { currentStatus, processStopLabels } from "./process-stop-label.ts";
import { ProcessDescriptionLink } from "./process-description-link.tsx";
import { owedFocus, queueFocus } from "./queued-focus.ts";
import type { FocusOwed } from "./queued-focus.ts";
import { useInstanceCancellation } from "./use-instance-cancellation.ts";
import type { InstanceCancellation } from "./use-instance-cancellation.ts";

export enum ProcessExecutionDetailLoadKind {
  Pending = "pending",
  Current = "current",
  Failed = "failed",
}

export type ProcessExecutionDetailLoadState =
  | Readonly<{
      kind: typeof ProcessExecutionDetailLoadKind.Pending;
      requested: PublicProcessInstanceIdentity;
    }>
  | Readonly<{
      kind: typeof ProcessExecutionDetailLoadKind.Current;
      instance: PublicProcessInstanceIdentity;
      publication: ExecutionPublicationExport;
    }>
  | Readonly<{
      kind: typeof ProcessExecutionDetailLoadKind.Failed;
      message: string;
      requested: PublicProcessInstanceIdentity;
    }>;

export type ProcessExecutionDetailSelection = ProcessExecutionDetailLoadState | null;

type PublishSelection = (state: ProcessExecutionDetailSelection) => void;

/** Corroborates a selected public identity with one fresh complete committed publication. */
export class ProcessExecutionDetailLoader {
  readonly #requests = new LatestRequest();
  /** Counts how often an instance was left, by which a reading begun before finds out that nobody waits for it. */
  #left = 0;

  async load(
    requested: PublicProcessInstanceIdentity,
    api: ProcessExecutionApi,
    publish: PublishSelection,
  ): Promise<void> {
    const generation = this.#requests.begin();
    publish({ kind: ProcessExecutionDetailLoadKind.Pending, requested });
    try {
      const publication = await api.getComplete(requested);
      if (this.#requests.isCurrent(generation)) {
        publish({
          kind: ProcessExecutionDetailLoadKind.Current,
          instance: requested,
          publication,
        });
      }
    } catch (cause: unknown) {
      if (this.#requests.isCurrent(generation)) {
        publish({
          kind: ProcessExecutionDetailLoadKind.Failed,
          message: errorMessage(cause),
          requested,
        });
      }
    }
  }

  async refresh(
    previous: Extract<ProcessExecutionDetailLoadState, { kind: "current" }>,
    api: ProcessExecutionApi,
    publish: PublishSelection,
  ): Promise<void> {
    const generation = this.#requests.begin();
    try {
      const publication = await api.getComplete(previous.instance);
      if (!this.#requests.isCurrent(generation)) return;
      if (publication.current.revision < previous.publication.current.revision) {
        throw new TypeError("committed execution revision regressed during polling");
      }
      publish({
        kind: ProcessExecutionDetailLoadKind.Current,
        instance: previous.instance,
        publication,
      });
    } catch (cause: unknown) {
      if (this.#requests.isCurrent(generation)) {
        publish({
          kind: ProcessExecutionDetailLoadKind.Failed,
          message: errorMessage(cause),
          requested: previous.instance,
        });
      }
    }
  }

  /**
   * Reads the instance again and publishes what it read, `null` where it could not. A poll may supersede the first reading;
   * the second supersedes that poll, and no other is due until something is published. Once the instance is left, nothing
   * more is read of it.
   */
  async readAgain(
    previous: ProcessExecutionDetailLoadState,
    api: ProcessExecutionApi,
    publish: PublishSelection,
  ): Promise<CurrentCommittedExecution | null> {
    let read: ProcessExecutionDetailSelection = null;
    const publishRead = (state: ProcessExecutionDetailSelection): void => {
      read = state;
      publish(state);
    };
    const settled = (): ProcessExecutionDetailSelection => read;
    const left = this.#left;
    for (let attempt = 0; attempt < 2 && left === this.#left; attempt += 1) {
      if (previous.kind === ProcessExecutionDetailLoadKind.Current) await this.refresh(previous, api, publishRead);
      else await this.load(previous.requested, api, publishRead);
      const state = settled();
      if (state?.kind === ProcessExecutionDetailLoadKind.Current) return state.publication.current;
      if (state?.kind === ProcessExecutionDetailLoadKind.Failed) return null;
    }
    return null;
  }

  clear(api: ProcessExecutionApi, publish: PublishSelection): void {
    this.invalidate(api);
    publish(null);
  }

  invalidate(api: ProcessExecutionApi): void {
    this.#left += 1;
    this.#requests.invalidate();
    api.invalidate();
  }
}

export type ProcessInstanceExecutionDetailBoundaryProps = Readonly<{
  navigation?: WorkspaceNavigation<OperationsSearch>;
  api: ProcessExecutionApi;
  definitionApi: Pick<DefinitionApiClient, "getPresentation">;
  incidentApi: Pick<IncidentOperationsApi, "submitAction">;
  operatorAuditApi: OperatorAuditApi;
  onBack: () => void;
  /** Reads the shown instance again, `null` where it could not. */
  onReadAgain: (shown: ProcessExecutionDetailLoadState) => Promise<CurrentCommittedExecution | null>;
  onUnavailable: (requested: PublicProcessInstanceIdentity, message: string) => void;
  state: ProcessExecutionDetailSelection;
}>;

/** Mounts History, Diagram, and export only after one fresh complete publication succeeds. */
export function ProcessInstanceExecutionDetailBoundary({
  api,
  definitionApi,
  incidentApi,
  operatorAuditApi,
  onBack,
  onReadAgain,
  onUnavailable,
  state,
  navigation,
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
      instance={instance}
      onBack={onBack}
      onReadAgain={async () => await onReadAgain(state)}
      onUnavailable={(message) => { onUnavailable(instance, message); }}
      operatorAuditApi={operatorAuditApi}
      state={state}
      {...(navigation === undefined ? {} : { navigation })}
    />
  );
}

type ProcessInstanceExecutionDetailProps = Readonly<{
  navigation?: WorkspaceNavigation<OperationsSearch>;
  api: ProcessExecutionApi;
  definitionApi: Pick<DefinitionApiClient, "getPresentation">;
  incidentApi: Pick<IncidentOperationsApi, "submitAction">;
  instance: PublicProcessInstanceIdentity;
  onBack: () => void;
  onReadAgain: () => Promise<CurrentCommittedExecution | null>;
  onUnavailable: (message: string) => void;
  operatorAuditApi: OperatorAuditApi;
  state: ProcessExecutionDetailLoadState;
}>;

function ProcessInstanceExecutionDetail({
  api,
  definitionApi,
  incidentApi,
  instance,
  onBack,
  onReadAgain,
  onUnavailable,
  operatorAuditApi,
  state,
  navigation,
}: ProcessInstanceExecutionDetailProps) {
  const showcase = findProcessShowcase(instance.definition);
  const [localTab, setTab] = useState("overview");
  const tab = navigation === undefined ? localTab : navigation.search.view === "audit"
    ? "overview" : navigation.search.view ?? "overview";
  const [downloadStatus, setDownloadStatus] = useState<"pending" | null>(null);
  const heading = useRef<HTMLHeadingElement>(null);
  const interactiveFocusClaimed = useRef(false);
  // The loading status takes it, or the heading where the publication arrives before the frame the status waits for, as
  // it does from a server that answers within a few milliseconds.
  const focusOwed = useRef<FocusOwed | null>(null);
  const downloadRequests = useMemo(() => new LatestRequest(), []);
  const cancellation = useInstanceCancellation(incidentApi, instance.processInstanceId, onReadAgain);

  useEffect(() => {
    interactiveFocusClaimed.current = false;
  }, [instance]);

  useEffect(() => {
    if (
      state.kind === ProcessExecutionDetailLoadKind.Current &&
      !interactiveFocusClaimed.current
    ) {
      queueFocus(heading.current, focusOwed);
    }
  }, [instance, state.kind]);

  useEffect(() => {
    return () => {
      downloadRequests.invalidate();
      api.invalidate();
    };
  }, [api, downloadRequests, instance]);

  async function download(): Promise<void> {
    if (state.kind !== ProcessExecutionDetailLoadKind.Current) return;
    const generation = downloadRequests.begin();
    setDownloadStatus("pending");
    try {
      const exact = await api.getExport(instance);
      if (!downloadRequests.isCurrent(generation)) return;
      downloadExecutionPublication(exact);
    } catch (cause: unknown) {
      if (!downloadRequests.isCurrent(generation)) return;
      onUnavailable(errorMessage(cause));
    } finally {
      if (downloadRequests.isCurrent(generation)) setDownloadStatus(null);
    }
  }

  function selectTab(next: string): void {
    downloadRequests.invalidate();
    setDownloadStatus(null);
    setTab(next);
    if (navigation !== undefined && (next === "overview" || next === "history" || next === "diagram" || next === "operator-history")) {
      navigation.navigate({ ...navigation.search, view: next });
    }
  }

  const semanticTabs = state.kind === ProcessExecutionDetailLoadKind.Current
    ? [{
        id: "overview",
        label: "Overview",
        content: (
          <ExecutionOverview
            busy={downloadStatus === "pending"}
            instance={instance}
            onDownload={() => { void download(); }}
            publication={state.publication}
          />
        ),
      }, {
        id: "history",
        label: "History",
        content: <ProcessInstanceExecutionHistory batches={state.publication.batches} />,
      }, {
        id: "diagram",
        label: "Diagram",
        content: (
          <ProcessInstanceExecutionDiagram
            api={definitionApi}
            current={state.publication.current}
            definition={instance.definition}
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
        isActive={selectedTab === "operator-history"}
      />
    ),
  }];
  return (
    <section
      className={styles.workspace}
      data-ui="process-execution-detail"
      data-instance-id={instance.processInstanceId}
      aria-labelledby="process-execution-detail-heading"
      onFocusCapture={(event) => {
        const target = event.target as HTMLElement;
        const role = target.getAttribute("role");
        if (target !== heading.current && role !== "status" && role !== "alert") {
          interactiveFocusClaimed.current = true;
        }
        if (
          state.kind !== ProcessExecutionDetailLoadKind.Current &&
          target.closest('[data-key="operator-history"]') !== null
        ) {
          if (tab !== "operator-history") selectTab("operator-history");
        }
      }}
    >
      <div className={styles.header}>
        <div>
          <p className={styles.eyebrow}>Confirmed Process instance</p>
          <h2 id="process-execution-detail-heading" ref={heading} tabIndex={-1}>
            Process instance {instance.processInstanceId}
          </h2>
          <p><code>{instance.definition.processId}</code></p>
          {navigation === undefined ? null : <ProcessDescriptionLink definition={instance.definition} />}
        </div>
        <div className={styles.headerActions}>
          <Button variant={ButtonVariant.Secondary} onPress={onBack}>Back to Process instances</Button>
          {state.kind === ProcessExecutionDetailLoadKind.Current ? (
            <CancelInstance cancellation={cancellation} current={state.publication.current} />
          ) : null}
        </div>
      </div>
      <CancellationNotice cancellation={cancellation} />
      {showcase?.showcase?.mode === "guided" ? (
        <div className={styles.demonstration}>
          <strong>{showcase.title}</strong>
          <p>In the RC demo, participants and services act automatically. This example may finish before you open it. History shows what happened.</p>
          <p role="status" aria-live="polite">{state.kind === ProcessExecutionDetailLoadKind.Current
            ? demonstrationStatus(state.publication.current)
            : state.kind === ProcessExecutionDetailLoadKind.Failed ? "Process status unavailable" : "Checking process status…"}</p>
          <Button variant={ButtonVariant.Secondary} onPress={() => selectTab("history")} isDisabled={state.kind !== ProcessExecutionDetailLoadKind.Current}>View execution history</Button>
        </div>
      ) : null}
      <ExecutionAvailability state={state} focusOwed={focusOwed} />
      <WorkspaceTabs
        aria-label="Process instance detail"
        selectedKey={selectedTab}
        onSelectionChange={selectTab}
        tabs={tabs}
      />
    </section>
  );
}

/** Offers the cancellation of a running instance; what was read of it may be older than its end, which the answer then tells. */
export function CancelInstance({ cancellation, current }: Readonly<{
  cancellation: InstanceCancellation;
  current: CurrentCommittedExecution;
}>) {
  const [asked, setAsked] = useState(false);
  const { busy, notice } = cancellation;
  if (!isCancellable(current) || notice?.over === true) return null;
  return (
    <>
      <Button isDisabled={busy || notice?.resubmit === true} variant={ButtonVariant.Danger} onPress={() => { setAsked(true); }}>Cancel Process</Button>
      <CancelProcessDialog
        isOpen={asked}
        onCancel={() => { setAsked(false); }}
        onConfirm={() => {
          setAsked(false);
          cancellation.cancel();
        }}
      />
    </>
  );
}

/** Stands above the tabs, so that neither a tab nor a failed reading of the instance hides how the cancellation stands. */
export function CancellationNotice({ cancellation: { busy, notice, resubmit } }: Readonly<{ cancellation: InstanceCancellation }>) {
  const told = useRef<HTMLParagraphElement>(null);
  useEffect(() => {
    if (notice !== null) requestAnimationFrame(() => { told.current?.focus(); });
  }, [notice]);
  if (notice === null) return null;
  return (
    <>
      <p className={styles[notice.tone]} ref={told} role={notice.tone === "error" ? "alert" : "status"} tabIndex={-1}>{notice.message}</p>
      {notice.resubmit ? (
        <div className={styles.actions}><Button isDisabled={busy} onPress={resubmit}>{retainedIncidentActionLabel("cancelInstance")}</Button></div>
      ) : null}
    </>
  );
}

function demonstrationStatus({ state: { status }, stopped }: CurrentCommittedExecution): string {
  if (stopped !== undefined) return `${processStopLabels[stopped]} — open History to see how far the process came.`;
  switch (status) {
    case ProcessStatus.Running: return "Process running — progress updates automatically.";
    case ProcessStatus.Completed: return "Process completed — open History to explore the recorded steps.";
    case ProcessStatus.Cancelled: return "Process cancelled — open History to inspect what happened.";
    case ProcessStatus.Failed: return "Process failed — inspect the failure details and History.";
    case ProcessStatus.Terminated: return "Process terminated — open History to see where it ended.";
  }
}

function ExecutionOverview({
  busy,
  instance,
  onDownload,
  publication,
}: Readonly<{
  busy: boolean;
  instance: PublicProcessInstanceIdentity;
  onDownload: () => void;
  publication: ExecutionPublicationExport;
}>) {
  return (
    <section className={styles.overview} data-ui="execution-overview" aria-labelledby="execution-overview-heading">
      <div>
        <p className={styles.eyebrow}>Exact current fact</p>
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
        <Fact label="Current status" value={currentStatus(publication.current)} />
        <Fact label="Logical time" value={`${publication.current.state.logicalTimeMs} ms`} />
      </dl>
      {publication.current.state.failure === undefined ? null : (
        <FailureDetails failure={publication.current.state.failure} />
      )}
      <MuePreviewAlphaProgress
        batches={publication.batches}
        current={publication.current}
        definition={instance.definition}
      />
      <div className={styles.actions}>
        <Button isPending={busy} onPress={onDownload}>Download execution history</Button>
      </div>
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
  useEffect(() => {
    if (state.kind === ProcessExecutionDetailLoadKind.Current) return;
    focusOwed.current = owedFocus();
    queueFocus(status.current, focusOwed);
  }, [focusOwed, state]);
  switch (state.kind) {
    case ProcessExecutionDetailLoadKind.Current:
      return null;
    case ProcessExecutionDetailLoadKind.Pending:
      return <p className={styles.status} ref={status} role="status" tabIndex={-1}>Loading the complete committed execution publication… Operator history remains independent.</p>;
    case ProcessExecutionDetailLoadKind.Failed:
      return <p className={styles.error} ref={status} role="alert" tabIndex={-1}>Committed execution publication unavailable. {state.message} Overview, History, Diagram, and execution export are suppressed. Operator history remains available.</p>;
  }
}

function errorMessage(error: unknown): string {
  return error instanceof Error ? error.message : "Unknown execution publication failure";
}
