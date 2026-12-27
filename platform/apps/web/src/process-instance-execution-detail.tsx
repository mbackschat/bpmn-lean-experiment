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

import type { DefinitionApiClient } from "./definitions-api.ts";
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
import { processStopLabels } from "./process-stop-label.ts";
import { ProcessDescriptionLink } from "./process-description-link.tsx";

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

  clear(api: ProcessExecutionApi, publish: PublishSelection): void {
    this.invalidate(api);
    publish(null);
  }

  invalidate(api: ProcessExecutionApi): void {
    this.#requests.invalidate();
    api.invalidate();
  }
}

export type ProcessInstanceExecutionDetailBoundaryProps = Readonly<{
  navigation?: WorkspaceNavigation<OperationsSearch>;
  api: ProcessExecutionApi;
  definitionApi: Pick<DefinitionApiClient, "getPresentation">;
  operatorAuditApi: OperatorAuditApi;
  onBack: () => void;
  onUnavailable: (requested: PublicProcessInstanceIdentity, message: string) => void;
  state: ProcessExecutionDetailSelection;
}>;

/** Mounts History, Diagram, and export only after one fresh complete publication succeeds. */
export function ProcessInstanceExecutionDetailBoundary({
  api,
  definitionApi,
  operatorAuditApi,
  onBack,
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
      api={api}
      definitionApi={definitionApi}
      instance={instance}
      onBack={onBack}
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
  instance: PublicProcessInstanceIdentity;
  onBack: () => void;
  onUnavailable: (message: string) => void;
  operatorAuditApi: OperatorAuditApi;
  state: ProcessExecutionDetailLoadState;
}>;

function ProcessInstanceExecutionDetail({
  api,
  definitionApi,
  instance,
  onBack,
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
  // Loading owes the reader one focus: the status takes it, or the heading where the publication arrives before the
  // frame the status waits for, as it does from a server that answers within a few milliseconds.
  const focusOwed = useRef(false);
  const downloadRequests = useMemo(() => new LatestRequest(), []);

  useEffect(() => {
    interactiveFocusClaimed.current = false;
  }, [instance]);

  useEffect(() => {
    if (
      state.kind === ProcessExecutionDetailLoadKind.Current &&
      !interactiveFocusClaimed.current
    ) {
      queueHeadingFocus(heading.current, focusOwed);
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
        <Button variant={ButtonVariant.Secondary} onPress={onBack}>Back to Process instances</Button>
      </div>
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

/** An instance that stopped without a BPMN end shows its last status beside why it goes on no more. */
export function currentStatus({ state: { status }, stopped }: CurrentCommittedExecution): string {
  return stopped === undefined ? status : `${processStopLabels[stopped]}, last status ${status}`;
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
  focusOwed: RefObject<boolean>;
}>) {
  const status = useRef<HTMLParagraphElement>(null);
  useEffect(() => {
    if (state.kind === ProcessExecutionDetailLoadKind.Current) return;
    focusOwed.current = true;
    const element = status.current;
    requestAnimationFrame(() => {
      if (element?.isConnected !== true) return;
      focusOwed.current = false;
      element.focus();
    });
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

/** Focuses the heading where loading still owes a focus, or where nothing holds it; never where the reader put it since. */
function queueHeadingFocus(element: HTMLElement | null, focusOwed: RefObject<boolean>): void {
  requestAnimationFrame(() => {
    const active = document.activeElement;
    if (!focusOwed.current && active !== null && active !== document.body && active.isConnected) return;
    focusOwed.current = false;
    element?.focus();
  });
}

function errorMessage(error: unknown): string {
  return error instanceof Error ? error.message : "Unknown execution publication failure";
}
