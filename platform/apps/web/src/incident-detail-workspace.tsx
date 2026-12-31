import { useEffect, useMemo, useRef, useState } from "react";
import type { RefObject } from "react";

import type {
  IncidentActionRequest,
  IncidentActionResult,
  PublicCalledProcess,
  PublicIncident,
} from "@bpmn-lean/platform-contracts";
import {
  Button,
  ButtonVariant,
  WorkspaceTabs,
} from "@bpmn-lean/platform-ui-kit";

import {
  IncidentActionOperation,
  IncidentActionView,
  endedIncidentActionNotices,
  incidentActionLabel,
  incidentActionView,
  refusedIncidentActionMessage,
  retainedIncidentActionLabel,
  rootProcessOverMessage,
  unknownIncidentActionMessage,
} from "./incident-action-operation.ts";
import type { EndedIncidentActionNotice, IncidentActionRefusal } from "./incident-action-operation.ts";
import { CancelProcessDialog } from "./cancel-process-dialog.tsx";
import { incidentDetailPresentation } from "./incident-workspace-presentation.ts";
import { IncidentAuditPanel } from "./incident-audit-panel.tsx";
import { InteractionLabels } from "./incident-collection.tsx";
import type { IncidentOperationsApi } from "./incident-operations-api.ts";
import { DefinitionDiagram } from "./definition-diagram.tsx";
import type { DefinitionApiClient } from "./definitions-api.ts";
import { BpmnDiagramMarkerKind } from "./bpmn-viewer-contract.ts";
import { scriptAttemptText, scriptFailureText } from "./script-end-texts.ts";
import styles from "./incident-detail-workspace.module.css";
import type { OperationsSearch, WorkspaceNavigation } from "./navigation/route-search.ts";

export type IncidentDetailWorkspaceProps = Readonly<{
  navigation?: WorkspaceNavigation<OperationsSearch>;
  api: IncidentOperationsApi;
  definitionApi: Pick<DefinitionApiClient, "getPresentation">;
  incident: PublicIncident;
  onBack: () => void;
  onCommitted: (announcement: string) => void;
  onRetentionChange?: (retained: boolean) => void;
}>;

type ActionNotice = Readonly<{
  message: string;
  retryable: boolean;
  /** Whether the incident is being read again, so that what is shown of it may be over. */
  checking: boolean;
  view: IncidentActionView | "pending" | "refused" | "transportFailure" | "verificationUnavailable";
}>;

export function IncidentDetailWorkspace({
  api,
  definitionApi,
  incident,
  onBack,
  onCommitted,
  onRetentionChange = () => undefined,
  navigation,
}: IncidentDetailWorkspaceProps) {
  const [current, setCurrent] = useState(incident);
  const [localTab, setTab] = useState("overview");
  const tab = navigation === undefined ? localTab
    : navigation.search.view === "diagram" || navigation.search.view === "audit"
      ? navigation.search.view : "overview";
  const [confirmationOpen, setConfirmationOpen] = useState(false);
  const [actionNotice, setActionNotice] = useState<ActionNotice | null>(null);
  const [retainedKind, setRetainedKind] = useState<IncidentActionRequest["kind"] | null>(null);
  const [busy, setBusy] = useState(false);
  const heading = useRef<HTMLHeadingElement>(null);
  const status = useRef<HTMLParagraphElement>(null);
  const operation = useMemo(() => new IncidentActionOperation(api), [api]);

  useEffect(() => {
    setCurrent(incident);
    queueFocus(heading.current);
  }, [incident]);

  useEffect(() => {
    if (actionNotice !== null) queueFocus(status.current);
  }, [actionNotice]);

  const retry = current.availableInteractions.find(({ kind }) => kind === "retryIncident");
  const cancel = current.availableInteractions.find(({ kind }) => kind === "cancelIncidentProcess");

  function start(interaction: IncidentActionRequest): void {
    operation.begin(crypto.randomUUID(), interaction);
    onRetentionChange(true);
    setRetainedKind(interaction.kind);
    void submitRetained(interaction.kind);
  }

  async function submitRetained(kind: IncidentActionRequest["kind"]): Promise<void> {
    setBusy(true);
    setActionNotice({
      message: `${incidentActionLabel(kind)} pending.`,
      retryable: false,
      checking: false,
      view: "pending",
    });
    try {
      const result = await operation.submit();
      await handleResult(result);
    } catch (cause: unknown) {
      setActionNotice({
        message: `${incidentActionLabel(kind)} outcome is unknown after a transport failure. Submit the exact action again. ${errorMessage(cause)}`,
        retryable: true,
        checking: false,
        view: "transportFailure",
      });
    } finally {
      setBusy(false);
    }
  }

  async function handleResult(result: IncidentActionResult | IncidentActionRefusal): Promise<void> {
    switch (result.state) {
      case "committed":
        onRetentionChange(false);
        setRetainedKind(null);
        onCommitted(
          `${incidentActionLabel(result.interaction.kind)} action ${result.actionId} committed for incident ${incidentIdentityLabel(current)}.`,
        );
        return;
      case "indeterminate":
        setActionNotice({
          message: `${incidentActionLabel(result.interaction.kind)} outcome is indeterminate. Submit the exact action again.`,
          retryable: true,
          checking: false,
          view: IncidentActionView.Indeterminate,
        });
        return;
      case "rejected":
        onRetentionChange(false);
        setRetainedKind(null);
        await handleRejection(result);
        return;
      case "outcomeUnknown":
        onRetentionChange(false);
        setRetainedKind(null);
        await showCurrentIncident(unknownIncidentActionMessage(result), incidentActionView(result, true));
        return;
      case "refused":
        onRetentionChange(false);
        setRetainedKind(null);
        await showCurrentIncident(refusedIncidentActionMessage(result), "refused");
        return;
    }
  }

  async function handleRejection(
    result: Extract<IncidentActionResult, { state: "rejected" }>,
  ): Promise<void> {
    const { engineResult } = result;
    if (engineResult.kind === "processClosed" || engineResult.kind === "processStopped") {
      setActionNotice({
        message: rootProcessOverMessage(engineResult.kind === "processClosed" ? engineResult.status : null),
        retryable: false,
        checking: false,
        view: incidentActionView(result, false),
      });
      return;
    }
    await showCurrentIncident(
      `${incidentActionLabel(result.interaction.kind)} rejected with ${engineResult.kind === "semantic" ? engineResult.outcome : engineResult.kind}.`,
      incidentActionView(result, true),
    );
  }

  /** Shows an ended action at once; the old interactions stay withheld until the incident has been read afresh. */
  async function showCurrentIncident(ended: string, view: ActionNotice["view"]): Promise<void> {
    for await (const notice of endedIncidentActionNotices(ended, () => api.getIncident(current.incident.id))) {
      if (notice.currentness === "current") setCurrent(notice.incident);
      setActionNotice({
        message: notice.message,
        retryable: false,
        checking: notice.currentness === "checking",
        view: endedActionView(notice.currentness, view),
      });
    }
  }

  return (
    <>
      <IncidentDetailPage
        actionNotice={actionNotice}
        api={api}
        busy={busy}
        definitionApi={definitionApi}
        headingRef={heading}
        incident={current}
        onBack={onBack}
        onCancel={() => { setConfirmationOpen(true); }}
        {...(navigation === undefined ? {} : {
          onOpenInstance: () => {
            navigation.navigate({ tab: "process-instances", instance: current.hostingInstance.processInstanceId, view: "overview" });
          },
        })}
        onRetry={() => {
          if (retry !== undefined) start(retry);
        }}
        onResubmit={() => {
          if (retainedKind !== null) void submitRetained(retainedKind);
        }}
        onTabChange={(next) => {
          if (navigation === undefined) setTab(next);
          else if (next === "overview" || next === "diagram" || next === "audit") {
            navigation.navigate({ ...navigation.search, view: next });
          }
        }}
        retainedKind={retainedKind}
        statusRef={status}
        tab={tab}
      />

      <CancelProcessDialog
        isOpen={confirmationOpen}
        processInstanceId={current.hostingInstance.processInstanceId}
        onCancel={() => { setConfirmationOpen(false); }}
        onConfirm={() => {
          setConfirmationOpen(false);
          if (cancel !== undefined) start(cancel);
        }}
      />
    </>
  );
}

export type IncidentDetailPageProps = Readonly<{
  actionNotice: ActionNotice | null;
  api: IncidentOperationsApi;
  busy: boolean;
  definitionApi: Pick<DefinitionApiClient, "getPresentation">;
  headingRef?: RefObject<HTMLHeadingElement | null>;
  incident: PublicIncident;
  onBack: () => void;
  onCancel: () => void;
  /** Opens the page of the hosting instance, where one without a Cancel here can be cancelled. */
  onOpenInstance?: () => void;
  onResubmit: () => void;
  onRetry: () => void;
  onTabChange: (tab: string) => void;
  retainedKind: IncidentActionRequest["kind"] | null;
  statusRef?: RefObject<HTMLParagraphElement | null>;
  tab: string;
}>;

/** One incident's page. How its action stands is told above the tabs, so that no tab hides it. */
export function IncidentDetailPage({
  actionNotice,
  api,
  busy,
  definitionApi,
  headingRef,
  incident,
  onBack,
  onCancel,
  onOpenInstance,
  onResubmit,
  onRetry,
  onTabChange,
  retainedKind,
  statusRef,
  tab,
}: IncidentDetailPageProps) {
  const noLongerCurrent = isNoLongerCurrent(actionNotice);
  const presentation = incidentDetailPresentation(noLongerCurrent);
  const resubmitsRepeatedRetry = retainedKind === "retryIncident" && isReopened(incident);
  return (
    <section className={styles.workspace} data-ui="incident-detail" aria-labelledby="incident-detail-heading">
      <div className={styles.header}>
        <div>
          <p className={styles.eyebrow}>{presentation.eyebrow}</p>
          <h2 id="incident-detail-heading" ref={headingRef} tabIndex={-1}>
            Incident {incident.incident.id.effectId.elementId}
          </h2>
          <p><code>{incidentIdentityLabel(incident)}</code></p>
        </div>
        <Button variant={ButtonVariant.Secondary} isDisabled={retainedKind !== null} onPress={onBack}>{presentation.backLabel}</Button>
      </div>

      {retainedKind === null ? null : (
        <p>Resolve the pending or uncertain action before returning to incidents.</p>
      )}
      {actionNotice === null ? null : (
        <p className={noticeClass(actionNotice)} role="status" ref={statusRef} tabIndex={-1}>
          {actionNotice.message}
        </p>
      )}
      {operationNeedsRetry(actionNotice) && retainedKind !== null ? (
        <>
          {resubmitsRepeatedRetry ? <RepeatedRetryWarning /> : null}
          <div className={styles.actions}>
            <Button isDisabled={busy} onPress={onResubmit} {...(resubmitsRepeatedRetry ? describedByRepeatedRetryWarning : {})}>
              {retainedIncidentActionLabel(retainedKind)}
            </Button>
          </div>
        </>
      ) : null}

      <WorkspaceTabs
        aria-label="Incident detail"
        selectedKey={tab}
        onSelectionChange={onTabChange}
        tabs={[{
          id: "overview",
          label: "Overview",
          content: (
            <IncidentOverview
              actionsOffered={!operationNeedsRetry(actionNotice)}
              busy={busy}
              checking={actionNotice?.checking === true}
              incident={incident}
              noLongerCurrent={noLongerCurrent}
              overviewLabel={presentation.overviewLabel}
              onCancel={onCancel}
              onOpenInstance={onOpenInstance}
              onRetry={onRetry}
            />
          ),
        }, {
          id: "diagram",
          label: "Diagram",
          content: incident.incident.calledProcess !== undefined ? <StepOfAnotherFile incident={incident} called={incident.incident.calledProcess} /> : (
            <DefinitionDiagram
              api={definitionApi}
              definition={incident.hostingInstance.definition}
              highlight={{
                elementId: incident.incident.effect.id.elementId,
                markerKind: BpmnDiagramMarkerKind.Incident,
              }}
            />
          ),
        }, {
          id: "audit",
          label: "Audit",
          content: (
            <IncidentAuditPanel
              api={api}
              fixedIncident={incident}
              isActive={tab === "audit"}
            />
          ),
        }]}
      />
    </section>
  );
}

/** In place of the diagram: the step is not in that of the hosting instance's file, where another step can have the same ID. */
function StepOfAnotherFile({ incident, called }: Readonly<{ incident: PublicIncident; called: PublicCalledProcess }>) {
  return (
    <p>
      The step <code>{incident.incident.id.effectId.elementId}</code> is in the process <code>{called.processId}</code>, version {called.version}, which
      has a file of its own. It is not in the diagram of <code>{incident.hostingInstance.definition.processId}</code>. The page of the
      process <code>{called.processId}</code> under Definitions shows its diagram.
    </p>
  );
}

const repeatedRetryWarningId = "incident-repeated-retry-warning";
const describedByRepeatedRetryWarning = { "aria-describedby": repeatedRetryWarningId } as const;

/** Stands at the one button that can send a repeated Retry: the Overview withholds its own while one is to be submitted again. */
function RepeatedRetryWarning() {
  return (
    <p className={styles.warning} id={repeatedRetryWarningId}>This step failed again after an earlier Retry. Another Retry calls its handler again, and anything the handler writes outside this Process can be written again.</p>
  );
}

/** Only a Retry reopens a failed step, so a later generation has had one, and its handler has run before. A Script has none and writes nothing outside. */
function isReopened({ incident }: PublicIncident): boolean {
  return incident.id.generation > 1 && incident.script !== true;
}

type IncidentOverviewProps = Readonly<{
  /** False while an uncertain action must be submitted again before a new one. */
  actionsOffered: boolean;
  busy: boolean;
  checking: boolean;
  incident: PublicIncident;
  noLongerCurrent: boolean;
  overviewLabel: string;
  onCancel: () => void;
  onOpenInstance: (() => void) | undefined;
  onRetry: () => void;
}>;

/** How many input values the step had, which are never shown. What a Retry does with a Script's says `scriptAttemptText`. */
function withheldInputsText(count: number, isScript: boolean): string {
  const [given, retried] = count === 1
    ? ["1 input value. It is", "value"]
    : [`${String(count)} input values. They are`, "values"];
  return `This step was given ${given} not shown here.${isScript ? "" : ` Retry sends the same ${retried} again.`}`;
}

function IncidentOverview({
  actionsOffered,
  busy,
  checking,
  incident,
  noLongerCurrent,
  overviewLabel,
  onCancel,
  onOpenInstance,
  onRetry,
}: IncidentOverviewProps) {
  const { id: { effectId, generation }, effect: { withheldInputs }, calledProcess, script, scriptFailure } = incident.incident;
  const isCalled = effectId.processInstanceId !== incident.hostingInstance.processInstanceId;
  const offers = (kind: IncidentActionRequest["kind"]): boolean =>
    actionsOffered && !checking && incident.availableInteractions.some((interaction) => interaction.kind === kind);
  const repeatedRetry = isReopened(incident) && offers("retryIncident");
  return (
    <section className={styles.overview} data-ui="incident-overview" aria-label={overviewLabel}>
      {noLongerCurrent ? (
        <p className={styles.noLongerCurrent}>Return to Incidents to refresh the complete current snapshot.</p>
      ) : (
        <>
          <dl className={styles.facts}>
            <div><dt>{isCalled ? "Called Process instance" : "Process instance"}</dt><dd><code>{effectId.processInstanceId}</code></dd></div>
            {calledProcess === undefined ? null : <div><dt>Called Process</dt><dd><code>{calledProcess.processId}</code>, version {calledProcess.version}</dd></div>}
            <div><dt>Hosting Process instance</dt><dd><code>{incident.hostingInstance.processInstanceId}</code></dd></div>
            <div><dt>Step</dt><dd><code>{effectId.elementId}</code></dd></div>
            <div><dt>Activation</dt><dd>{effectId.activation}</dd></div>
            <div><dt>Generation</dt><dd>{generation}</dd></div>
            <div><dt>Effect protocol</dt><dd><code>{incident.incident.effect.descriptor.protocol}</code></dd></div>
            <div><dt>Effect operation</dt><dd><code>{incident.incident.effect.descriptor.operation}</code></dd></div>
            <div>
              <dt>Current interactions</dt>
              <dd>{checking ? "Being checked" : <InteractionLabels interactions={incident.availableInteractions} />}</dd>
            </div>
          </dl>
          {withheldInputs === 0 ? null : <p className={styles.note}>{withheldInputsText(withheldInputs, script === true)}</p>}
          {script !== true ? null : (
            <>
              <p className={styles.warning}>{scriptFailureText(scriptFailure)}</p>
              <p className={styles.warning}>{scriptAttemptText("Retry")}</p>
            </>
          )}
          {repeatedRetry ? <RepeatedRetryWarning /> : null}
          {isCalled && actionsOffered && !checking ? (
            <p className={styles.note}>
              This step is in a called Process. Retry repeats this step alone. Cancelling ends the whole instance
              of <code>{incident.hostingInstance.definition.processId}</code> with every instance it called.
            </p>
          ) : null}
          <div className={styles.actions}>
            {offers("retryIncident") ? (
              <Button isDisabled={busy} onPress={onRetry} {...(repeatedRetry ? describedByRepeatedRetryWarning : {})}>Retry</Button>
            ) : null}
            {offers("cancelIncidentProcess") ? (
              <Button isDisabled={busy} variant={ButtonVariant.Danger} onPress={onCancel}>Cancel Process</Button>
            ) : actionsOffered && !checking && onOpenInstance !== undefined ? (
              <Button isDisabled={busy} variant={ButtonVariant.Secondary} onPress={onOpenInstance}>Open the instance to cancel it</Button>
            ) : null}
          </div>
        </>
      )}
    </section>
  );
}

function endedActionView(
  currentness: EndedIncidentActionNotice["currentness"],
  view: ActionNotice["view"],
): ActionNotice["view"] {
  switch (currentness) {
    case "checking":
    case "current":
      return view;
    case "over":
      return view === IncidentActionView.OutcomeUnknown
        ? IncidentActionView.OutcomeUnknownNoLongerCurrent
        : IncidentActionView.RejectedNoLongerCurrent;
    case "unavailable":
      return "verificationUnavailable";
  }
}

function isNoLongerCurrent(notice: ActionNotice | null): boolean {
  return notice?.view === IncidentActionView.RejectedNoLongerCurrent ||
    notice?.view === IncidentActionView.OutcomeUnknownNoLongerCurrent ||
    notice?.view === "verificationUnavailable";
}

function operationNeedsRetry(notice: ActionNotice | null): boolean {
  return notice?.retryable === true;
}

function noticeClass(notice: ActionNotice): string {
  switch (notice.view) {
    case IncidentActionView.Committed:
      return styles.success!;
    case IncidentActionView.Indeterminate:
    case IncidentActionView.OutcomeUnknown:
    case IncidentActionView.OutcomeUnknownNoLongerCurrent:
    case "pending":
    case "transportFailure":
      return styles.warning!;
    case IncidentActionView.RejectedCurrent:
    case IncidentActionView.RejectedNoLongerCurrent:
    case "refused":
    case "verificationUnavailable":
      return styles.error!;
  }
}

function incidentIdentityLabel(incident: PublicIncident): string {
  const { effectId } = incident.incident.id;
  return `${effectId.processInstanceId} / ${effectId.elementId} / activation ${effectId.activation} / generation ${incident.incident.id.generation}`;
}

function queueFocus(element: HTMLElement | null): void {
  requestAnimationFrame(() => { element?.focus(); });
}

function errorMessage(error: unknown): string {
  return error instanceof Error ? error.message : "Unknown incident operation failure";
}
