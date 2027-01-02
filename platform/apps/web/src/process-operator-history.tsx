import { useEffect, useRef } from "react";

import { isOperatorAuditWhole } from "@bpmn-lean/platform-contracts";
import type {
  IncidentAuditEvent,
  OperatorAuditExport,
  PublicProcessInstanceIdentity,
  WorkAuditEvent,
} from "@bpmn-lean/platform-contracts";
import {
  Button,
  DataTable,
  DataTableCardWidth,
  DataTableResponsiveMode,
} from "@bpmn-lean/platform-ui-kit";
import type { DataTableColumn } from "@bpmn-lean/platform-ui-kit";

import { historyColumns, HistoryCompletenessLine } from "./history-marks.tsx";
import { historyRows } from "./history-rows.ts";
import type { HistoryRow } from "./history-rows.ts";
import { auditedIncidentActionLabel, auditedIncidentOutcomeLabel, auditedSubjectLabel } from "./incident-action-operation.ts";
import {
  downloadOperatorAudit,
} from "./operator-audit-api.ts";
import type { OperatorAuditApi } from "./operator-audit-api.ts";
import styles from "./process-operator-history.module.css";
import { RefreshNote } from "./refresh-note.tsx";
import { NotReadAgain, OldReading } from "./unread-instances.tsx";
import { useOperatorHistory } from "./use-operator-history.ts";

export type ProcessOperatorHistoryProps = Readonly<{
  api: OperatorAuditApi;
  instance: PublicProcessInstanceIdentity;
  /** Whether the reader is at this history, on the page's tab and on that of Operations. */
  isActive: boolean;
}>;

/** Instance-local platform action history, independent from semantic execution publication. */
export function ProcessOperatorHistory({ api, instance, isActive }: ProcessOperatorHistoryProps) {
  const { shown, failure, isRefreshing, oldSinceMs, notReadSinceMs } = useOperatorHistory(api, instance, isActive);
  const alert = useRef<HTMLParagraphElement>(null);

  useEffect(() => {
    if (isActive && failure !== null) {
      requestAnimationFrame(() => { alert.current?.focus(); });
    }
  }, [isActive, failure]);

  return (
    <section className={styles.history} data-ui="operator-history" aria-labelledby="operator-history-heading">
      <div className={styles.heading}>
        <div>
          <p className={styles.eyebrow}>Action history</p>
          <h3 id="operator-history-heading">Operator history</h3>
          <p>Who performed which actions, and their recorded outcomes.</p>
          <p>Task actions and operator actions are listed separately. Their timestamps do not establish a shared order across the two lists.</p>
        </div>
        {shown === null ? null : (
          <Button everyPress onPress={() => { downloadOperatorAudit(shown); }}>
            {isOperatorAuditWhole(shown.value) ? "Download operator audit" : "Download incomplete operator audit"}
          </Button>
        )}
      </div>
      {isRefreshing ? <RefreshNote>Loading later actions…</RefreshNote> : null}
      <OldReading sinceMs={oldSinceMs} what="The operator history" />
      <NotReadAgain sinceMs={notReadSinceMs} what="The operator history" />
      {shown !== null ? <OperatorAuditCollections value={shown.value} />
        : failure === null ? <p className={styles.status} role="status">Loading the operator audit…</p>
          : <p className={styles.error} ref={alert} role="alert" tabIndex={-1}>Operator audit unavailable. {failure.message}</p>}
    </section>
  );
}

/** Renders source arrays exactly as received, without timestamp sorting or interleaving. */
export function OperatorAuditCollections({ value }: Readonly<{ value: OperatorAuditExport }>) {
  const [work, incidentActions] = [historyRows(value.work), historyRows(value.incidentActions)];
  return (
    <div className={styles.collections}>
      {value.release === null ? null : <p data-ui="instance-release">{releaseText(value.release)}</p>}
      <AuditCollectionHeading
        count={value.work.events.length}
        headEventId={value.work.headEventId}
        id="work-actions-heading"
        label="Work actions"
      />
      <HistoryCompletenessLine completeness={value.work.completeness} isFiltered={false} />
      {work.length === 0 ? (
        <p className={styles.empty}>No Work actions were captured through this empty head.</p>
      ) : (
        <WorkActionsTable rows={work} />
      )}
      <AuditCollectionHeading
        count={value.incidentActions.events.length}
        headEventId={value.incidentActions.headEventId}
        id="incident-actions-heading"
        label="Operator actions"
      />
      <HistoryCompletenessLine completeness={value.incidentActions.completeness} isFiltered={false} />
      {incidentActions.length === 0 ? (
        <p className={styles.empty}>No operator actions were captured through this empty head.</p>
      ) : (
        <IncidentActionsTable rows={incidentActions} />
      )}
    </div>
  );
}

/** Why the platform follows the instance no more, by whom and when. */
function releaseText({ actorId, recordedAt, cause, temporalPutBack }: NonNullable<OperatorAuditExport["release"]>): string {
  const missing = cause === "tooEarly" ? " It was missing earlier than Temporal deletes an ended instance, as far as the platform could tell." : "";
  const putBack = temporalPutBack ? " It was confirmed that Temporal had been put back on purpose." : "";
  return `Released at ${recordedAt} by ${actorId}, because Temporal did not know this instance.${missing}${putBack}`;
}

function AuditCollectionHeading({
  count,
  headEventId,
  id,
  label,
}: Readonly<{
  count: number;
  headEventId: string | null;
  id: string;
  label: string;
}>) {
  return (
    <div className={styles.collectionHeading}>
      <h4 id={id}>{label} ({count})</h4>
      <p>{headEventId === null ? "Captured head: empty" : <>Captured head <code>{headEventId}</code></>}</p>
    </div>
  );
}

function WorkActionsTable({ rows }: Readonly<{ rows: readonly HistoryRow<WorkAuditEvent>[] }>) {
  return (
    <DataTable
      aria-label="Work actions"
      columns={historyColumns(workColumns, rows)}
      responsiveMode={DataTableResponsiveMode.Cards}
      rowId={(row) => row.id}
      rows={rows}
    />
  );
}

const workColumns: readonly DataTableColumn<WorkAuditEvent>[] = [{
  id: "event",
  header: "Event",
  responsiveLabel: "Event",
  cell: (event) => <code>{event.eventId}</code>,
}, {
  id: "recorded",
  header: "Recorded",
  responsiveLabel: "Recorded",
  cell: (event) => <time dateTime={event.recordedAt}>{event.recordedAt}</time>,
}, {
  id: "actor",
  header: "Actor",
  responsiveLabel: "Actor",
  cell: (event) => <code>{event.actorId}</code>,
}, {
  id: "hosting",
  header: "Hosting Process instance",
  responsiveLabel: "Hosting Process instance",
  cell: (event) => <code>{event.hostingProcessInstanceId}</code>,
}, {
  id: "task",
  header: "Task occurrence",
  responsiveLabel: "Task occurrence",
  cardWidth: DataTableCardWidth.Full,
  cell: (event) => <code>{occurrenceLabel(event.taskId)}</code>,
}, {
  id: "action",
  header: "Action",
  responsiveLabel: "Action",
  cell: (event) => <><code>{event.action.actionId}</code><br />{workActionLabel(event)}</>,
}, {
  id: "outcome",
  header: "Outcome",
  responsiveLabel: "Outcome",
  cell: (event) => event.action.outcome,
}];

function IncidentActionsTable({ rows }: Readonly<{ rows: readonly HistoryRow<IncidentAuditEvent>[] }>) {
  return (
    <DataTable
      aria-label="Operator actions"
      columns={historyColumns(incidentColumns, rows)}
      responsiveMode={DataTableResponsiveMode.Cards}
      rowId={(row) => row.id}
      rows={rows}
    />
  );
}

const incidentColumns: readonly DataTableColumn<IncidentAuditEvent>[] = [{
  id: "event",
  header: "Event",
  responsiveLabel: "Event",
  cell: (event) => <code>{event.eventId}</code>,
}, {
  id: "recorded",
  header: "Recorded",
  responsiveLabel: "Recorded",
  cell: (event) => <time dateTime={event.recordedAt}>{event.recordedAt}</time>,
}, {
  id: "actor",
  header: "Actor",
  responsiveLabel: "Actor",
  cell: (event) => <code>{event.actorId}</code>,
}, {
  id: "hosting",
  header: "Hosting Process instance",
  responsiveLabel: "Hosting Process instance",
  cell: (event) => <code>{event.hostingProcessInstanceId}</code>,
}, {
  id: "incident",
  header: "Incident, held step or instance",
  responsiveLabel: "Incident, held step or instance",
  cardWidth: DataTableCardWidth.Full,
  cell: (event) => <code>{auditedSubjectLabel(event)}</code>,
}, {
  id: "action",
  header: "Action",
  responsiveLabel: "Action",
  cell: (event) => <><code>{event.actionId}</code><br />{auditedIncidentActionLabel(event.actionKind)}</>,
}, {
  id: "outcome",
  header: "Outcome",
  responsiveLabel: "Outcome",
  cell: (event) => auditedIncidentOutcomeLabel(event),
}];

function occurrenceLabel(value: WorkAuditEvent["taskId"]): string {
  return `${value.processInstanceId} / ${value.elementId} / activation ${value.activation}`;
}

function workActionLabel(event: WorkAuditEvent): string {
  switch (event.action.kind) {
    case "claim": return "Claim";
    case "release": return event.action.heldBy === undefined ? "Release" : `Free task held by ${event.action.heldBy}`;
    case "completion": return "Complete";
  }
}
