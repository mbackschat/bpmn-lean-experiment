import { useEffect, useRef, useState } from "react";
import { Link } from "@tanstack/react-router";
import { incidentAuditSubjectParts } from "@bpmn-lean/platform-contracts";
import type { HistoryCompleteness, HistoryMark, IncidentAuditEvent, IncidentAuditSubject, WorkAuditEvent } from "@bpmn-lean/platform-contracts";
import { Button, DataTable, DataTableResponsiveMode, InlineDisclosure } from "@bpmn-lean/platform-ui-kit";
import type { DataTableColumn } from "@bpmn-lean/platform-ui-kit";
import { auditedSubjectLabel, refusedIncidentActionText, unknownIncidentOutcomeText } from "./incident-action-operation.ts";
import { historyColumns, HistoryCompletenessLine } from "./history-marks.tsx";
import { historyRows, joinedHistory } from "./history-rows.ts";
import { LatestRequest } from "./latest-request.ts";
import { recordedEventCountText } from "./recorded-event-count.ts";
import { isRefusedReading } from "./refused-reading.ts";
import styles from "./action-history.module.css";

type ActionRow = Readonly<{
  eventId: string;
  actorId: string;
  recordedAt: string;
  hostingProcessInstanceId: string;
  action: string;
  outcome: string;
  technical: WorkAuditEvent | IncidentAuditEvent;
}>;
type HistoryPage = Readonly<{
  events: readonly ActionRow[]; marks: readonly HistoryMark<ActionRow>[]; completeness: HistoryCompleteness; nextCursor: string | null;
}>;
/** `isFiltered` says that `read` gives a selection other than an instance. */
type Props = Readonly<{ kind: "task" | "incident"; isFiltered: boolean; read: (cursor?: string) => Promise<HistoryPage> }>;

export function ActionHistoryStream({ kind, isFiltered, read }: Props) {
  const [history, setHistory] = useState<Pick<HistoryPage, "events" | "marks">>({ events: [], marks: [] });
  const [completeness, setCompleteness] = useState<HistoryCompleteness | null>(null);
  const [cursor, setCursor] = useState<string | null>(null);
  const [loaded, setLoaded] = useState(false);
  const [loading, setLoading] = useState(true);
  const [error, setError] = useState<string | null>(null);
  const requests = useRef(new LatestRequest());
  const busy = useRef(false);
  const cursors = useRef(new Set<string>());
  const status = useRef<HTMLParagraphElement>(null);
  const title = kind === "task" ? "Your task actions" : "Operator actions";
  const family = kind === "task" ? "task" : "operator";
  const headingId = `${kind}-action-history-heading`;

  async function load(next?: string, focus = false) {
    if (busy.current) return;
    busy.current = true;
    const generation = requests.current.begin();
    setLoading(true);
    setError(null);
    try {
      const page = await read(next);
      if (!requests.current.isCurrent(generation)) return;
      const combined = next === undefined ? page : joinedHistory(history, page);
      if (new Set(combined.events.map((event) => event.eventId)).size !== combined.events.length
        || (next !== undefined && page.nextCursor !== null && (page.nextCursor === next || cursors.current.has(page.nextCursor)))) {
        throw new Error("The history response repeats a page or event. Refresh history to try again.");
      }
      if (next === undefined) cursors.current.clear();
      else cursors.current.add(next);
      setHistory({ events: combined.events, marks: combined.marks });
      setCompleteness(page.completeness);
      setCursor(page.nextCursor);
      setLoaded(true);
    } catch (cause: unknown) {
      if (!requests.current.isCurrent(generation)) return;
      if (isRefusedReading(cause)) {
        setHistory({ events: [], marks: [] });
        setCompleteness(null);
        setCursor(null);
        setLoaded(false);
      }
      setError(cause instanceof Error ? cause.message : "The request could not be completed.");
    } finally {
      if (requests.current.isCurrent(generation)) {
        busy.current = false;
        setLoading(false);
        if (focus) requestAnimationFrame(() => { status.current?.focus(); });
      }
    }
  }

  useEffect(() => {
    busy.current = false;
    void load();
    return () => { requests.current.invalidate(); };
  }, [read]);

  const rows = historyRows(history);
  return <section className={styles.stream} aria-labelledby={headingId}>
    <h3 id={headingId}>{title}</h3>
    <p>{kind === "task" ? "Only your task actions are shown here. Open a process to inspect its full action history."
      : "Recorded operator actions do not indicate whether an incident is still current."}</p>
    <p ref={status} tabIndex={-1} role="status">{loading ? `Loading ${family} actions…` : recordedEventCountText(history.events.length)}</p>
    {completeness === null ? null : <HistoryCompletenessLine completeness={completeness} isFiltered={isFiltered} />}
    {error === null ? null : <div className={styles.error}>
      <p role="alert">{kind === "task" ? "Task" : "Operator"} actions unavailable. {error}</p>
      <Button everyPress onPress={() => { void load(loaded && cursor !== null ? cursor : undefined, true); }}>Load {family} actions again</Button>
    </div>}
    {loaded && rows.length > 0 ? <DataTable aria-label={title} columns={historyColumns(columns, rows)}
      rows={rows} rowId={(row) => row.id} responsiveMode={DataTableResponsiveMode.Cards}
      rowDetails={{ title: "details", content: (row) => row.event === null ? <p>{row.note}</p> : <ActionDetails event={row.event.technical} /> }} /> : null}
    {loaded && !loading && error === null && rows.length === 0 ? <div>
      <p>No {family} actions match these filters.</p>
      {kind === "task" ? <p>Claim, release or complete a task, then refresh this history. <Link className={styles.link} to="/work" search={{}}>Open task inbox</Link></p>
        : <p>Operator actions appear after someone retries a failed service, cancels a process or allows a held step one more attempt.</p>}
    </div> : null}
    {cursor === null || error !== null ? null : <Button everyPress isPending={loading} onPress={() => { void load(cursor, true); }}>Load more {family} actions</Button>}
  </section>;
}

const columns: readonly DataTableColumn<ActionRow>[] = [
  { id: "action", header: "Action", responsiveLabel: "Action", cell: (row) => row.action },
  { id: "outcome", header: "Outcome", responsiveLabel: "Outcome", cell: (row) => row.outcome },
  { id: "actor", header: "Person", responsiveLabel: "Person", cell: (row) => row.actorId },
  { id: "recorded", header: "Recorded at", responsiveLabel: "Recorded at", cell: (row) => <time dateTime={row.recordedAt}>{new Date(row.recordedAt).toLocaleString()}</time> },
  { id: "process", header: "Process instance", responsiveLabel: "Process instance", cell: (row) => <div className={styles.process}>
    <span>{row.hostingProcessInstanceId}</span>
    <Link className={styles.link} to="/operations" search={{ tab: "process-instances", instance: row.hostingProcessInstanceId, view: "operator-history" }}>View process</Link>
  </div> },
];

function ActionDetails({ event }: Readonly<{ event: WorkAuditEvent | IncidentAuditEvent }>) {
  return <>
    <dl className={styles.facts}>
      {"taskId" in event ? <OccurrenceFacts label="Task" occurrence={event.taskId} /> : <SubjectFacts subject={event} />}
      <div><dt>Action ID</dt><dd>{"action" in event ? event.action.actionId : event.actionId}</dd></div>
      <div><dt>Event ID</dt><dd>{event.eventId}</dd></div>
    </dl>
    <InlineDisclosure title="raw record"><pre>{JSON.stringify(event, null, 2)}</pre></InlineDisclosure>
  </>;
}

function SubjectFacts({ subject }: Readonly<{ subject: IncidentAuditSubject }>) {
  const parts = incidentAuditSubjectParts(subject);
  switch (parts.kind) {
    case "incident":
      return <>
        <OccurrenceFacts label="Service task" occurrence={parts.occurrence} />
        <div><dt>Generation</dt><dd>{parts.generation}</dd></div>
      </>;
    case "heldStep":
      return <>
        <OccurrenceFacts label="Held step" occurrence={parts.occurrence} />
        <div><dt>Hold</dt><dd>{parts.number}</dd></div>
      </>;
    case "instance":
      return <div><dt>Subject</dt><dd>{auditedSubjectLabel(subject)}</dd></div>;
  }
}

function OccurrenceFacts({ label, occurrence }: Readonly<{ label: string; occurrence: Readonly<{ elementId: string; activation: number }> }>) {
  return <>
    <div><dt>{label}</dt><dd>{occurrence.elementId}</dd></div>
    <div><dt>Occurrence</dt><dd>{occurrence.activation}</dd></div>
  </>;
}

export function taskHistoryRow(event: WorkAuditEvent): ActionRow {
  let action: string;
  switch (event.action.kind) {
    case "claim": action = "Claim task"; break;
    case "release": action = event.action.heldBy === undefined ? "Release task" : `Free task held by ${event.action.heldBy}`; break;
    case "completion": action = "Complete task"; break;
  }
  return { ...event, action, outcome: outcomeLabel(event.action.outcome), technical: event };
}

export function incidentHistoryRow(event: IncidentAuditEvent): ActionRow {
  let action: string;
  switch (event.actionKind) {
    case "retryIncident": action = "Retry service"; break;
    case "cancelIncidentProcess":
    case "cancelInstance": action = "Cancel process"; break;
    case "releaseHeldStep": action = "Allow one more attempt"; break;
  }
  const refused = event.outcome === "rejected" ? refusedIncidentActionText(event.actionKind) : null;
  return { ...event, action,
    outcome: refused !== null ? `${outcomeLabel("rejected")}. ${refused}` : event.outcome === "outcomeUnknown" ? `Outcome unknown. ${unknownIncidentOutcomeText(event.actionKind)}` : outcomeLabel(event.outcome),
    technical: event };
}

function outcomeLabel(outcome: WorkAuditEvent["action"]["outcome"] | Exclude<IncidentAuditEvent["outcome"], "outcomeUnknown">): string {
  switch (outcome) {
    case "claimed": return "Claimed";
    case "released": return "Released";
    case "idempotent": return "Already applied";
    case "conflict": return "Not applied — conflicting action";
    case "reserved": return "Request recorded";
    case "committed": return "Completed successfully";
    case "rejected": return "Not applied";
    case "indeterminate": return "Outcome not yet confirmed";
  }
}
