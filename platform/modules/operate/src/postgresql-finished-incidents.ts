/**
 * An incident whose Retry or Cancel the engine committed leaves the stored list with the transaction that records the commit,
 * as a completed task does. `postgresql-finished-tasks.ts` of the Work module says how a reading from before the commit is
 * known without comparing clocks. A step that fails again opens an incident of another generation, so none is missed, and an
 * instance read anew after the commit is believed: an engine that has the incident open was restored from a time before it.
 */
import type { PublicHeldStepId, PublicIncident } from "@bpmn-lean/platform-contracts";
import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";

import type { IncidentAuditEvent } from "./incident-contracts.js";
import { snapshotAuditEvent } from "./incident-values.js";
import { encodePostgresqlByteText } from "./process-instance-values.js";

export type FinishedIncident = Readonly<{ hostingProcessInstanceId: string; incidentId: PublicIncident["incident"]["id"] }>;

/** The number of the newest audit event, as the statement sees it. */
export const incidentAuditHeadSql =
  "COALESCE((SELECT head FROM bpmn_platform.operate_incident_action_audit_source_head WHERE singleton = true), 0)";

/** The events of the actions committed after the number `head`. */
export const incidentsFinishedSinceSql = (head: string) => `
  SELECT event_json FROM bpmn_platform.operate_incident_action_audit_outbox
  WHERE ordinal > ${head}::bigint AND action_outcome = 'committed'
`;

/** The incident that a committed action of this event ended, or `null` for an event of anything else. */
export function finishedIncidentOf(event: IncidentAuditEvent): FinishedIncident | null {
  const { hostingProcessInstanceId, outcome } = event;
  return outcome === "committed" && "incidentId" in event ? { hostingProcessInstanceId, incidentId: event.incidentId } : null;
}

/** The incident that a stored event of `incidentsFinishedSinceSql` ended. A damaged event has none, and must not take the list. */
export function storedFinishedIncident(eventJson: unknown): FinishedIncident | null {
  try {
    return finishedIncidentOf(snapshotAuditEvent(JSON.parse(String(eventJson))));
  } catch {
    return null;
  }
}

/** The hold that the stored event of a committed release was about, or `null` for a damaged event. */
export function storedReleasedStep(eventJson: string): PublicHeldStepId | null {
  try {
    const event = snapshotAuditEvent(JSON.parse(eventJson));
    return "heldStepId" in event ? event.heldStepId : null;
  } catch {
    return null;
  }
}

export function incidentKey({ hostingProcessInstanceId, incidentId: { effectId, generation } }: FinishedIncident): string {
  return JSON.stringify([hostingProcessInstanceId, effectId.processInstanceId, effectId.elementId, effectId.activation, generation]);
}

/**
 * Locks the registration whose incident the transaction of `event` will take out of the list. It comes before the lock of the
 * action, because a reservation holds the registration while it waits for an action of the same identity.
 */
export async function lockHostOfFinishedIncident(session: PostgresqlSession, event: IncidentAuditEvent): Promise<void> {
  const finished = finishedIncidentOf(event);
  if (finished === null) return;
  await session.query({
    text: "SELECT 1 FROM bpmn_platform.operate_process_instances WHERE process_instance_id = $1 FOR UPDATE",
    values: [encodePostgresqlByteText(finished.hostingProcessInstanceId)],
  });
}

/**
 * Takes the incident out of both generations, under `lockHostOfFinishedIncident`. A reading of the instance is stored under the
 * same lock, so it is either stored before, and loses the incident here, or finds the event of this transaction afterwards.
 */
export async function removeFinishedIncident(session: PostgresqlSession, { hostingProcessInstanceId, incidentId }: FinishedIncident): Promise<void> {
  const hosting = encodePostgresqlByteText(hostingProcessInstanceId);
  const { effectId, generation } = incidentId;
  await session.query({
    text: `
      DELETE FROM bpmn_platform.operate_incident_snapshot_incidents
      WHERE generation = ANY (ARRAY(
          SELECT unnest(ARRAY[completed_generation, building_generation])
          FROM bpmn_platform.operate_incident_snapshot_control WHERE singleton = true
        ))
        AND process_instance_id = $1 AND incident_process_instance_id = $2 AND incident_element_id = $3
        AND incident_activation = $4 AND incident_generation = $5
    `,
    values: [hosting, encodePostgresqlByteText(effectId.processInstanceId), encodePostgresqlByteText(effectId.elementId), effectId.activation, generation],
  });
}

/** Whether one of `incidents` was ended after the number `head`. The caller holds the lock of the instance's registration. */
export async function wasIncidentFinishedSince(session: PostgresqlSession, head: number, incidents: readonly FinishedIncident[]): Promise<boolean> {
  if (incidents.length === 0) return false;
  const { rows } = await session.query({ text: incidentsFinishedSinceSql("$1"), values: [head] });
  const finished = new Set(rows.map(({ event_json: json }) => storedFinishedIncident(json)).filter((incident) => incident !== null).map(incidentKey));
  return incidents.some((incident) => finished.has(incidentKey(incident)));
}
