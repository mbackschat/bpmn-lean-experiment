/** What PostgreSQL returns of delivered events, for tests without one. */
import { incidentAuditSubjectColumns } from "@bpmn-lean/platform-contracts";
import type { PostgresqlRow } from "@bpmn-lean/platform-postgresql-runtime";

import { incidentItem, workItem } from "./audit-repository-contract.ts";

export function workRows(head: number): readonly PostgresqlRow[] {
  return Array.from({ length: head }, (_, index) => {
    const { ordinal, event } = workItem(index + 1);
    return {
      ordinal: String(ordinal), event_id: Buffer.from(event.eventId), actor_id: Buffer.from(event.actorId),
      task_process_instance_id: Buffer.from(event.taskId.processInstanceId), hosting_process_instance_id: Buffer.from(event.hostingProcessInstanceId),
      task_element_id: Buffer.from(event.taskId.elementId), task_activation: String(event.taskId.activation), action_kind: event.action.kind,
      action_id: Buffer.from(event.action.actionId), action_outcome: event.action.outcome, event_json: JSON.stringify(event),
    };
  });
}

export function incidentRows(head: number): readonly PostgresqlRow[] {
  return Array.from({ length: head }, (_, index) => {
    const { ordinal, event } = incidentItem(index + 1);
    const subject = Object.entries(incidentAuditSubjectColumns(event)).map(([column, value]) =>
      [column, typeof value === "string" ? Buffer.from(value) : value === null ? null : String(value)] as const);
    return {
      ordinal: String(ordinal), event_id: Buffer.from(event.eventId), actor_id: Buffer.from(event.actorId),
      hosting_process_instance_id: Buffer.from(event.hostingProcessInstanceId), ...Object.fromEntries(subject), action_kind: event.actionKind,
      action_id: Buffer.from(event.actionId), outcome: event.outcome, event_json: JSON.stringify(event),
    };
  });
}
