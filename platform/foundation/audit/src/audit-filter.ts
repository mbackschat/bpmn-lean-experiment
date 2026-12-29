import type { AuditOrder } from "@bpmn-lean/platform-contracts";

import type { AuditRepositoryQuery } from "./audit-contracts.js";
import type { IncidentAuditRepositoryQuery } from "./incident-audit-contracts.js";

/**
 * One filter in its two stored forms: the typed columns that select by it, and what the event's canonical JSON contains
 * exactly when it matches. A row in which the two disagree is damaged, and the columns alone would hide it. The text is
 * compared because PostgreSQL's JSON functions refuse U+0000, which an identity may contain.
 */
export type AuditFilter = Readonly<{
  columns: readonly (readonly [column: string, value: string | number])[];
  eventText: string;
}>;

export function hostingProcessInstanceFilter(id: string): AuditFilter {
  return { columns: [["hosting_process_instance_id", id]], eventText: member("hostingProcessInstanceId", id) };
}

export function workAuditFilters(query: AuditRepositoryQuery): readonly AuditFilter[] {
  const filters: AuditFilter[] = [{ columns: [["actor_id", query.actorId]], eventText: member("actorId", query.actorId) }];
  if (query.taskProcessInstanceId !== undefined) {
    filters.push({
      columns: [["task_process_instance_id", query.taskProcessInstanceId]],
      eventText: `"taskId":{${member("processInstanceId", query.taskProcessInstanceId)}`,
    });
  }
  if (query.hostingProcessInstanceId !== undefined) filters.push(hostingProcessInstanceFilter(query.hostingProcessInstanceId));
  if (query.actionKind !== undefined) {
    filters.push({ columns: [["action_kind", query.actionKind]], eventText: `"action":{${member("kind", query.actionKind)}` });
  }
  return filters;
}

/** `query.incidentId` is taken as its decoder returns it, with its members in the order in which an event stores them. */
export function incidentAuditFilters(query: IncidentAuditRepositoryQuery): readonly AuditFilter[] {
  const filters: AuditFilter[] = [];
  if (query.actorId !== undefined) {
    filters.push({ columns: [["actor_id", query.actorId]], eventText: member("actorId", query.actorId) });
  }
  if (query.hostingProcessInstanceId !== undefined) filters.push(hostingProcessInstanceFilter(query.hostingProcessInstanceId));
  if (query.incidentId !== undefined) {
    const { effectId, generation } = query.incidentId;
    filters.push({
      columns: [
        ["incident_process_instance_id", effectId.processInstanceId],
        ["incident_element_id", effectId.elementId],
        ["incident_activation", effectId.activation],
        ["incident_generation", generation],
      ],
      eventText: member("incidentId", query.incidentId),
    });
  }
  if (query.actionKind !== undefined) {
    filters.push({ columns: [["action_kind", query.actionKind]], eventText: member("actionKind", query.actionKind) });
  }
  return filters;
}

/** Adds one value to a statement and names its place; a column of null marks text of the event. */
type AuditFilterParameter = (value: string | number, column: string | null) => string;

export function selectsByFiltersSql(filters: readonly AuditFilter[], parameter: AuditFilterParameter): string {
  return joined(filters.map((filter) => matchesColumnsSql(filter, parameter)), "AND") || "true";
}

/** Where a page begins and which way it runs, for a statement whose rows have an `ordinal`. */
export function auditPageSql(
  { order, afterOrdinal }: Readonly<{ order?: AuditOrder; afterOrdinal?: number }>,
  parameter: AuditFilterParameter,
): Readonly<{ begins: string; direction: "ASC" | "DESC" }> {
  const [direction, behind] = order === "newestFirst" ? ["DESC", "<"] as const : ["ASC", ">"] as const;
  return { begins: afterOrdinal === undefined ? "true" : `ordinal ${behind} ${parameter(afterOrdinal, "ordinal")}`, direction };
}

/**
 * Holds for a row whose typed columns and stored event disagree about one of `filters`; `position` is the database's search
 * in a text. An absent column matches no filter, so it contradicts an event that has what the filter asks for.
 */
export function contradictsFiltersSql(
  filters: readonly AuditFilter[],
  parameter: AuditFilterParameter,
  position: "instr" | "strpos",
): string {
  const contradictions = filters.map((filter) =>
    `COALESCE(${matchesColumnsSql(filter, parameter)}, false) <> (${position}(event_json, ${parameter(filter.eventText, null)}) > 0)`);
  return joined(contradictions, "OR") || "false";
}

function matchesColumnsSql(filter: AuditFilter, parameter: AuditFilterParameter): string {
  return joined(filter.columns.map(([column, value]) => `${column} = ${parameter(value, column)}`), "AND");
}

function joined(conditions: readonly string[], operator: "AND" | "OR"): string {
  return conditions.reduce((sql, condition) => sql === "" ? condition : `${sql} ${operator} ${condition}`, "");
}

/** A quote inside a JSON string is escaped, so this text occurs in canonical JSON only as the member itself. */
function member(key: string, value: string | object): string {
  return `${JSON.stringify(key)}:${JSON.stringify(value)}`;
}
