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
  /** An event without any of these texts does not say what the filter asks, so it cannot be left out for that. */
  judgedBy: readonly string[];
}>;

const hostingColumn = "hosting_process_instance_id";

/** Where a text of a record says nothing about one of `filters`, or is no event at all: every event is written with its identity first. */
export function unjudgedSql(filters: readonly AuditFilter[], parameter: AuditFilterParameter): string {
  const isNoEvent = `event_json IS NOT JSON OBJECT OR NOT starts_with(event_json, ${parameter('{"eventId":"', null)})`;
  const tells = (text: string) => `strpos(event_json, ${parameter(text, null)}) > 0`;
  const silent = filters.map(({ judgedBy }) => `NOT (${joined(judgedBy.map(tells), "OR")})`);
  return joined([isNoEvent, ...silent], "OR");
}

/** Where the column for the hosting process says something else about `filters` than the text. An event from before the column can have none. */
export function contradictsHostingSql(filters: readonly AuditFilter[], parameter: AuditFilterParameter): string {
  const ofHosting = filters.filter(asksForHosting);
  return ofHosting.length === 0 ? "false" : `(${hostingColumn} IS NOT NULL AND (${contradictsFiltersSql(ofHosting, parameter, "strpos")}))`;
}

/**
 * What the first record has of `filters`, where they ask for an instance, for which alone it has a column; otherwise null. Of the other filters
 * its texts tell, and a text that says nothing of one is taken too, since only a look at the entry decides.
 */
export function selectsFirstRecordSql(filters: readonly AuditFilter[], parameter: AuditFilterParameter): string | null {
  const ofHosting = filters.filter(asksForHosting);
  if (ofHosting.length === 0) return null;
  const has = (text: string) => `strpos(event_json, ${parameter(text, null)}) > 0`;
  const others = filters.filter((filter) => !asksForHosting(filter)).map(({ eventText, judgedBy }) => `(${has(eventText)} OR NOT (${joined(judgedBy.map(has), "OR")}))`);
  return joined([selectsByFiltersSql(ofHosting, parameter), ...others], "AND");
}

/** Whether `filters` select an event whose text is `text`, where the column for the hosting process is `hosting`. */
export function selectsByHosting(filters: readonly AuditFilter[], text: string, hosting: Uint8Array): boolean {
  return filters.every((filter) => asksForHosting(filter)
    ? filter.columns.every(([, value]) => Buffer.from(hosting).equals(Buffer.from(String(value)))) : text.includes(filter.eventText));
}

function asksForHosting({ columns }: AuditFilter): boolean {
  return columns.every(([column]) => column === hostingColumn);
}

export function hostingProcessInstanceFilter(id: string): AuditFilter {
  return { columns: [[hostingColumn, id]], ...named("hostingProcessInstanceId", id) };
}

export function workAuditFilters(query: AuditRepositoryQuery): readonly AuditFilter[] {
  const filters: AuditFilter[] = [{ columns: [["actor_id", query.actorId]], ...named("actorId", query.actorId) }];
  if (query.taskProcessInstanceId !== undefined) {
    filters.push({
      columns: [["task_process_instance_id", query.taskProcessInstanceId]],
      ...named("processInstanceId", query.taskProcessInstanceId, '"taskId":{'),
    });
  }
  if (query.hostingProcessInstanceId !== undefined) filters.push(hostingProcessInstanceFilter(query.hostingProcessInstanceId));
  if (query.actionKind !== undefined) {
    filters.push({ columns: [["action_kind", query.actionKind]], ...named("kind", query.actionKind, '"action":{') });
  }
  return filters;
}

/** `query.incidentId` is taken as its decoder returns it, with its members in the order in which an event stores them. */
export function incidentAuditFilters(query: IncidentAuditRepositoryQuery): readonly AuditFilter[] {
  const filters: AuditFilter[] = [];
  if (query.actorId !== undefined) {
    filters.push({ columns: [["actor_id", query.actorId]], ...named("actorId", query.actorId) });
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
      // An event about a held step or a whole instance has no incident.
      judgedBy: ['"incidentId":{"effectId":{"processInstanceId":"', '"heldStepId":{', member("actionKind", "cancelInstance")],
    });
  }
  if (query.actionKind !== undefined) {
    filters.push({ columns: [["action_kind", query.actionKind]], ...named("actionKind", query.actionKind) });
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

/** How an event names `value`, the text member `key` that stands behind `place`. */
function named(key: string, value: string, place = ""): Pick<AuditFilter, "eventText" | "judgedBy"> {
  return { eventText: `${place}${member(key, value)}`, judgedBy: [`${place}${JSON.stringify(key)}:"`] };
}

/** A quote inside a JSON string is escaped, so this text occurs in canonical JSON only as the member itself. */
function member(key: string, value: string | object): string {
  return `${JSON.stringify(key)}:${JSON.stringify(value)}`;
}
