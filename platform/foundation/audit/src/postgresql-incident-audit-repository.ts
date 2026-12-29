import {
  decodeIncidentAuditEvent,
  decodePublicEffectIncidentId,
  incidentAuditSubjectColumns,
} from "@bpmn-lean/platform-contracts";
import type { IncidentAuditEvent } from "@bpmn-lean/platform-contracts";
import type {
  PostgresqlRuntime,
  PostgresqlSession,
} from "@bpmn-lean/platform-postgresql-runtime";

import { AuditSnapshotLimitError } from "./bounded-audit-snapshot.js";
import type {
  AuditSnapshotLimits,
  AuditStreamSnapshot,
} from "./bounded-audit-snapshot.js";
import {
  IncidentAuditEventIntegrityError,
  IncidentAuditStoredValueError,
  IncidentAuditStreamUnavailableError,
} from "./incident-audit-contracts.js";
import type {
  IncidentAuditRepository,
  IncidentAuditRepositoryQuery,
  StoredIncidentAuditEvent,
} from "./incident-audit-contracts.js";
import {
  auditPageSql,
  contradictsFiltersSql,
  hostingProcessInstanceFilter,
  incidentAuditFilters,
  selectsByFiltersSql,
} from "./audit-filter.js";
import {
  decodeAuditInteger,
  decodeAuditText,
  encodeAuditText,
  equalAuditBytes,
  requireAuditLimits,
  requireAuditOrdinal,
} from "./postgresql-audit-values.js";

type IncidentRow = Readonly<Record<string, unknown>> & Readonly<{
  ordinal: unknown;
  event_id: unknown;
  actor_id: unknown;
  hosting_process_instance_id: unknown;
  incident_process_instance_id: unknown;
  incident_element_id: unknown;
  incident_activation: unknown;
  incident_generation: unknown;
  held_step_life: unknown;
  held_step_number: unknown;
  action_kind: unknown;
  action_id: unknown;
  outcome: unknown;
  event_json: unknown;
}>;

type ReadRow = IncidentRow & Readonly<{
  source_head: unknown;
  sink_head: unknown;
  source_count: unknown;
  sink_count: unknown;
  source_first: unknown;
  source_last: unknown;
  sink_first: unknown;
  sink_last: unknown;
  exact_coverage: unknown;
  filter_contradicted: unknown;
  event_count?: unknown;
  stored_bytes?: unknown;
}>;

/** Strict source-ordinal incident-action audit sink over a caller-owned PostgreSQL runtime. */
export class PostgresqlIncidentAuditRepository implements IncidentAuditRepository {
  readonly #database: Pick<PostgresqlRuntime, "query" | "transaction">;

  constructor(database: Pick<PostgresqlRuntime, "query" | "transaction">) {
    this.#database = database;
  }

  async record(item: StoredIncidentAuditEvent): Promise<number> {
    return await this.#database.transaction(async (session) =>
      await this.applyAuditRecord(session, item));
  }

  /** Applies one exact incident source ordinal without taking ownership of the caller transaction. */
  async applyAuditRecord(
    session: PostgresqlSession,
    item: StoredIncidentAuditEvent,
  ): Promise<number> {
    const exact = exactItem(item);
    const headResult = await session.query<Readonly<Record<string, unknown>> & Readonly<{ head: unknown }>>({
      text: `
          SELECT head::text AS head
          FROM bpmn_platform.audit_incident_sink_head
          WHERE singleton = true
          FOR UPDATE
        `,
    });
    if (headResult.rows.length !== 1) {
      throw new IncidentAuditStreamUnavailableError(
        new TypeError("incident audit sink head is absent"),
      );
    }
    const head = decodeAuditInteger(headResult.rows[0]?.head, "incident audit sink head");
    await requireExactSource(session, exact);
    if (exact.ordinal <= head) {
      const retained = await readOrdinal(session, exact.ordinal);
      if (retained === null || JSON.stringify(retained.event) !== exact.encoded) {
        throw new IncidentAuditEventIntegrityError(exact.event.eventId);
      }
      return exact.ordinal;
    }
    if (exact.ordinal !== head + 1) {
      throw new IncidentAuditEventIntegrityError(exact.event.eventId);
    }
    const collision = await session.query({
      text: `
          SELECT ordinal FROM bpmn_platform.audit_incident_events
          WHERE event_id = $1 OR (action_id = $2 AND outcome = $3)
          LIMIT 1
        `,
      values: [exact.eventId, exact.actionId, exact.event.outcome],
    });
    if (collision.rows.length !== 0) {
      throw new IncidentAuditEventIntegrityError(exact.event.eventId);
    }
    const subject = incidentAuditSubjectColumns(exact.event);
    const inserted = await session.query({
      text: `
          INSERT INTO bpmn_platform.audit_incident_events (
            ordinal, event_id, actor_id, hosting_process_instance_id,
            incident_process_instance_id, incident_element_id,
            incident_activation, incident_generation, held_step_life, held_step_number, action_kind,
            action_id, outcome, event_json
          ) VALUES ($1, $2, $3, $4, $5, $6, $7, $8, $9, $10, $11, $12, $13, $14)
        `,
      values: [
        exact.ordinal,
        exact.eventId,
        encodeAuditText(exact.event.actorId, "actorId"),
        encodeAuditText(exact.event.hostingProcessInstanceId, "hostingProcessInstanceId"),
        nullable(subject.incident_process_instance_id, (value) => encodeAuditText(value, "incident processInstanceId")),
        nullable(subject.incident_element_id, (value) => encodeAuditText(value, "incident elementId")),
        subject.incident_activation,
        subject.incident_generation,
        nullable(subject.held_step_life, (value) => encodeAuditText(value, "held step life")),
        subject.held_step_number,
        exact.event.actionKind,
        exact.actionId,
        exact.event.outcome,
        exact.encoded,
      ],
    });
    if (inserted.rowCount !== 1) {
      throw new IncidentAuditEventIntegrityError(exact.event.eventId);
    }
    const advanced = await session.query({
      text: `
          UPDATE bpmn_platform.audit_incident_sink_head SET head = $1
          WHERE singleton = true AND head = $2
        `,
      values: [exact.ordinal, head],
    });
    if (advanced.rowCount !== 1) {
      throw new IncidentAuditEventIntegrityError(exact.event.eventId);
    }
    return exact.ordinal;
  }

  async search(
    query: IncidentAuditRepositoryQuery,
  ): Promise<ReadonlyArray<StoredIncidentAuditEvent>> {
    requireQuery(query);
    const incidentId = query.incidentId === undefined
      ? undefined
      : decodePublicEffectIncidentId(query.incidentId, "incident audit query incidentId");
    const filters = incidentAuditFilters({ ...query, ...(incidentId === undefined ? {} : { incidentId }) });
    const values: unknown[] = [];
    const parameter = numbered(values);
    const selects = selectsByFiltersSql(filters, parameter);
    const contradicts = contradictsFiltersSql(filters, parameter, "strpos");
    const page = auditPageSql(query, parameter);
    const limit = parameter(query.limit, "limit");
    const result = await this.#database.query<ReadRow>({
      text: `${coverageSql}
        SELECT status.*, ${contradictedSql(contradicts)}, selected.*
        FROM status
        LEFT JOIN LATERAL (
          SELECT ordinal AS order_ordinal, ordinal::text AS ordinal, event_id, actor_id,
            hosting_process_instance_id, incident_process_instance_id,
            incident_element_id, incident_activation::text AS incident_activation,
            incident_generation::text AS incident_generation, held_step_life,
            held_step_number::text AS held_step_number, action_kind,
            action_id, outcome, event_json
          FROM bpmn_platform.audit_incident_events
          WHERE ${selects} AND ${page.begins}
          ORDER BY audit_incident_events.ordinal ${page.direction}
          LIMIT ${limit}
        ) selected ON true
        ORDER BY selected.order_ordinal ${page.direction} NULLS LAST
      `,
      values,
    });
    requireAvailable(result.rows);
    requireFilterAgreement(result.rows);
    return result.rows[0]?.ordinal === null ? [] : result.rows.map(decodeRow);
  }

  async snapshotHostingProcessInstance(
    hostingProcessInstanceId: string,
    limits: AuditSnapshotLimits,
  ): Promise<AuditStreamSnapshot<IncidentAuditEvent>> {
    const host = encodeAuditText(hostingProcessInstanceId, "hostingProcessInstanceId");
    requireAuditLimits(limits);
    const values: unknown[] = [host];
    const contradicts = contradictsFiltersSql([hostingProcessInstanceFilter(hostingProcessInstanceId)], numbered(values), "strpos");
    const result = await this.#database.query<ReadRow>({
      text: `${coverageSql}, host_status AS (
          SELECT COUNT(*)::text AS event_count,
            COALESCE(SUM(octet_length(event_json)), 0)::text AS stored_bytes
          FROM bpmn_platform.audit_incident_events
          WHERE hosting_process_instance_id = $1
        )
        SELECT status.*, host_status.*, ${contradictedSql(contradicts)}, selected.*
        FROM status CROSS JOIN host_status
        LEFT JOIN LATERAL (
          SELECT ordinal AS order_ordinal, ordinal::text AS ordinal, event_id, actor_id,
            hosting_process_instance_id, incident_process_instance_id,
            incident_element_id, incident_activation::text AS incident_activation,
            incident_generation::text AS incident_generation, held_step_life,
            held_step_number::text AS held_step_number, action_kind,
            action_id, outcome, event_json
          FROM bpmn_platform.audit_incident_events
          WHERE hosting_process_instance_id = $1
          ORDER BY audit_incident_events.ordinal ASC
        ) selected ON true
        ORDER BY selected.order_ordinal ASC NULLS LAST
      `,
      values,
    });
    requireAvailable(result.rows);
    requireFilterAgreement(result.rows);
    const first = result.rows[0];
    if (first === undefined) throw new IncidentAuditStreamUnavailableError();
    const eventCount = decodeAuditInteger(first.event_count, "incident audit event count");
    const storedBytes = decodeAuditInteger(first.stored_bytes, "incident audit stored bytes");
    if (eventCount > limits.maxEvents || storedBytes > limits.maxStoredBytes) {
      throw new AuditSnapshotLimitError();
    }
    const stored = first.ordinal === null ? [] : result.rows.map(decodeRow);
    if (stored.length !== eventCount) throw new IncidentAuditStreamUnavailableError();
    const events = stored.map(({ event }) => event);
    return { headEventId: events.at(-1)?.eventId ?? null, events };
  }
}

const coverageSql = `WITH status AS (
  SELECT source_head.head::text AS source_head,
    sink_head.head::text AS sink_head,
    (SELECT COUNT(*) FROM bpmn_platform.operate_incident_action_audit_outbox)::text AS source_count,
    (SELECT COUNT(*) FROM bpmn_platform.audit_incident_events)::text AS sink_count,
    (SELECT MIN(ordinal)::text FROM bpmn_platform.operate_incident_action_audit_outbox) AS source_first,
    (SELECT MAX(ordinal)::text FROM bpmn_platform.operate_incident_action_audit_outbox) AS source_last,
    (SELECT MIN(ordinal)::text FROM bpmn_platform.audit_incident_events) AS sink_first,
    (SELECT MAX(ordinal)::text FROM bpmn_platform.audit_incident_events) AS sink_last,
    NOT EXISTS (
      SELECT 1
      FROM bpmn_platform.operate_incident_action_audit_outbox source
      FULL JOIN bpmn_platform.audit_incident_events sink USING (ordinal)
      WHERE source.ordinal IS NULL OR sink.ordinal IS NULL
        OR source.event_id <> sink.event_id
        OR source.action_id <> sink.action_id
        OR source.action_outcome <> sink.outcome
        OR source.event_json <> sink.event_json
    ) AS exact_coverage
  FROM bpmn_platform.operate_incident_action_audit_source_head source_head
  CROSS JOIN bpmn_platform.audit_incident_sink_head sink_head
  WHERE source_head.singleton = true AND sink_head.singleton = true
)`;

type ExactItem = Readonly<{
  ordinal: number;
  event: IncidentAuditEvent;
  encoded: string;
  eventId: Buffer;
  actionId: Buffer;
}>;

function exactItem(item: StoredIncidentAuditEvent): ExactItem {
  const ordinal = requireAuditOrdinal(item.ordinal, "incident audit source ordinal");
  const event = decodeIncidentAuditEvent(structuredClone(item.event));
  return {
    ordinal,
    event,
    encoded: JSON.stringify(event),
    eventId: encodeAuditText(event.eventId, "eventId"),
    actionId: encodeAuditText(event.actionId, "actionId"),
  };
}

async function requireExactSource(session: PostgresqlSession, exact: ExactItem): Promise<void> {
  const source = await session.query<Readonly<Record<string, unknown>> & Readonly<{
    event_id: unknown;
    action_id: unknown;
    action_outcome: unknown;
    event_json: unknown;
  }>>({
    text: `
      SELECT event_id, action_id, action_outcome, event_json
      FROM bpmn_platform.operate_incident_action_audit_outbox WHERE ordinal = $1
      FOR SHARE
    `,
    values: [exact.ordinal],
  });
  const row = source.rows[0];
  if (row === undefined) throw new IncidentAuditStreamUnavailableError();
  if (
    source.rows.length !== 1 ||
    !equalAuditBytes(row.event_id, exact.eventId) ||
    !equalAuditBytes(row.action_id, exact.actionId) ||
    row.action_outcome !== exact.event.outcome ||
    row.event_json !== exact.encoded
  ) throw new IncidentAuditEventIntegrityError(exact.event.eventId);
}

async function readOrdinal(
  session: PostgresqlSession,
  ordinal: number,
): Promise<StoredIncidentAuditEvent | null> {
  const result = await session.query<IncidentRow>({
    text: `
      SELECT ordinal::text AS ordinal, event_id, actor_id,
        hosting_process_instance_id, incident_process_instance_id,
        incident_element_id, incident_activation::text AS incident_activation,
        incident_generation::text AS incident_generation, held_step_life,
        held_step_number::text AS held_step_number, action_kind,
        action_id, outcome, event_json
      FROM bpmn_platform.audit_incident_events WHERE ordinal = $1
    `,
    values: [ordinal],
  });
  return result.rows[0] === undefined ? null : decodeRow(result.rows[0]);
}

function decodeRow(row: IncidentRow): StoredIncidentAuditEvent {
  try {
    const encoded = requireString(row.event_json, "event_json");
    const event = decodeIncidentAuditEvent(JSON.parse(encoded));
    const subject = incidentAuditSubjectColumns(event);
    if (
      JSON.stringify(event) !== encoded ||
      event.eventId !== decodeAuditText(row.event_id, "event_id") ||
      event.actorId !== decodeAuditText(row.actor_id, "actor_id") ||
      event.hostingProcessInstanceId !== decodeAuditText(row.hosting_process_instance_id, "hosting_process_instance_id") ||
      subject.incident_process_instance_id !== nullable(row.incident_process_instance_id, (value) => decodeAuditText(value, "incident_process_instance_id")) ||
      subject.incident_element_id !== nullable(row.incident_element_id, (value) => decodeAuditText(value, "incident_element_id")) ||
      subject.incident_activation !== nullable(row.incident_activation, (value) => requireAuditOrdinal(value, "incident_activation")) ||
      subject.incident_generation !== nullable(row.incident_generation, (value) => requireAuditOrdinal(value, "incident_generation")) ||
      subject.held_step_life !== nullable(row.held_step_life, (value) => decodeAuditText(value, "held_step_life")) ||
      subject.held_step_number !== nullable(row.held_step_number, (value) => requireAuditOrdinal(value, "held_step_number")) ||
      event.actionKind !== row.action_kind ||
      event.actionId !== decodeAuditText(row.action_id, "action_id") ||
      event.outcome !== row.outcome
    ) throw new TypeError("stored incident audit columns disagree with event JSON");
    return { ordinal: requireAuditOrdinal(row.ordinal, "incident audit ordinal"), event };
  } catch (error: unknown) {
    throw new IncidentAuditStoredValueError(error);
  }
}

function requireAvailable(rows: readonly ReadRow[]): void {
  const status = rows[0];
  if (status === undefined) throw new IncidentAuditStreamUnavailableError();
  try {
    const sourceHead = decodeAuditInteger(status.source_head, "incident audit source head");
    const sinkHead = decodeAuditInteger(status.sink_head, "incident audit sink head");
    const sourceCount = decodeAuditInteger(status.source_count, "incident audit source count");
    const sinkCount = decodeAuditInteger(status.sink_count, "incident audit sink count");
    if (
      status.exact_coverage !== true || sourceHead !== sinkHead ||
      !exactPrefix(sourceHead, sourceCount, status.source_first, status.source_last) ||
      !exactPrefix(sinkHead, sinkCount, status.sink_first, status.sink_last)
    ) throw new TypeError("incident audit sink is not an exact source prefix");
  } catch (error: unknown) {
    throw new IncidentAuditStreamUnavailableError(error);
  }
}

function exactPrefix(
  head: number,
  count: number,
  first: unknown,
  last: unknown,
): boolean {
  return head === 0
    ? count === 0 && first === null && last === null
    : count === head &&
      requireAuditOrdinal(first, "incident audit first ordinal") === 1 &&
      requireAuditOrdinal(last, "incident audit last ordinal") === head;
}

function requireQuery(query: IncidentAuditRepositoryQuery): void {
  requireAuditOrdinal(query.limit, "incident audit limit");
  if (query.afterOrdinal !== undefined) {
    requireAuditOrdinal(query.afterOrdinal, "afterOrdinal");
  }
  switch (query.actionKind) {
    case undefined:
    case "retryIncident":
    case "cancelIncidentProcess":
    case "cancelInstance":
    case "releaseHeldStep":
      break;
    default:
      throw new TypeError("incident audit actionKind is not public");
  }
}

/** Whether a stored event contradicts, about a filter of this read, the columns by which the read selects. */
function contradictedSql(contradicts: string): string {
  return `EXISTS (SELECT 1 FROM bpmn_platform.audit_incident_events WHERE ${contradicts}) AS filter_contradicted`;
}

function requireFilterAgreement(rows: readonly ReadRow[]): void {
  if (rows[0]?.filter_contradicted !== false) {
    throw new IncidentAuditStoredValueError(new TypeError("stored incident audit columns disagree with event JSON"));
  }
}

/** Identity columns are bytea; the action kind is text, and so is what is searched for in the event. */
function numbered(values: unknown[]): (value: string | number, column: string | null) => string {
  return (value, column) => {
    values.push(typeof value === "string" && column !== null && column !== "action_kind" ? encodeAuditText(value, column) : value);
    return `$${values.length}`;
  };
}

function nullable<Stored, Value>(value: Stored | null, decode: (value: Stored) => Value): Value | null {
  return value === null ? null : decode(value);
}

function requireString(value: unknown, label: string): string {
  if (typeof value !== "string" || value.length === 0) {
    throw new TypeError(`${label} must be nonempty text`);
  }
  return value;
}
