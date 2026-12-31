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

import { historyDisagrees } from "./audit-contracts.js";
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
import { hostingProcessInstanceFilter, incidentAuditFilters } from "./audit-filter.js";
import { defaultAuditDeliveryWait, readPostgresqlAuditStream } from "./postgresql-audit-stream.js";
import type { AuditDeliveryWait, AuditStreamSelection, PostgresqlAuditStream } from "./postgresql-audit-stream.js";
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

/** Strict source-ordinal incident-action audit sink over a caller-owned PostgreSQL runtime. */
export class PostgresqlIncidentAuditRepository implements IncidentAuditRepository {
  readonly #database: Pick<PostgresqlRuntime, "query" | "transaction">;

  readonly #wait: AuditDeliveryWait;

  constructor(database: Pick<PostgresqlRuntime, "query" | "transaction">, wait: AuditDeliveryWait = defaultAuditDeliveryWait) {
    this.#database = database;
    this.#wait = wait;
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
        historyDisagrees(new TypeError("incident audit sink head is absent")),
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
    signal?: AbortSignal,
  ): Promise<ReadonlyArray<StoredIncidentAuditEvent>> {
    requireQuery(query);
    const incidentId = query.incidentId === undefined
      ? undefined
      : decodePublicEffectIncidentId(query.incidentId, "incident audit query incidentId");
    const rows = await this.#read({
      filters: incidentAuditFilters({ ...query, ...(incidentId === undefined ? {} : { incidentId }) }),
      ...(query.order === undefined ? {} : { order: query.order }),
      ...(query.afterOrdinal === undefined ? {} : { afterOrdinal: query.afterOrdinal }),
      limit: query.limit,
    }, signal);
    return rows.map(decodeRow);
  }

  async snapshotHostingProcessInstance(
    hostingProcessInstanceId: string,
    limits: AuditSnapshotLimits,
    signal?: AbortSignal,
  ): Promise<AuditStreamSnapshot<IncidentAuditEvent>> {
    encodeAuditText(hostingProcessInstanceId, "hostingProcessInstanceId");
    requireAuditLimits(limits);
    const rows = await this.#read({
      filters: [hostingProcessInstanceFilter(hostingProcessInstanceId)],
      // One more than allowed tells that there are too many.
      limit: limits.maxEvents + 1,
    }, signal);
    const storedBytes = rows.reduce((sum, { event_json: encoded }) => sum + Buffer.byteLength(String(encoded)), 0);
    if (rows.length > limits.maxEvents || storedBytes > limits.maxStoredBytes) {
      throw new AuditSnapshotLimitError();
    }
    const events = rows.map((row) => decodeRow(row).event);
    return { headEventId: events.at(-1)?.eventId ?? null, events };
  }

  async #read(selection: AuditStreamSelection, signal: AbortSignal | undefined): Promise<readonly IncidentRow[]> {
    return await readPostgresqlAuditStream<IncidentRow>(this.#database, incidentStream, selection, this.#wait, signal);
  }
}

const incidentStream: PostgresqlAuditStream = {
  name: "incident audit",
  source: "bpmn_platform.operate_incident_action_audit_outbox",
  sourceHead: "bpmn_platform.operate_incident_action_audit_source_head",
  sink: "bpmn_platform.audit_incident_events",
  sinkHead: "bpmn_platform.audit_incident_sink_head",
  outcomeColumn: "outcome",
  columnsSql: `event_id, actor_id, hosting_process_instance_id, incident_process_instance_id, incident_element_id,
        incident_activation::text AS incident_activation, incident_generation::text AS incident_generation, held_step_life,
        held_step_number::text AS held_step_number, action_kind, action_id, outcome, event_json`,
  unavailable: (cause) => new IncidentAuditStreamUnavailableError(cause),
  contradicted: (cause) => new IncidentAuditStoredValueError(cause),
};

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
  if (row === undefined) throw new IncidentAuditStreamUnavailableError(historyDisagrees());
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

function nullable<Stored, Value>(value: Stored | null, decode: (value: Stored) => Value): Value | null {
  return value === null ? null : decode(value);
}

function requireString(value: unknown, label: string): string {
  if (typeof value !== "string" || value.length === 0) {
    throw new TypeError(`${label} must be nonempty text`);
  }
  return value;
}
