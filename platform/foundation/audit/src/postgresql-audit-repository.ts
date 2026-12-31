import {
  decodeWorkAuditEvent,
} from "@bpmn-lean/platform-contracts";
import type { WorkAuditEvent } from "@bpmn-lean/platform-contracts";
import type {
  PostgresqlRuntime,
  PostgresqlSession,
} from "@bpmn-lean/platform-postgresql-runtime";

import {
  AuditEventIntegrityError,
  AuditStoredValueError,
  AuditStreamUnavailableError,
  historyDisagrees,
} from "./audit-contracts.js";
import { AuditSnapshotLimitError } from "./bounded-audit-snapshot.js";
import type {
  AuditRepository,
  AuditRepositoryQuery,
  StoredAuditEvent,
} from "./audit-contracts.js";
import type {
  AuditSnapshotLimits,
  AuditStreamSnapshot,
} from "./bounded-audit-snapshot.js";
import { hostingProcessInstanceFilter, workAuditFilters } from "./audit-filter.js";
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

type AuditRow = Readonly<Record<string, unknown>> & Readonly<{
  ordinal: unknown;
  event_id: unknown;
  actor_id: unknown;
  task_process_instance_id: unknown;
  hosting_process_instance_id: unknown;
  task_element_id: unknown;
  task_activation: unknown;
  action_kind: unknown;
  action_id: unknown;
  action_outcome: unknown;
  event_json: unknown;
}>;

/** Strict source-ordinal Work audit sink over a caller-owned PostgreSQL runtime. */
export class PostgresqlAuditRepository implements AuditRepository {
  readonly #database: Pick<PostgresqlRuntime, "query" | "transaction">;

  readonly #wait: AuditDeliveryWait;

  constructor(database: Pick<PostgresqlRuntime, "query" | "transaction">, wait: AuditDeliveryWait = defaultAuditDeliveryWait) {
    this.#database = database;
    this.#wait = wait;
  }

  async record(item: StoredAuditEvent): Promise<number> {
    return await this.#database.transaction(async (session) =>
      await this.applyAuditRecord(session, item));
  }

  /** Applies one exact Work source ordinal without taking ownership of the caller transaction. */
  async applyAuditRecord(
    session: PostgresqlSession,
    item: StoredAuditEvent,
  ): Promise<number> {
    const exact = exactItem(item);
    const headResult = await session.query<Readonly<Record<string, unknown>> & Readonly<{ head: unknown }>>({
      text: `
          SELECT head::text AS head
          FROM bpmn_platform.audit_work_sink_head
          WHERE singleton = true
          FOR UPDATE
        `,
    });
    if (headResult.rows.length !== 1) {
      throw new AuditStreamUnavailableError(historyDisagrees(new TypeError("Work audit sink head is absent")));
    }
    const head = decodeAuditInteger(headResult.rows[0]?.head, "Work audit sink head");
    await requireExactSource(session, exact);
    if (exact.ordinal <= head) {
      const retained = await readOrdinal(session, exact.ordinal);
      if (retained === null || JSON.stringify(retained.event) !== exact.encoded) {
        throw new AuditEventIntegrityError(exact.event.eventId);
      }
      return exact.ordinal;
    }
    if (exact.ordinal !== head + 1) {
      throw new AuditEventIntegrityError(exact.event.eventId);
    }
    const collision = await session.query({
      text: `
          SELECT ordinal FROM bpmn_platform.audit_work_events
          WHERE event_id = $1 OR (action_id = $2 AND action_outcome = $3)
          LIMIT 1
        `,
      values: [exact.eventId, exact.actionId, exact.event.action.outcome],
    });
    if (collision.rows.length !== 0) {
      throw new AuditEventIntegrityError(exact.event.eventId);
    }
    const inserted = await session.query({
      text: `
          INSERT INTO bpmn_platform.audit_work_events (
            ordinal, event_id, actor_id, task_process_instance_id,
            hosting_process_instance_id, task_element_id, task_activation,
            action_kind, action_id, action_outcome, event_json
          ) VALUES ($1, $2, $3, $4, $5, $6, $7, $8, $9, $10, $11)
        `,
      values: [
        exact.ordinal,
        exact.eventId,
        encodeAuditText(exact.event.actorId, "actorId"),
        encodeAuditText(exact.event.taskId.processInstanceId, "task processInstanceId"),
        encodeAuditText(exact.event.hostingProcessInstanceId, "hostingProcessInstanceId"),
        encodeAuditText(exact.event.taskId.elementId, "task elementId"),
        exact.event.taskId.activation,
        exact.event.action.kind,
        exact.actionId,
        exact.event.action.outcome,
        exact.encoded,
      ],
    });
    if (inserted.rowCount !== 1) throw new AuditEventIntegrityError(exact.event.eventId);
    const advanced = await session.query({
      text: `
          UPDATE bpmn_platform.audit_work_sink_head SET head = $1
          WHERE singleton = true AND head = $2
        `,
      values: [exact.ordinal, head],
    });
    if (advanced.rowCount !== 1) throw new AuditEventIntegrityError(exact.event.eventId);
    return exact.ordinal;
  }

  async search(query: AuditRepositoryQuery, signal?: AbortSignal): Promise<ReadonlyArray<StoredAuditEvent>> {
    requireQuery(query);
    const rows = await this.#read({
      filters: workAuditFilters(query),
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
  ): Promise<AuditStreamSnapshot<WorkAuditEvent>> {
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

  async #read(selection: AuditStreamSelection, signal: AbortSignal | undefined): Promise<readonly AuditRow[]> {
    return await readPostgresqlAuditStream<AuditRow>(this.#database, workStream, selection, this.#wait, signal);
  }
}

const workStream: PostgresqlAuditStream = {
  name: "Work audit",
  source: "bpmn_platform.work_audit_outbox",
  sourceHead: "bpmn_platform.work_audit_source_head",
  sink: "bpmn_platform.audit_work_events",
  sinkHead: "bpmn_platform.audit_work_sink_head",
  outcomeColumn: "action_outcome",
  columnsSql: `event_id, actor_id, task_process_instance_id, hosting_process_instance_id, task_element_id,
        task_activation::text AS task_activation, action_kind, action_id, action_outcome, event_json`,
  unavailable: (cause) => new AuditStreamUnavailableError(cause),
  contradicted: (cause) => new AuditStoredValueError(cause),
};

type ExactItem = Readonly<{
  ordinal: number;
  event: WorkAuditEvent;
  encoded: string;
  eventId: Buffer;
  actionId: Buffer;
}>;

function exactItem(item: StoredAuditEvent): ExactItem {
  const ordinal = requireAuditOrdinal(item.ordinal, "Work audit source ordinal");
  const event = decodeWorkAuditEvent(structuredClone(item.event));
  return {
    ordinal,
    event,
    encoded: JSON.stringify(event),
    eventId: encodeAuditText(event.eventId, "eventId"),
    actionId: encodeAuditText(event.action.actionId, "actionId"),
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
      FROM bpmn_platform.work_audit_outbox WHERE ordinal = $1
      FOR SHARE
    `,
    values: [exact.ordinal],
  });
  const row = source.rows[0];
  if (row === undefined) throw new AuditStreamUnavailableError(historyDisagrees());
  if (
    source.rows.length !== 1 ||
    !equalAuditBytes(row.event_id, exact.eventId) ||
    !equalAuditBytes(row.action_id, exact.actionId) ||
    row.action_outcome !== exact.event.action.outcome ||
    row.event_json !== exact.encoded
  ) {
    throw new AuditEventIntegrityError(exact.event.eventId);
  }
}

async function readOrdinal(
  session: PostgresqlSession,
  ordinal: number,
): Promise<StoredAuditEvent | null> {
  const result = await session.query<AuditRow>({
    text: `
      SELECT ordinal::text AS ordinal, event_id, actor_id,
        task_process_instance_id, hosting_process_instance_id,
        task_element_id, task_activation::text AS task_activation,
        action_kind, action_id, action_outcome, event_json
      FROM bpmn_platform.audit_work_events WHERE ordinal = $1
    `,
    values: [ordinal],
  });
  return result.rows[0] === undefined ? null : decodeRow(result.rows[0]);
}

function decodeRow(row: AuditRow): StoredAuditEvent {
  try {
    const encoded = requireString(row.event_json, "event_json");
    const event = decodeWorkAuditEvent(JSON.parse(encoded));
    if (
      JSON.stringify(event) !== encoded ||
      event.eventId !== decodeAuditText(row.event_id, "event_id") ||
      event.actorId !== decodeAuditText(row.actor_id, "actor_id") ||
      event.taskId.processInstanceId !== decodeAuditText(row.task_process_instance_id, "task_process_instance_id") ||
      event.hostingProcessInstanceId !== decodeAuditText(row.hosting_process_instance_id, "hosting_process_instance_id") ||
      event.taskId.elementId !== decodeAuditText(row.task_element_id, "task_element_id") ||
      event.taskId.activation !== requireAuditOrdinal(row.task_activation, "task_activation") ||
      event.action.kind !== row.action_kind ||
      event.action.actionId !== decodeAuditText(row.action_id, "action_id") ||
      event.action.outcome !== row.action_outcome
    ) throw new TypeError("stored Work audit columns disagree with event JSON");
    return { ordinal: requireAuditOrdinal(row.ordinal, "audit ordinal"), event };
  } catch (error: unknown) {
    throw new AuditStoredValueError(error);
  }
}

function requireQuery(query: AuditRepositoryQuery): void {
  encodeAuditText(query.actorId, "actorId");
  requireAuditOrdinal(query.limit, "audit limit");
  if (query.afterOrdinal !== undefined) requireAuditOrdinal(query.afterOrdinal, "afterOrdinal");
  switch (query.actionKind) {
    case undefined:
    case "claim":
    case "release":
    case "completion":
      break;
    default:
      throw new TypeError("audit actionKind is not public");
  }
}

function requireString(value: unknown, label: string): string {
  if (typeof value !== "string" || value.length === 0) {
    throw new TypeError(`${label} must be nonempty text`);
  }
  return value;
}
