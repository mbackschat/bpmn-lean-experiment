import { DamagedEntryKind, readableAuditEvents } from "@bpmn-lean/platform-contracts";
import type {
  PostgresqlRow,
  PostgresqlRuntime,
  PostgresqlSession,
} from "@bpmn-lean/platform-postgresql-runtime";
import { readableItems } from "@bpmn-lean/platform-recovery-runtime";

import type {
  IncidentActionBinding,
  IncidentActionOutcomeResult,
  IncidentActionRecoveryRepository,
  IncidentActionRepository,
  IncidentActionReservationResult,
  IncidentActionResult,
  IncidentActionSubmissionResult,
  IncidentAuditEvent,
  IncidentAuditOutboxItem,
  StoredIncidentAction,
} from "./incident-contracts.js";
import {
  applyPostgresqlIncidentAuditAcknowledgement,
  decodePostgresqlIncidentAuditItem,
} from "./postgresql-incident-audit-recovery-storage.js";
import {
  OperateIncidentIntegrityError,
  OperateIncidentStoredValueError,
  requireIncidentAuditDeliveryLimit,
} from "./incident-contracts.js";
import {
  decodeStoredAction,
  outcomeEffect,
  requireActionColumns,
  requireAuditMatches,
  requireNonemptyString,
  sameJson,
  snapshotActionBinding,
  snapshotActionResult,
  snapshotAuditEvent,
  subjectColumns,
  waitsForCancel,
} from "./incident-values.js";
import { finishedIncidentOf, lockHostOfFinishedIncident, removeFinishedIncident } from "./postgresql-finished-incidents.js";
import {
  applyPostgresqlIncidentRecoveryOutcome,
  applyPostgresqlIncidentRecoverySubmission,
} from "./postgresql-incident-action-recovery-storage.js";
import { OperatePostgresqlRecoveryFamily } from "./postgresql-operate-recovery-candidates.js";
import { decodePostgresqlOperateRegistration } from "./postgresql-process-instance-repository.js";
import {
  encodePostgresqlByteText,
  requirePostgresqlByteText,
  requirePostgresqlSafeInteger,
  requirePostgresqlString,
} from "./process-instance-values.js";

const actionColumns = `
  action_id,
  actor_id,
  hosting_process_instance_id,
  incident_process_instance_id,
  incident_element_id,
  incident_activation,
  incident_generation,
  held_step_life,
  held_step_number,
  action_kind,
  binding_json,
  state,
  result_json
`;

/** Shared PostgreSQL incident-action CAS state and source-ordered audit outbox. */
export class PostgresqlIncidentActionRepository
  implements IncidentActionRepository, IncidentActionRecoveryRepository
{
  readonly #runtime: PostgresqlRuntime;

  constructor(runtime: PostgresqlRuntime) {
    this.#runtime = runtime;
  }

  async get(actionIdValue: string): Promise<StoredIncidentAction | null> {
    const actionId = encodePostgresqlByteText(requireNonemptyString(actionIdValue, "actionId"));
    const row = (await this.#runtime.query({
      text: `
        SELECT ${actionColumns}
        FROM bpmn_platform.operate_incident_actions
        WHERE action_id = $1
      `,
      values: [actionId],
    })).rows[0];
    return row === undefined ? null : decodeActionRow(row);
  }

  async applyRecoverySubmission(
    session: PostgresqlSession, expectedValue: StoredIncidentAction,
  ): Promise<boolean> {
    return applyPostgresqlIncidentRecoverySubmission(
      incidentRecoveryStorage,
      session,
      expectedValue,
    );
  }

  async applyRecoveryOutcome(
    session: PostgresqlSession,
    expectedValue: StoredIncidentAction,
    resultValue: IncidentActionResult,
    auditValue: IncidentAuditEvent,
  ): Promise<void> {
    await lockHostOfFinishedIncident(session, snapshotAuditEvent(auditValue));
    await applyPostgresqlIncidentRecoveryOutcome(
      incidentRecoveryStorage,
      session,
      expectedValue,
      resultValue,
      auditValue,
    );
  }

  async reserve(
    bindingValue: IncidentActionBinding,
    auditValue: IncidentAuditEvent,
  ): Promise<IncidentActionReservationResult> {
    const binding = snapshotActionBinding(bindingValue);
    const audit = snapshotAuditEvent(auditValue);
    requireAuditMatches(audit, binding, "reserved");
    const actionId = encodePostgresqlByteText(binding.actionId);
    return await this.#runtime.transaction(async (session) => {
      const retained = await selectAction(session, actionId, true);
      if (retained !== null) return classifyReservation(retained, binding);
      await requireRegistration(session, binding);
      if (waitsForCancel(binding.interaction.kind)) {
        const cancellations = await openCancellations(session, binding);
        if (cancellations.length > 0) return { kind: "cancelUnderway", cancellations };
      }
      const subject = subjectColumns(binding);
      const inserted = await session.query({
        text: `
          INSERT INTO bpmn_platform.operate_incident_actions (
            action_id,
            actor_id,
            hosting_process_instance_id,
            incident_process_instance_id,
            incident_element_id,
            incident_activation,
            incident_generation,
            held_step_life,
            held_step_number,
            action_kind,
            binding_json,
            state,
            result_json
          ) VALUES ($1, $2, $3, $4, $5, $6, $7, $8, $9, $10, $11, 'reserved', NULL)
          ON CONFLICT DO NOTHING
          RETURNING ${actionColumns}
        `,
        values: [
          actionId,
          encodePostgresqlByteText(binding.actorId),
          encodePostgresqlByteText(binding.hostingInstance.processInstanceId),
          subject.incident_process_instance_id === null ? null : encodePostgresqlByteText(subject.incident_process_instance_id),
          subject.incident_element_id === null ? null : encodePostgresqlByteText(subject.incident_element_id),
          subject.incident_activation,
          subject.incident_generation,
          subject.held_step_life === null ? null : encodePostgresqlByteText(subject.held_step_life),
          subject.held_step_number,
          binding.interaction.kind,
          JSON.stringify(binding),
        ],
      });
      const insertedRow = inserted.rows[0];
      if (insertedRow === undefined) {
        const raced = await selectAction(session, actionId, true);
        if (raced === null) {
          throw new OperateIncidentIntegrityError(
            "incident action conflict did not retain one action",
          );
        }
        return classifyReservation(raced, binding);
      }
      const action = decodeActionRow(insertedRow);
      await recordOutbox(session, audit);
      return { kind: "reserved", action };
    });
  }

  async beginSubmission(
    actionIdValue: string,
    bindingValue: IncidentActionBinding,
  ): Promise<IncidentActionSubmissionResult> {
    const actionIdText = requireNonemptyString(actionIdValue, "actionId");
    const binding = snapshotActionBinding(bindingValue);
    if (binding.actionId !== actionIdText) return { kind: "conflict" };
    const actionId = encodePostgresqlByteText(actionIdText);
    return await this.#runtime.transaction(async (session) => {
      const action = await selectAction(session, actionId, true);
      if (action === null || !sameJson(action.binding, binding)) {
        return { kind: "conflict" };
      }
      switch (action.state) {
        case "reserved":
        case "indeterminate": {
          const updated = await session.query({
            text: `
              UPDATE bpmn_platform.operate_incident_actions
              SET state = 'submitting', result_json = NULL
              WHERE action_id = $1 AND state = $2
              RETURNING ${actionColumns}
            `,
            values: [actionId, action.state],
          });
          const row = updated.rows[0];
          return row === undefined
            ? { kind: "conflict" }
            : { kind: "acquired", from: action.state, action: decodeActionRow(row) };
        }
        case "submitting":
        case "committed":
        case "rejected":
        case "outcomeUnknown":
          return { kind: "retained", action };
      }
    });
  }

  async recordOutcome(
    bindingValue: IncidentActionBinding,
    resultValue: IncidentActionResult,
    auditValue: IncidentAuditEvent,
  ): Promise<IncidentActionOutcomeResult> {
    const binding = snapshotActionBinding(bindingValue);
    const result = snapshotActionResult(resultValue);
    const audit = snapshotAuditEvent(auditValue);
    if (
      result.actionId !== binding.actionId ||
      !sameJson(result.interaction, binding.interaction)
    ) {
      return { kind: "conflict" };
    }
    requireAuditMatches(audit, binding, result.state);
    const actionId = encodePostgresqlByteText(binding.actionId);
    return await this.#runtime.transaction(async (session) => {
      await lockHostOfFinishedIncident(session, audit);
      const current = await selectAction(session, actionId, true);
      if (current === null || !sameJson(current.binding, binding)) {
        return { kind: "conflict" };
      }
      switch (outcomeEffect(current, result)) {
        case "contradict":
          return { kind: "conflict" };
        case "retain":
          if (current.state === "indeterminate" && result.state === "indeterminate") await recordOutbox(session, audit);
          return { kind: "retained", action: current };
        case "record":
          break;
      }
      const updated = await session.query({
        text: `
          UPDATE bpmn_platform.operate_incident_actions
          SET state = $1, result_json = $2
          WHERE action_id = $3 AND state = $4
          RETURNING ${actionColumns}
        `,
        values: [result.state, JSON.stringify(result), actionId, current.state],
      });
      const row = updated.rows[0];
      if (row === undefined) return { kind: "conflict" };
      const action = decodeActionRow(row);
      await recordOutbox(session, audit);
      return { kind: "recorded", action };
    });
  }

  async listReconciliableActionIds(reportUnreadable: (error: unknown) => void): Promise<ReadonlyArray<string>> {
    const result = await this.#runtime.query({
      text: `
        SELECT action_id
        FROM bpmn_platform.operate_incident_actions
        WHERE state IN ('reserved', 'submitting', 'indeterminate')
        ORDER BY action_id ASC
      `,
    });
    return readableItems(result.rows, (row) => requirePostgresqlByteText(row, "action_id"), reportUnreadable);
  }

  /** The next events in their order, up to the first that cannot be read. That one is thrown where it is the next, named by its place. */
  async listUndeliveredAuditEvents(limitValue?: number): Promise<
    ReadonlyArray<IncidentAuditOutboxItem>
  > {
    const limit = requireIncidentAuditDeliveryLimit(limitValue);
    const result = await this.#runtime.query({
      text: `
        SELECT ordinal, event_id, action_id, action_outcome, event_json, delivered
        FROM bpmn_platform.operate_incident_action_audit_outbox
        WHERE delivered = false
        ORDER BY ordinal ASC
        ${limit === undefined ? "" : "LIMIT $1"}
      `,
      ...(limit === undefined ? {} : { values: [limit] }),
    });
    return readableAuditEvents(DamagedEntryKind.IncidentAuditEvent, result.rows, decodePostgresqlIncidentAuditItem, (error) => error instanceof OperateIncidentStoredValueError);
  }

  async acknowledgeAuditEvent(eventIdValue: string): Promise<void> {
    const eventId = encodePostgresqlByteText(
      requireNonemptyString(eventIdValue, "eventId"),
    );
    const result = await this.#runtime.query({
      text: `
        UPDATE bpmn_platform.operate_incident_action_audit_outbox
        SET delivered = true
        WHERE event_id = $1
        RETURNING event_id
      `,
      values: [eventId],
    });
    if (result.rows.length > 1) {
      throw new OperateIncidentIntegrityError(
        "audit acknowledgement changed multiple rows",
      );
    }
  }

  /** Revalidates and acknowledges an exact prepared item in the caller transaction. */
  async applyAuditAcknowledgement(
    session: PostgresqlSession,
    item: IncidentAuditOutboxItem,
  ): Promise<void> {
    await applyPostgresqlIncidentAuditAcknowledgement(session, item);
  }
}

async function selectAction(
  session: PostgresqlSession,
  actionId: Buffer,
  forUpdate: boolean,
): Promise<StoredIncidentAction | null> {
  const row = (await session.query({
    text: `
      SELECT ${actionColumns}
      FROM bpmn_platform.operate_incident_actions
      WHERE action_id = $1
      ${forUpdate ? "FOR UPDATE" : ""}
    `,
    values: [actionId],
  })).rows[0];
  return row === undefined ? null : decodeActionRow(row);
}

function classifyReservation(
  retained: StoredIncidentAction,
  binding: IncidentActionBinding,
): IncidentActionReservationResult {
  if (retained.binding.actorId !== binding.actorId) return { kind: "forbidden" };
  return sameJson(retained.binding, binding)
    ? { kind: "retained", action: retained }
    : { kind: "conflict" };
}

function decodeActionRow(row: PostgresqlRow): StoredIncidentAction {
  try {
    const action = decodeStoredAction(row.binding_json, row.state, row.result_json);
    requireActionColumns(action.binding, {
      action_id: requirePostgresqlByteText(row, "action_id"),
      actor_id: requirePostgresqlByteText(row, "actor_id"),
      hosting_process_instance_id: requirePostgresqlByteText(row, "hosting_process_instance_id"),
      incident_process_instance_id: row.incident_process_instance_id === null
        ? null
        : requirePostgresqlByteText(row, "incident_process_instance_id"),
      incident_element_id: row.incident_element_id === null ? null : requirePostgresqlByteText(row, "incident_element_id"),
      incident_activation: row.incident_activation === null ? null : requirePostgresqlSafeInteger(row, "incident_activation", 1),
      incident_generation: row.incident_generation === null ? null : requirePostgresqlSafeInteger(row, "incident_generation", 1),
      held_step_life: row.held_step_life === null ? null : requirePostgresqlByteText(row, "held_step_life"),
      held_step_number: row.held_step_number === null ? null : requirePostgresqlSafeInteger(row, "held_step_number", 1),
      action_kind: requirePostgresqlString(row, "action_kind"),
    });
    return action;
  } catch (error: unknown) {
    if (error instanceof OperateIncidentStoredValueError) throw error;
    throw new OperateIncidentStoredValueError(error);
  }
}

/**
 * The cancellations of the instance that are stored without a final result. One that another transaction stores just now comes after this action.
 * One that the recovery Workers gave up for good never gets a result, so nothing waits for it.
 */
async function openCancellations(session: PostgresqlSession, binding: IncidentActionBinding): Promise<readonly string[]> {
  const { rows } = await session.query({
    text: `
      SELECT action_id
      FROM bpmn_platform.operate_incident_actions AS action
      WHERE hosting_process_instance_id = $1
        AND action_kind IN ('cancelIncidentProcess', 'cancelInstance')
        AND state IN ('reserved', 'submitting', 'indeterminate')
        AND NOT EXISTS (
          SELECT 1 FROM bpmn_platform.recovery_leases AS lease
          WHERE lease.family = '${OperatePostgresqlRecoveryFamily.IncidentAction}' AND lease.item_key = action.action_id AND lease.state = 'failed'
        )
      ORDER BY action_id
    `,
    values: [encodePostgresqlByteText(binding.hostingInstance.processInstanceId)],
  });
  return rows.map((row) => requirePostgresqlByteText(row, "action_id"));
}

async function requireRegistration(
  session: PostgresqlSession,
  binding: IncidentActionBinding,
): Promise<void> {
  const row = (await session.query({
    text: `
      SELECT
        ordinal,
        process_instance_id,
        process_id,
        definition_version,
        source_sha256,
        public_identity_json,
        process_locator,
        observation
      FROM bpmn_platform.operate_process_instances
      WHERE process_instance_id = $1 AND observation <> 'deleted'
      FOR SHARE
    `,
    values: [encodePostgresqlByteText(binding.hostingInstance.processInstanceId)],
  })).rows[0];
  if (row === undefined) {
    throw new OperateIncidentIntegrityError(
      "incident action has no hosting registration",
    );
  }
  try {
    const registration = decodePostgresqlOperateRegistration(row);
    if (
      !sameJson(registration.instance, binding.hostingInstance) ||
      registration.locator !== binding.locator
    ) {
      throw new OperateIncidentIntegrityError(
        "incident action hosting registration changed",
      );
    }
  } catch (error: unknown) {
    if (error instanceof OperateIncidentIntegrityError) throw error;
    throw new OperateIncidentStoredValueError(error);
  }
}

/** A reading from before a commit finds the ended incident by this event, so the same transaction takes it out of the stored list. */
async function recordOutbox(
  session: PostgresqlSession,
  event: IncidentAuditEvent,
): Promise<void> {
  if (await findRetainedAudit(session, event, false)) return;
  const finished = finishedIncidentOf(event);
  if (finished !== null) await removeFinishedIncident(session, finished);
  await session.query({
    text: `
      SELECT head
      FROM bpmn_platform.operate_incident_action_audit_source_head
      WHERE singleton = true
      FOR UPDATE
    `,
  });
  if (await findRetainedAudit(session, event, true)) return;
  const allocated = await session.query({
    text: `
      UPDATE bpmn_platform.operate_incident_action_audit_source_head
      SET head = head + 1
      WHERE singleton = true
      RETURNING head
    `,
  });
  const ordinal = allocated.rows[0] === undefined
    ? null
    : requirePostgresqlSafeInteger(allocated.rows[0], "head", 1);
  if (ordinal === null) {
    throw new OperateIncidentIntegrityError("incident audit source head is absent");
  }
  await session.query({
    text: `
      INSERT INTO bpmn_platform.operate_incident_action_audit_outbox (
        ordinal, event_id, action_id, action_outcome, event_json, delivered, hosting_process_instance_id
      ) VALUES ($1, $2, $3, $4, $5, false, $6)
    `,
    values: [
      ordinal,
      encodePostgresqlByteText(event.eventId),
      encodePostgresqlByteText(event.actionId),
      event.outcome,
      JSON.stringify(event),
      encodePostgresqlByteText(event.hostingProcessInstanceId),
    ],
  });
}

async function findRetainedAudit(
  session: PostgresqlSession,
  event: IncidentAuditEvent,
  forUpdate: boolean,
): Promise<boolean> {
  const result = await session.query({
    text: `
      SELECT ordinal, event_id, action_id, action_outcome, event_json, delivered
      FROM bpmn_platform.operate_incident_action_audit_outbox
      WHERE event_id = $1 OR (action_id = $2 AND action_outcome = $3)
      ORDER BY ordinal ASC
      ${forUpdate ? "FOR UPDATE" : ""}
    `,
    values: [
      encodePostgresqlByteText(event.eventId),
      encodePostgresqlByteText(event.actionId),
      event.outcome,
    ],
  });
  let retained = false;
  for (const row of result.rows) {
    const item = decodePostgresqlIncidentAuditItem(row);
    if (item.event.eventId === event.eventId) {
      if (!sameJson(item.event, event)) {
        throw new OperateIncidentIntegrityError(
          `incident audit event ${event.eventId} conflicts`,
        );
      }
      retained = true;
    }
    if (
      item.event.actionId === event.actionId &&
      item.event.outcome === event.outcome
    ) {
      if (!sameLogicalAudit(item.event, event)) {
        throw new OperateIncidentIntegrityError(
          `incident audit outcome ${event.actionId}/${event.outcome} conflicts`,
        );
      }
      retained = true;
    }
  }
  return retained;
}

function sameLogicalAudit(
  left: IncidentAuditEvent,
  right: IncidentAuditEvent,
): boolean {
  const { eventId: _leftEvent, recordedAt: _leftTime, ...leftLogical } = left;
  const { eventId: _rightEvent, recordedAt: _rightTime, ...rightLogical } = right;
  return sameJson(leftLogical, rightLogical);
}

const incidentRecoveryStorage = {
  loadForUpdate: async (session: PostgresqlSession, actionId: string) =>
    await selectAction(session, encodePostgresqlByteText(actionId), true),
  recordOutbox,
  requireAuditMatches,
};
