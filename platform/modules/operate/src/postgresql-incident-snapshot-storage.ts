import { decodePublicIncident, UnreadCause } from "@bpmn-lean/platform-contracts";
import type { HeldStep, PublicIncident, UnsupportedIncident, UntakenStepsReading } from "@bpmn-lean/platform-contracts";
import type {
  PostgresqlRow,
  PostgresqlSession,
} from "@bpmn-lean/platform-postgresql-runtime";
import { decodeExactText } from "@bpmn-lean/platform-postgresql-runtime/exact-text";
import { actionHeadsSql } from "@bpmn-lean/platform-recovery-runtime";

import type { OperateProcessRegistration } from "./incident-contracts.js";
import { sameJson } from "./incident-values.js";
import { wasIncidentFinishedSince } from "./postgresql-finished-incidents.js";
import {
  completeIncidentSnapshotGenerationIfReady,
  PostgresqlIncidentSnapshotStoredValueError,
} from "./postgresql-incident-snapshot-generation.js";
import {
  decodePostgresqlOperateRegistration,
} from "./postgresql-process-instance-repository.js";
import { encodePostgresqlByteText } from "./process-instance-values.js";

export type PreparedIncidentSnapshotItem = Readonly<{
  generation: number;
  populationOrdinal: number;
  expectedRegistration: OperateProcessRegistration;
  currentRegistration: OperateProcessRegistration;
  /** The numbers of the newest audit events of both modules before the engine was asked. */
  actionHeads: Readonly<{ work: number; operate: number }>;
}>;

/**
 * One Process's open incidents, the ones Product 2 presents and the notices of the ones it cannot, its held steps and the
 * steps no Worker has taken, which stand under no ceiling here and are `null` exactly where its observation told nothing.
 */
export type PreparedIncidents = Readonly<{
  incidents: readonly PublicIncident[];
  unsupportedIncidents: readonly UnsupportedIncident[];
  heldSteps: readonly HeldStep[];
  untakenSteps: UntakenStepsReading | null;
}>;

export const IncidentSnapshotObservationKind = {
  Observed: "observed",
  Closed: "closed",
  RetainedClosed: "retainedClosed",
  Unreadable: "unreadable",
} as const;

export type IncidentSnapshotObservationKind =
  typeof IncidentSnapshotObservationKind[keyof typeof IncidentSnapshotObservationKind];

/**
 * Reads the item of an instance the present generation still asks, and its current registration, without a lock. The
 * present generation is the one being built, or else the complete one. `null` when another worker settled the item. One
 * whose registration is gone is damaged and not settled: the list goes on without it, as without any it cannot read.
 */
export async function readPreparedIncidentSnapshotItem(
  session: PostgresqlSession,
  processInstanceId: string,
): Promise<PreparedIncidentSnapshotItem | null> {
  const result = await session.query<PostgresqlRow>({
    text: `
      SELECT
        item.generation,
        item.population_ordinal,
        item.process_instance_id AS item_process_instance_id,
        item.expected_ordinal,
        item.expected_process_id,
        item.expected_definition_version,
        item.expected_source_sha256,
        item.expected_public_identity_json,
        item.expected_process_locator,
        item.expected_observation,
        item.state AS item_state,
        item.observed_at AS item_observed_at,
        process.ordinal,
        process.process_instance_id,
        process.process_id,
        process.definition_version,
        process.source_sha256,
        process.public_identity_json,
        process.process_locator,
        process.observation,
        process.population_ordinal AS current_population_ordinal,
        ${actionHeadsSql}
      FROM bpmn_platform.operate_incident_snapshot_control AS control
      JOIN bpmn_platform.operate_incident_snapshot_generation_items AS item
        ON item.generation = COALESCE(control.building_generation, control.completed_generation)
      LEFT JOIN bpmn_platform.operate_process_instances AS process
        ON process.process_instance_id = item.process_instance_id
      WHERE control.singleton = true AND item.process_instance_id = $1
    `,
    values: [text(processInstanceId)],
  });
  const row = result.rows[0];
  if (row === undefined) return null;
  if (result.rows.length === 1 && isAnswered(row)) return null;
  if (result.rows.length !== 1 || (row.item_state !== "pending" && row.item_state !== "unread")) {
    throw new PostgresqlIncidentSnapshotStoredValueError();
  }
  try {
    const generation = positive(row.generation);
    const populationOrdinal = positive(row.population_ordinal);
    const expectedRegistration = decodeExpectedRegistration(row);
    const currentRegistration = decodePostgresqlOperateRegistration(row);
    if (decodeByteText(row.item_process_instance_id) !== processInstanceId ||
        currentRegistration.instance.processInstanceId !== processInstanceId ||
        positive(row.current_population_ordinal) !== populationOrdinal) {
      throw new TypeError("incident snapshot item identity drifted");
    }
    return {
      generation,
      populationOrdinal,
      expectedRegistration,
      currentRegistration,
      actionHeads: { work: safeCount(row.work_action_head), operate: safeCount(row.operate_action_head) },
    };
  } catch (error: unknown) {
    if (error instanceof PostgresqlIncidentSnapshotStoredValueError) throw error;
    throw new PostgresqlIncidentSnapshotStoredValueError({ cause: error });
  }
}

/** Applies one prepared image only through the caller's lease-fenced transaction. */
export async function applyPreparedIncidentSnapshot(
  session: PostgresqlSession,
  preparedValue: PreparedIncidentSnapshotItem,
  observationKindValue: IncidentSnapshotObservationKind,
  incidentsValue: PreparedIncidents,
  maximumIncidents: number,
  productObservationContributed: boolean,
): Promise<void> {
  const prepared = structuredClone(preparedValue);
  requireCeiling(maximumIncidents);
  const control = await session.query<PostgresqlRow>({
    text: `
      SELECT COALESCE(building_generation, completed_generation) AS present_generation
      FROM bpmn_platform.operate_incident_snapshot_control
      WHERE singleton = true
      FOR UPDATE
    `,
  });
  if (nullablePositive(control.rows[0]?.present_generation) !== prepared.generation) return;

  const generation = await session.query<PostgresqlRow>({
    text: `
      SELECT target_population_head, materialized_through, succeeded_count, state
      FROM bpmn_platform.operate_incident_snapshot_generations
      WHERE generation = $1
      FOR UPDATE
    `,
    values: [prepared.generation],
  });
  const generationRow = generation.rows[0];
  if (generationRow === undefined || (generationRow.state !== "building" && generationRow.state !== "completed")) return;

  const item = await session.query<PostgresqlRow>({
    text: `
      SELECT
        generation, population_ordinal,
        process_instance_id AS item_process_instance_id,
        expected_ordinal, expected_process_id, expected_definition_version,
        expected_source_sha256, expected_public_identity_json,
        expected_process_locator, expected_observation, state AS item_state,
        observed_at AS item_observed_at
      FROM bpmn_platform.operate_incident_snapshot_generation_items
      WHERE generation = $1 AND population_ordinal = $2
      FOR UPDATE
    `,
    values: [prepared.generation, prepared.populationOrdinal],
  });
  const itemRow = item.rows[0];
  if (itemRow === undefined || isAnswered(itemRow)) return;
  // The answer of an instance the list went on without replaces its mark, in the complete generation too.
  const counted = itemRow.item_state === "unread";
  if (!counted) {
    if (generationRow.state !== "building") throw new PostgresqlIncidentSnapshotStoredValueError();
    validateGenerationCounts(generationRow, prepared.populationOrdinal);
  }
  if ((!counted && itemRow.item_state !== "pending") ||
      !sameJson(decodeExpectedRegistration(itemRow), prepared.expectedRegistration)) {
    throw new PostgresqlIncidentSnapshotStoredValueError();
  }

  const registration = await session.query<PostgresqlRow>({
    text: `
      SELECT *
      FROM bpmn_platform.operate_process_instances
      WHERE process_instance_id = $1
      FOR UPDATE
    `,
    values: [text(prepared.expectedRegistration.instance.processInstanceId)],
  });
  const registrationRow = registration.rows[0];
  if (registrationRow === undefined ||
      positive(registrationRow.population_ordinal) !== prepared.populationOrdinal) {
    throw new PostgresqlIncidentSnapshotStoredValueError();
  }
  const current = decodePostgresqlOperateRegistration(registrationRow);

  let observationKind = observationKindValue;
  let { incidents, unsupportedIncidents, heldSteps, untakenSteps } = structuredClone(incidentsValue);
  if (current.ordinal !== prepared.currentRegistration.ordinal ||
      !sameJson(current.instance, prepared.currentRegistration.instance) ||
      current.locator !== prepared.currentRegistration.locator) {
    return;
  }
  if (current.observation === "closed") {
    observationKind = IncidentSnapshotObservationKind.RetainedClosed;
    incidents = [];
    unsupportedIncidents = [];
    heldSteps = [];
    untakenSteps = null;
  } else if (current.observation !== prepared.currentRegistration.observation) {
    return;
  }
  const count = incidents.length + unsupportedIncidents.length + heldSteps.length;
  if (count > maximumIncidents ||
      (observationKind !== IncidentSnapshotObservationKind.Observed && count !== 0) ||
      (observationKind === IncidentSnapshotObservationKind.Observed) !== (untakenSteps !== null)) {
    throw new PostgresqlIncidentSnapshotStoredValueError();
  }
  const normalized = normalizeIncidents(incidents, current, maximumIncidents);
  const { processInstanceId: hostingProcessInstanceId } = current.instance;
  // The answer is from before a commit, so the instance is asked again.
  if (await wasIncidentFinishedSince(session, prepared.actionHeads.operate, normalized.map(({ incident: { id } }) => ({ hostingProcessInstanceId, incidentId: id })))) return;

  await session.query({
    text: `
      DELETE FROM bpmn_platform.operate_incident_snapshot_incidents
      WHERE generation = $1 AND process_instance_id = $2
    `,
    values: [prepared.generation, text(current.instance.processInstanceId)],
  });
  for (const incident of normalized) {
    const id = incident.incident.id;
    await session.query({
      text: `
        INSERT INTO bpmn_platform.operate_incident_snapshot_incidents (
          generation, process_instance_id, incident_process_instance_id,
          incident_element_id, incident_activation, incident_generation, incident_json
        ) VALUES ($1, $2, $3, $4, $5, $6, $7)
      `,
      values: [
        prepared.generation,
        text(current.instance.processInstanceId),
        text(id.effectId.processInstanceId),
        text(id.effectId.elementId),
        id.effectId.activation,
        id.generation,
        JSON.stringify(incident),
      ],
    });
  }

  // An unreadable answer tells nothing of the registration, which keeps what is known of it.
  const unreadable = observationKind === IncidentSnapshotObservationKind.Unreadable;
  const nextObservation = unreadable
    ? current.observation
    : observationKind === IncidentSnapshotObservationKind.Observed ? "active" : "closed";
  const changedRegistration = await session.query({
    text: `
      UPDATE bpmn_platform.operate_process_instances
      SET observation = CASE WHEN observation = 'closed' THEN 'closed' ELSE $2 END
      WHERE process_instance_id = $1
    `,
    values: [text(current.instance.processInstanceId), nextObservation],
  });
  if (changedRegistration.rowCount !== 1) {
    throw new PostgresqlIncidentSnapshotStoredValueError();
  }
  const settled = await session.query({
    text: `
      UPDATE bpmn_platform.operate_incident_snapshot_generation_items
      SET state = $6,
          observed_at = CASE WHEN $3 THEN clock_timestamp() ELSE NULL END,
          work_action_head = CASE WHEN $3 THEN $10::bigint END,
          operate_action_head = CASE WHEN $3 THEN $11::bigint END,
          expected_observation = $4,
          unsupported_incidents_json = $5,
          held_steps_json = $8,
          untaken_steps_json = $9,
          unread_cause = $7,
          unread_since_at = CASE WHEN $7::text IS NULL THEN NULL ELSE COALESCE(unread_since_at, clock_timestamp()) END
      WHERE generation = $1 AND population_ordinal = $2 AND state IN ('pending', 'unread')
    `,
    values: [
      prepared.generation,
      prepared.populationOrdinal,
      productObservationContributed,
      nextObservation,
      JSON.stringify(unsupportedIncidents),
      unreadable ? "unread" : "succeeded",
      unreadable ? UnreadCause.Unreadable : null,
      JSON.stringify(heldSteps),
      untakenSteps === null ? null : JSON.stringify(untakenSteps),
      prepared.actionHeads.work,
      prepared.actionHeads.operate,
    ],
  });
  if (settled.rowCount !== 1) throw new PostgresqlIncidentSnapshotStoredValueError();
  if (counted) return;
  const changedCount = await session.query({
    text: `
      UPDATE bpmn_platform.operate_incident_snapshot_generations
      SET succeeded_count = succeeded_count + 1
      WHERE generation = $1 AND state = 'building'
    `,
    values: [prepared.generation],
  });
  if (changedCount.rowCount !== 1) throw new PostgresqlIncidentSnapshotStoredValueError();
  await completeIncidentSnapshotGenerationIfReady(session, prepared.generation);
}

/** Whether the item needs no further question in its generation: it was read, or the engine's answer was unreadable. */
function isAnswered(row: PostgresqlRow): boolean {
  return row.item_state === "succeeded" || (row.item_state === "unread" && row.item_observed_at !== null);
}

function normalizeIncidents(
  incidents: readonly PublicIncident[],
  registration: OperateProcessRegistration,
  ceiling: number,
): readonly PublicIncident[] {
  if (incidents.length > ceiling) throw new PostgresqlIncidentSnapshotStoredValueError();
  const seen = new Set<string>();
  return incidents.map((value) => {
    const incident = decodePublicIncident(value);
    if (!sameJson(incident.hostingInstance, registration.instance)) {
      throw new PostgresqlIncidentSnapshotStoredValueError();
    }
    const key = JSON.stringify(incident.incident.id);
    if (seen.has(key)) throw new PostgresqlIncidentSnapshotStoredValueError();
    seen.add(key);
    return incident;
  });
}

function decodeExpectedRegistration(row: PostgresqlRow): OperateProcessRegistration {
  return decodePostgresqlOperateRegistration({
    ordinal: row.expected_ordinal,
    process_instance_id: row.item_process_instance_id,
    process_id: row.expected_process_id,
    definition_version: row.expected_definition_version,
    source_sha256: row.expected_source_sha256,
    public_identity_json: row.expected_public_identity_json,
    process_locator: row.expected_process_locator,
    observation: row.expected_observation,
  });
}

function validateGenerationCounts(row: PostgresqlRow, ordinal: number): void {
  const target = safeCount(row.target_population_head);
  const materialized = safeCount(row.materialized_through);
  const succeeded = safeCount(row.succeeded_count);
  if (ordinal > target || ordinal > materialized || succeeded >= target) {
    throw new PostgresqlIncidentSnapshotStoredValueError();
  }
}

function numeric(value: unknown): number {
  if (typeof value === "number") return value;
  if (typeof value === "bigint") return Number(value);
  if (typeof value === "string" && /^[0-9]+$/u.test(value)) return Number(value);
  throw new PostgresqlIncidentSnapshotStoredValueError();
}

function safeCount(value: unknown): number {
  const decoded = numeric(value);
  if (!Number.isSafeInteger(decoded) || decoded < 0) {
    throw new PostgresqlIncidentSnapshotStoredValueError();
  }
  return decoded;
}

function positive(value: unknown): number {
  const decoded = safeCount(value);
  if (decoded < 1) throw new PostgresqlIncidentSnapshotStoredValueError();
  return decoded;
}

function nullablePositive(value: unknown): number | null {
  if (value === null || value === undefined) return null;
  return positive(value);
}

function decodeByteText(value: unknown): string {
  if (!(value instanceof Uint8Array) || value.byteLength === 0) {
    throw new PostgresqlIncidentSnapshotStoredValueError();
  }
  return decodeExactText(value);
}

function text(value: string): Buffer {
  return encodePostgresqlByteText(value);
}

function requireCeiling(value: number): void {
  if (!Number.isSafeInteger(value) || value < 1) {
    throw new TypeError("incident snapshot ceiling must be a positive safe integer");
  }
}
