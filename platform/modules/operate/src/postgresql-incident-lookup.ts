import { decodePublicHeldStepId } from "@bpmn-lean/platform-contracts";
import type { PublicIncident } from "@bpmn-lean/platform-contracts";
import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { laterActionsSql } from "@bpmn-lean/platform-recovery-runtime";

import { IncidentSnapshotUnavailableError } from "./incident-contracts.js";
import type { OperateProcessRegistration } from "./incident-contracts.js";
import { namedInstanceId, subjectIn } from "./incident-subjects.js";
import type { PublishedInteraction, PublishedSubject } from "./incident-subjects.js";
import { requireIncidentSnapshotMaximumAge } from "./postgresql-incident-snapshot-generation.js";
import { decodeSnapshotIncident, decodeStoredHeldSteps, epochMs } from "./postgresql-incident-snapshot-reader.js";
import type { SnapshotIncidentRow } from "./postgresql-incident-snapshot-reader.js";
import { decodePostgresqlOperateRegistration } from "./postgresql-process-instance-repository.js";
import { encodePostgresqlByteText } from "./process-instance-values.js";

/** `subject` is `null` where the stored incident does not offer the action asked for, and `observedAtEpochMs` where the reading is older than permitted or than an action on the instance. */
export type StoredIncidentSubject = Readonly<{
  registration: OperateProcessRegistration;
  subject: PublishedSubject | null;
  incident: PublicIncident | null;
  observedAtEpochMs: number | null;
}>;

/**
 * Finds what one action is about by its own key in the generation that the list tells, however old that generation is and
 * however many instances are open: the engine judges the command, which names exactly this incident or hold. Before the first
 * generation is complete the list tells the one being built, and whoever sees an entry there can act on it.
 *
 * The hosting instance is the first column of the key. Where the action names a called instance, which has no registration,
 * only the stored entry tells which one hosts it, and the one generation is searched for it.
 */
export class PostgresqlIncidentLookup {
  readonly #runtime: PostgresqlRuntime;
  readonly #maxAgeMs: number;

  constructor({ runtime, maxAgeMs }: Readonly<{ runtime: PostgresqlRuntime; maxAgeMs: number }>) {
    requireIncidentSnapshotMaximumAge(maxAgeMs);
    this.#runtime = runtime;
    this.#maxAgeMs = maxAgeMs;
  }

  /** The stored entry, `null` where there is none, which alone does not say that the engine has none. */
  async find(interaction: PublishedInteraction): Promise<StoredIncidentSubject | null> {
    const { rows } = await this.#runtime.query<StoredEntryRow>({
      text: storedEntrySql(entriesOf(interaction)),
      values: [this.#maxAgeMs, ...keyValues(interaction), encodePostgresqlByteText(namedInstanceId(interaction))],
    });
    try {
      const [row, ...others] = rows;
      if (row === undefined) return null;
      if (others.length > 0) throw new TypeError("two instances host an entry of one identity");
      const registration = decodePostgresqlOperateRegistration(row);
      const incident = row.incident_json === null ? null : decodeSnapshotIncident(row, registration.instance);
      const subject = subjectIn({
        incidents: incident === null ? [] : [{ incident: incident.incident, interactions: incident.availableInteractions }],
        heldSteps: row.held_steps_json === null ? [] : decodeStoredHeldSteps(row.held_steps_json),
      }, interaction);
      return { registration, subject, incident, observedAtEpochMs: row.fresh === true ? epochMs(row.observed_at) : null };
    } catch (error: unknown) {
      throw new IncidentSnapshotUnavailableError(error);
    }
  }

  /**
   * Whether the newest complete generation proves that no open instance has the entry: it is within the permitted age, holds
   * a reading of every instance that is open now, none of them has it, and no registration is lost, except such as
   * somebody has dealt with. One statement, so that no newer generation can bring the entry between the two questions. It
   * looks at every open instance, so only an absent entry of an unregistered instance is worth it.
   */
  async isKnownAbsent(interaction: PublishedInteraction): Promise<boolean> {
    const { rows } = await this.#runtime.query({
      text: knownAbsentSql(entriesOf(interaction)),
      values: [this.#maxAgeMs, ...keyValues(interaction)],
    });
    return rows[0]?.known_absent === true;
  }
}

/** Where the entries of one kind are stored, which of them the values from `$2` on name, and the value of the instance named. */
type StoredEntries = Readonly<{ table: string; named: string; instance: string; columns: string }>;

const incidentEntries: StoredEntries = {
  table: "bpmn_platform.operate_incident_snapshot_incidents",
  named: `entry.incident_process_instance_id = $2
        AND entry.incident_element_id = $3
        AND entry.incident_activation = $4
        AND entry.incident_generation = $5`,
  instance: "$6",
  columns: `entry.incident_process_instance_id,
      entry.incident_element_id,
      entry.incident_activation,
      entry.incident_generation,
      entry.incident_json,
      NULL::text AS held_steps_json`,
};

/** A hold stands in the stored text of its instance's holds, which is canonical JSON, so its identity is one exact part of it. */
const heldStepEntries: StoredEntries = {
  table: "bpmn_platform.operate_incident_snapshot_generation_items",
  named: "strpos(entry.held_steps_json, $2) > 0",
  instance: "$3",
  columns: `NULL::bytea AS incident_process_instance_id,
      NULL::bytea AS incident_element_id,
      NULL::bigint AS incident_activation,
      NULL::bigint AS incident_generation,
      NULL::text AS incident_json,
      entry.held_steps_json`,
};

function entriesOf({ kind }: PublishedInteraction): StoredEntries {
  return kind === "releaseHeldStep" ? heldStepEntries : incidentEntries;
}

function keyValues(interaction: PublishedInteraction): readonly unknown[] {
  if (interaction.kind === "releaseHeldStep") return [JSON.stringify(decodePublicHeldStepId(interaction.heldStepId))];
  const { effectId, generation } = interaction.incidentId;
  return [encodePostgresqlByteText(effectId.processInstanceId), encodePostgresqlByteText(effectId.elementId), effectId.activation, generation];
}

const storedEntrySql = ({ table, named, instance, columns }: StoredEntries) => `
  WITH matching AS MATERIALIZED (
    SELECT entry.generation, entry.process_instance_id AS hosting_id,
      ${columns}
    FROM bpmn_platform.operate_incident_snapshot_control AS control
    JOIN ${table} AS entry
      ON entry.generation = COALESCE(control.completed_generation, control.building_generation)
        AND entry.process_instance_id = ${instance}
        AND ${named}
    WHERE control.singleton = true
    UNION ALL
    SELECT entry.generation, entry.process_instance_id,
      ${columns}
    FROM bpmn_platform.operate_incident_snapshot_control AS control
    JOIN ${table} AS entry
      ON entry.generation = COALESCE(control.completed_generation, control.building_generation)
        AND entry.process_instance_id <> ${instance}
        AND ${named}
    WHERE control.singleton = true
      AND NOT EXISTS (SELECT 1 FROM bpmn_platform.operate_process_instances AS own WHERE own.process_instance_id = ${instance})
    LIMIT 2
  )
  SELECT
    process.ordinal,
    process.process_instance_id,
    process.process_id,
    process.definition_version,
    process.source_sha256,
    process.public_identity_json,
    process.process_locator,
    process.observation,
    item.observed_at,
    clock_timestamp() - item.observed_at <= ($1::bigint * interval '1 millisecond') AND NOT EXISTS (
      SELECT 1 FROM (${laterActionsSql(heldStepEntries.table, "matching.generation")}) AS later WHERE later.process_instance_id = matching.hosting_id
    ) AS fresh,
    matching.incident_process_instance_id,
    matching.incident_element_id,
    matching.incident_activation,
    matching.incident_generation,
    matching.incident_json,
    matching.held_steps_json
  FROM matching
  JOIN bpmn_platform.operate_incident_snapshot_generation_items AS item
    ON item.generation = matching.generation AND item.process_instance_id = matching.hosting_id
  LEFT JOIN bpmn_platform.operate_process_instances AS process
    ON process.process_instance_id = matching.hosting_id
`;

const knownAbsentSql = ({ table, named }: StoredEntries) => `
  SELECT
    generation.state = 'completed'
    AND generation.completed_at <= clock.observed_now
    AND CASE
      WHEN generation.observed_after_at IS NOT NULL THEN
        generation.observed_after_at <= clock.observed_now
        AND clock.observed_now - generation.observed_after_at <= ($1::bigint * interval '1 millisecond')
      -- A generation that asked for nobody holds ended instances only, which stay ended; one that came since has no item.
      ELSE true
    END
    -- An instance whose registration is gone may have it.
    AND (SELECT operate_records FROM bpmn_platform.lost_instance_records) = 0
    AND NOT EXISTS (
      SELECT 1
      FROM bpmn_platform.operate_process_instances AS process
      LEFT JOIN bpmn_platform.operate_incident_snapshot_generation_items AS item
        ON item.generation = generation.generation
          AND item.process_instance_id = process.process_instance_id
      WHERE process.observation IN ('active', 'indeterminate')
        AND item.state IS DISTINCT FROM 'succeeded'
    )
    AND NOT EXISTS (
      SELECT 1
      FROM ${table} AS entry
      WHERE entry.generation = generation.generation
        AND ${named}
    ) AS known_absent
  FROM (SELECT clock_timestamp() AS observed_now) AS clock
  CROSS JOIN bpmn_platform.operate_incident_snapshot_control AS control
  JOIN bpmn_platform.operate_incident_snapshot_generations AS generation
    ON generation.generation = control.completed_generation
  WHERE control.singleton = true
`;

type StoredEntryRow = SnapshotIncidentRow & Readonly<{ held_steps_json: unknown; observed_at: unknown; fresh: unknown }>;
