import { decodePublicHeldStepId } from "@bpmn-lean/platform-contracts";
import type { PublicIncident } from "@bpmn-lean/platform-contracts";
import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { allReadSinceSql, isActedOnSinceSql } from "@bpmn-lean/platform-recovery-runtime";

import { IncidentSnapshotUnavailableError } from "./incident-contracts.js";
import type { OperateProcessRegistration } from "./incident-contracts.js";
import { namedInstanceId, subjectIn } from "./incident-subjects.js";
import type { PublishedInteraction, PublishedSubject } from "./incident-subjects.js";
import { decodeSnapshotIncident, decodeStoredHeldSteps } from "./postgresql-incident-snapshot-reader.js";
import type { SnapshotIncidentRow } from "./postgresql-incident-snapshot-reader.js";
import { decodePostgresqlOperateRegistration } from "./postgresql-process-instance-repository.js";
import { requireProjectionMaximumAge } from "./postgresql-projection-read.js";
import { encodePostgresqlByteText } from "./process-instance-values.js";

/** `subject` is `null` where the stored incident does not offer the action asked for, and `observedAtEpochMs` where the reading is older than permitted or than an action on the instance. */
export type StoredIncidentSubject = Readonly<{
  registration: OperateProcessRegistration;
  subject: PublishedSubject | null;
  incident: PublicIncident | null;
  observedAtEpochMs: number | null;
}>;

/**
 * Finds what one action is about by its own key among the stored entries, however long ago its instance was read and however many
 * instances are open: the engine judges the command, which names exactly this incident or hold.
 *
 * The hosting instance is the first column of the key. Where the action names a called instance, which has no registration,
 * only the stored entry tells which one hosts it, and all of them are searched for it.
 */
export class PostgresqlIncidentLookup {
  readonly #runtime: PostgresqlRuntime;
  readonly #maxAgeMs: number;

  constructor({ runtime, maxAgeMs }: Readonly<{ runtime: PostgresqlRuntime; maxAgeMs: number }>) {
    requireProjectionMaximumAge(maxAgeMs);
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
      return { registration, subject, incident, observedAtEpochMs: row.fresh === true ? Number(row.observed_at_epoch_ms) : null };
    } catch (error: unknown) {
      throw new IncidentSnapshotUnavailableError(error);
    }
  }

  /**
   * Whether the stored readings prove that no open instance has the entry: every instance that is open now was read within the permitted
   * age and since anything was done with it, none of them has it, and no registration is lost, except such as somebody has dealt with.
   * One statement, so that no newer reading can bring the entry between the two questions. It looks at every open instance, so
   * only an absent entry of an unregistered instance is worth it.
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
  table: "bpmn_platform.operate_open_incidents",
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
  table: "bpmn_platform.operate_instance_readings",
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
    SELECT entry.process_instance_id AS hosting_id, ${columns}
    FROM ${table} AS entry
    WHERE entry.process_instance_id = ${instance} AND ${named}
    UNION ALL
    SELECT entry.process_instance_id, ${columns}
    FROM ${table} AS entry
    WHERE entry.process_instance_id <> ${instance} AND ${named}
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
    fresh.fresh_at_epoch_ms AS observed_at_epoch_ms,
    fresh.fresh_at_epoch_ms >= floor(extract(epoch FROM clock_timestamp()) * 1000)::bigint - $1::bigint AND NOT ${isActedOnSinceSql("reading")} AS fresh,
    matching.incident_process_instance_id,
    matching.incident_element_id,
    matching.incident_activation,
    matching.incident_generation,
    matching.incident_json,
    matching.held_steps_json
  FROM matching
  JOIN bpmn_platform.instance_readings AS reading ON reading.process_instance_id = matching.hosting_id
  JOIN bpmn_platform.fresh_readings AS fresh ON fresh.process_instance_id = matching.hosting_id
  LEFT JOIN bpmn_platform.operate_process_instances AS process ON process.process_instance_id = matching.hosting_id
`;

const knownAbsentSql = ({ table, named }: StoredEntries) => `
  SELECT (${allReadSinceSql({ registrations: "bpmn_platform.operate_process_instances", parts: "bpmn_platform.operate_instance_readings", maxAgeMs: "$1" })})
    -- An instance whose registration is gone may have it.
    AND (SELECT operate_records FROM bpmn_platform.lost_instance_records) = 0
    AND NOT EXISTS (SELECT 1 FROM ${table} AS entry WHERE ${named}) AS known_absent
`;

type StoredEntryRow = SnapshotIncidentRow & Readonly<{ held_steps_json: unknown; observed_at_epoch_ms: unknown; fresh: unknown }>;
