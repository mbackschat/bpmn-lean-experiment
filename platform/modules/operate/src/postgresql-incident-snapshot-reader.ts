import {
  comparePublicIncidents,
  decodeHeldSteps,
  decodePublicIncident,
  decodePublicIncidentSnapshot,
  decodeUnreadCause,
  decodeUnsupportedEntries,
  decodeUnsupportedIncident,
  decodeUntakenStepsReading,
  publicHeldSteps,
  publicUnreadInstances,
  publicUnsupportedEntries,
  publicUntakenSteps,
  UnreadCause,
} from "@bpmn-lean/platform-contracts";
import type {
  HeldStep,
  ListCeiling,
  ProjectionRead,
  PublicHeldStep,
  PublicIncident,
  PublicIncidentSnapshot,
  PublicUnreadInstance,
  PublicUnsupportedIncident,
  UnsupportedIncident,
  UntakenStepsReading,
} from "@bpmn-lean/platform-contracts";
import type {
  PostgresqlRow,
  PostgresqlRuntime,
} from "@bpmn-lean/platform-postgresql-runtime";
import { decodeExactText } from "@bpmn-lean/platform-postgresql-runtime/exact-text";

import { IncidentSnapshotUnavailableError } from "./incident-contracts.js";
import { sameJson } from "./incident-values.js";
import {
  requireIncidentSnapshotMaximumAge,
} from "./postgresql-incident-snapshot-generation.js";
import {
  decodePostgresqlOperateRegistration,
} from "./postgresql-process-instance-repository.js";

export type PostgresqlIncidentSnapshotReaderOptions = Readonly<{
  runtime: PostgresqlRuntime;
  maxAgeMs: number;
  maxProcesses: number;
  maxIncidentsPerProcess: number;
  maxIncidents: number;
}>;

/**
 * Reads and proves one complete incident generation from exactly one SQL statement. A generation is complete when every
 * item is settled; one that settled as unread is delivered as missing and never as an instance without incidents.
 *
 * What is open, and so what is delivered and what the ceilings count, is decided by the registrations as this statement
 * sees them, not as the generation found them: an instance that ended since is neither delivered nor counted. The reverse
 * cannot happen, because closed is final, so an open registration whose item says closed is damage, and so is one without
 * an item that was there when the generation took its target. Every registration is counted and every open one looked up,
 * so none is left out unnoticed: one that came after the target is delivered as not read yet and counts toward the ceiling.
 */
export class PostgresqlIncidentSnapshotReader {
  readonly #options: PostgresqlIncidentSnapshotReaderOptions;

  constructor(options: PostgresqlIncidentSnapshotReaderOptions) {
    requireIncidentSnapshotMaximumAge(options.maxAgeMs);
    requirePositive(options.maxProcesses, "incident snapshot Process ceiling");
    requirePositive(options.maxIncidentsPerProcess, "incident snapshot per-Process ceiling");
    requirePositive(options.maxIncidents, "incident snapshot total ceiling");
    this.#options = options;
  }

  async read(): Promise<ProjectionRead<PublicIncidentSnapshot>> {
    const result = await this.#options.runtime.query<SnapshotReadRow>({
      text: incidentSnapshotReadSql,
      values: [
        this.#options.maxAgeMs,
        this.#options.maxProcesses,
        this.#options.maxIncidents,
      ],
    });
    try {
      return decodeRead(result.rows, this.#options);
    } catch (error: unknown) {
      throw error instanceof IncidentSnapshotUnavailableError ? error : new IncidentSnapshotUnavailableError(error);
    }
  }
}

const incidentSnapshotReadSql = `
  WITH statement_clock AS MATERIALIZED (
    SELECT
      captured.observed_now,
      floor(extract(epoch FROM captured.observed_now) * 1000)::bigint AS now_epoch_ms
    FROM (SELECT clock_timestamp() AS observed_now) AS captured
  ),
  open_items AS MATERIALIZED (
    SELECT item.population_ordinal, item.process_instance_id
    FROM bpmn_platform.operate_incident_snapshot_control AS control
    JOIN bpmn_platform.operate_incident_snapshot_generation_items AS item
      ON item.generation = control.completed_generation
    LEFT JOIN bpmn_platform.operate_process_instances AS process
      ON process.process_instance_id = item.process_instance_id
    WHERE control.singleton = true
      AND process.observation IS DISTINCT FROM 'closed'
  ),
  not_read_yet AS MATERIALIZED (
    SELECT process.population_ordinal, process.process_instance_id
    FROM bpmn_platform.operate_incident_snapshot_control AS control
    JOIN bpmn_platform.operate_incident_snapshot_generations AS generation
      ON generation.generation = control.completed_generation
    JOIN bpmn_platform.operate_process_instances AS process
      ON process.population_ordinal > generation.target_population_head
    WHERE control.singleton = true
      AND process.observation <> 'closed'
  ),
  context AS MATERIALIZED (
    SELECT
      clock.observed_now,
      clock.now_epoch_ms,
      control.population_head,
      control.completed_generation,
      generation.target_population_head,
      generation.materialized_through,
      generation.succeeded_count,
      generation.closed_count,
      generation.state AS generation_state,
      generation.completed_at,
      generation.observed_after_at,
      (SELECT count(*) FROM bpmn_platform.operate_incident_snapshot_generation_items AS counted
        WHERE counted.generation = generation.generation) AS item_count,
      (SELECT count(*) FROM open_items) AS open_item_count,
      (SELECT count(*) FROM not_read_yet) AS not_read_yet_count,
      (SELECT count(*) FROM bpmn_platform.operate_process_instances) AS registration_count,
      (SELECT count(*) FROM bpmn_platform.operate_process_instances AS process
        WHERE process.observation IN ('active', 'indeterminate')) AS open_registration_count,
      (SELECT count(*) FROM bpmn_platform.operate_process_instances AS process
        WHERE process.observation IN ('active', 'indeterminate')
          AND process.population_ordinal <= generation.target_population_head AND NOT EXISTS (
          SELECT 1 FROM bpmn_platform.operate_incident_snapshot_generation_items AS covering
          WHERE covering.generation = generation.generation
            AND covering.population_ordinal = process.population_ordinal
            AND covering.process_instance_id = process.process_instance_id
        )) AS uncovered_count,
      (SELECT count(*) FROM bpmn_platform.operate_incident_snapshot_generation_items AS counted
        WHERE counted.generation = generation.generation
          AND counted.expected_observation = 'closed'
          AND (counted.unsupported_incidents_json <> '[]' OR counted.held_steps_json <> '[]'
            OR counted.untaken_steps_json IS NOT NULL))
        + (SELECT count(*) FROM bpmn_platform.operate_incident_snapshot_incidents AS counted
          JOIN bpmn_platform.operate_incident_snapshot_generation_items AS emptied
            ON emptied.generation = counted.generation
              AND emptied.process_instance_id = counted.process_instance_id
          WHERE counted.generation = generation.generation
            AND emptied.expected_observation = 'closed') AS closed_content_count,
      (SELECT count(*) FROM bpmn_platform.operate_incident_snapshot_generation_items AS counted
        WHERE counted.generation = generation.generation AND counted.state IN ('succeeded', 'unread'))
        AS actual_settled_count,
      (SELECT count(*) FROM bpmn_platform.operate_incident_snapshot_incidents AS counted
        JOIN open_items ON open_items.process_instance_id = counted.process_instance_id
        WHERE counted.generation = generation.generation) AS incident_count,
      (SELECT min(counted.observed_at)
        FROM bpmn_platform.operate_incident_snapshot_generation_items AS counted
        WHERE counted.generation = generation.generation AND counted.observed_at IS NOT NULL)
        AS actual_observed_after_at,
      (
        control.singleton = true
        AND control.completed_generation IS NOT NULL
        AND generation.state = 'completed'
        AND generation.completed_at <= clock.observed_now
        AND generation.target_population_head <= control.population_head
        AND generation.materialized_through = generation.target_population_head
        AND generation.succeeded_count = generation.target_population_head
        AND (SELECT count(*) FROM bpmn_platform.operate_incident_snapshot_generation_items AS counted
          WHERE counted.generation = generation.generation) + generation.closed_count = generation.target_population_head
        AND (SELECT count(*) FROM bpmn_platform.operate_incident_snapshot_generation_items AS counted
          WHERE counted.generation = generation.generation
            AND counted.state IN ('succeeded', 'unread')) + generation.closed_count = generation.target_population_head
        AND generation.observed_after_at IS NOT DISTINCT FROM (
          SELECT min(counted.observed_at)
          FROM bpmn_platform.operate_incident_snapshot_generation_items AS counted
          WHERE counted.generation = generation.generation AND counted.observed_at IS NOT NULL
        )
        AND CASE
          WHEN generation.observed_after_at IS NOT NULL THEN
            generation.observed_after_at <= clock.observed_now
            AND clock.observed_now - generation.observed_after_at <= ($1::bigint * interval '1 millisecond')
          -- A generation that asked for nobody holds ended instances only, which stay ended: only what came since makes it older.
          WHEN generation.target_population_head < control.population_head THEN
            clock.observed_now - generation.completed_at <= ($1::bigint * interval '1 millisecond')
          ELSE true
        END
      ) AS sound,
      EXISTS (
        SELECT 1 FROM bpmn_platform.operate_incident_snapshot_generation_items AS answered
        WHERE answered.observed_at <= clock.observed_now
          AND clock.observed_now - answered.observed_at <= ($1::bigint * interval '1 millisecond')
      ) AS engine_answers
    FROM statement_clock AS clock
    LEFT JOIN bpmn_platform.operate_incident_snapshot_control AS control
      ON control.singleton = true
    LEFT JOIN bpmn_platform.operate_incident_snapshot_generations AS generation
      ON generation.generation = control.completed_generation
  ),
  judged AS MATERIALIZED (
    SELECT context.*, (context.sound AND context.open_item_count + context.not_read_yet_count <= $2 AND context.incident_count <= $3) AS valid
    FROM context
  ),
  told AS MATERIALIZED (
    SELECT population_ordinal, process_instance_id, false AS not_read_yet FROM open_items
    UNION ALL
    SELECT population_ordinal, process_instance_id, true FROM not_read_yet
  )
  SELECT
    judged.*,
    told.not_read_yet,
    item.population_ordinal AS item_population_ordinal,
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
    item.unsupported_incidents_json,
    item.held_steps_json,
    item.untaken_steps_json,
    item.unread_cause,
    item.unread_since_at,
    process.ordinal,
    process.process_instance_id,
    process.process_id,
    process.definition_version,
    process.source_sha256,
    process.public_identity_json,
    process.process_locator,
    process.observation,
    process.population_ordinal AS current_population_ordinal,
    image.incident_process_instance_id,
    image.incident_element_id,
    image.incident_activation,
    image.incident_generation,
    image.incident_json
  FROM judged
  LEFT JOIN told
    ON judged.valid
  LEFT JOIN bpmn_platform.operate_incident_snapshot_generation_items AS item
    ON item.generation = judged.completed_generation
      AND item.population_ordinal = told.population_ordinal
  LEFT JOIN bpmn_platform.operate_process_instances AS process
    ON process.process_instance_id = told.process_instance_id
  LEFT JOIN bpmn_platform.operate_incident_snapshot_incidents AS image
    ON image.generation = judged.completed_generation
      AND image.process_instance_id = item.process_instance_id
  ORDER BY
    told.population_ordinal ASC,
    image.incident_process_instance_id ASC,
    image.incident_element_id ASC,
    image.incident_activation ASC,
    image.incident_generation ASC
`;

function decodeRead(
  rows: readonly SnapshotReadRow[],
  options: PostgresqlIncidentSnapshotReaderOptions,
): ProjectionRead<PublicIncidentSnapshot> {
  const first = rows[0];
  // The statement itself found no complete, fresh generation. That is an ordinary state, not a failure to report.
  if (first === undefined) throw new IncidentSnapshotUnavailableError();
  if (first.valid !== true) throw new IncidentSnapshotUnavailableError(undefined, exceededCeiling(first, options));
  const nowEpochMs = safeCount(first.now_epoch_ms);
  const populationHead = safeCount(first.population_head);
  const target = safeCount(first.target_population_head);
  const generation = positive(first.completed_generation);
  const incidentCount = safeCount(first.incident_count);
  // Instances already closed when the generation came to them have no item, only their number.
  const closedCount = safeCount(first.closed_count);
  if (first.generation_state !== "completed" ||
      target > populationHead ||
      safeCount(first.materialized_through) !== target ||
      safeCount(first.succeeded_count) !== target ||
      safeCount(first.item_count) + closedCount !== target ||
      safeCount(first.actual_settled_count) + closedCount !== target ||
      safeCount(first.registration_count) !== populationHead ||
      safeCount(first.uncovered_count) !== 0 ||
      incidentCount > options.maxIncidents) {
    throw new TypeError("snapshot generation is incomplete");
  }
  const observedAfterEpochMs = first.actual_observed_after_at !== null
    ? epochMs(first.actual_observed_after_at)
    : target < populationHead ? epochMs(first.completed_at) : nowEpochMs;
  if (observedAfterEpochMs > nowEpochMs ||
      nowEpochMs - observedAfterEpochMs > options.maxAgeMs) {
    throw new TypeError("snapshot freshness expired");
  }
  if (safeCount(first.closed_content_count) !== 0) {
    throw new TypeError("snapshot holds content of a closed registration");
  }
  // A registration closed by now contributes no incident and is not read: the read costs what is open, not what ever ran.
  const openItems = safeCount(first.open_item_count);
  const notReadYet = safeCount(first.not_read_yet_count);
  if (openItems + notReadYet === 0) {
    if (rows.length !== 1 || first.item_population_ordinal !== null || incidentCount !== 0) {
      throw new TypeError("snapshot without open items contains retained rows");
    }
    return {
      value: { incidents: [] },
      freshness: { observedAfterEpochMs, maxAgeMs: options.maxAgeMs },
    };
  }

  const registrations = new Map<number, string>();
  const processCounts = new Map<number, number>();
  const countOfProcess = (ordinal: number, added: number) => {
    const count = (processCounts.get(ordinal) ?? 0) + added;
    if (count > options.maxIncidentsPerProcess) throw new TypeError("snapshot per-Process ceiling exceeded");
    processCounts.set(ordinal, count);
  };
  const incidentKeys = new Set<string>();
  const incidents: PublicIncident[] = [];
  const unsupported: PublicUnsupportedIncident[] = [];
  const held: PublicHeldStep[] = [];
  const readings: { hostingInstance: PublicUnreadInstance["hostingInstance"]; reading: UntakenStepsReading | null }[] = [];
  const unread: PublicUnreadInstance[] = [];
  for (const row of rows) {
    if (row.not_read_yet === true) {
      const current = decodePostgresqlOperateRegistration(row);
      const ordinal = positive(row.current_population_ordinal);
      if (row.item_state !== null || ordinal <= target || ordinal > populationHead || registrations.has(ordinal) || current.observation === "closed") {
        throw new TypeError("a registration that is not read yet contradicts the snapshot");
      }
      registrations.set(ordinal, JSON.stringify(current));
      unread.push({ hostingInstance: current.instance, cause: UnreadCause.NotReadYet, sinceEpochMs: observedAfterEpochMs });
      continue;
    }
    if (positive(row.completed_generation) !== generation || (row.item_state !== "succeeded" && row.item_state !== "unread")) {
      throw new TypeError("snapshot row generation drifted");
    }
    const ordinal = positive(row.item_population_ordinal);
    const expected = decodeExpectedRegistration(row);
    const current = decodePostgresqlOperateRegistration(row);
    if (positive(row.current_population_ordinal) !== ordinal ||
        !sameJson(expected.instance, current.instance) ||
        expected.locator !== current.locator ||
        expected.observation !== current.observation) {
      throw new TypeError("snapshot registration drifted");
    }
    if (row.item_observed_at !== null && epochMs(row.item_observed_at) > nowEpochMs) {
      throw new TypeError("snapshot item timestamp is in the future");
    }
    if (row.item_state === "unread") {
      if (row.incident_json !== null || registrations.has(ordinal)) throw new TypeError("unread snapshot item holds an incident");
      registrations.set(ordinal, JSON.stringify(current));
      unread.push(decodeUnread(row, current.instance, nowEpochMs));
      continue;
    }
    if (row.item_observed_at === null) {
      throw new TypeError("nonterminal snapshot item lacks a Product 1 observation");
    }
    const registrationKey = JSON.stringify(current);
    const prior = registrations.get(ordinal);
    if (prior !== undefined && prior !== registrationKey) {
      throw new TypeError("registration changed within snapshot");
    }
    if (prior === undefined) {
      const notices = decodeStoredUnsupportedIncidents(row.unsupported_incidents_json);
      const heldSteps = decodeStoredHeldSteps(row.held_steps_json);
      countOfProcess(ordinal, notices.length + heldSteps.length);
      for (const entry of notices) unsupported.push({ hostingInstance: current.instance, entry });
      for (const heldStep of heldSteps) held.push({ hostingInstance: current.instance, heldStep });
      readings.push({ hostingInstance: current.instance, reading: decodeStoredUntakenSteps(row.untaken_steps_json) });
    }
    registrations.set(ordinal, registrationKey);

    if (row.incident_json === null) continue;
    const incident = decodeSnapshotIncident(row, current.instance);
    const key = JSON.stringify(incident.incident.id);
    if (incidentKeys.has(key)) throw new TypeError("snapshot incident identity duplicated");
    incidentKeys.add(key);
    countOfProcess(ordinal, 1);
    incidents.push(incident);
  }
  if (registrations.size !== openItems + notReadYet || incidentKeys.size !== incidentCount) {
    throw new TypeError("snapshot coverage is incomplete");
  }
  if (incidents.length + unsupported.length + held.length > options.maxIncidents) {
    throw new IncidentSnapshotUnavailableError(undefined, { counted: "entries", limit: options.maxIncidents });
  }
  incidents.sort(comparePublicIncidents);
  const unsupportedIncidents = publicUnsupportedEntries(unsupported);
  const heldSteps = publicHeldSteps(held);
  const untakenSteps = publicUntakenSteps(readings);
  const missing = publicUnreadInstances(unread);
  const value = decodePublicIncidentSnapshot({
    incidents,
    ...(unsupportedIncidents === null ? {} : { unsupportedIncidents }),
    ...(heldSteps === null ? {} : { heldSteps }),
    ...(untakenSteps === null ? {} : { untakenSteps }),
    ...(missing === null ? {} : { unread: missing }),
  });
  return {
    value: structuredClone(value),
    freshness: { observedAfterEpochMs, maxAgeMs: options.maxAgeMs },
  };
}

/** The columns of one stored incident. */
export type SnapshotIncidentRow = PostgresqlRow & Readonly<{
  incident_process_instance_id: unknown;
  incident_element_id: unknown;
  incident_activation: unknown;
  incident_generation: unknown;
  incident_json: unknown;
}>;

/** Decodes one stored incident of `hostingInstance`, and refuses columns that contradict each other. */
export function decodeSnapshotIncident(row: SnapshotIncidentRow, hostingInstance: PublicIncident["hostingInstance"]): PublicIncident {
  const encoded = requireString(row.incident_json);
  const incident = decodePublicIncident(JSON.parse(encoded));
  const { effectId, generation } = incident.incident.id;
  if (JSON.stringify(incident) !== encoded ||
      !sameJson(incident.hostingInstance, hostingInstance) ||
      decodeByteText(row.incident_process_instance_id) !== effectId.processInstanceId ||
      decodeByteText(row.incident_element_id) !== effectId.elementId ||
      positive(row.incident_activation) !== effectId.activation ||
      positive(row.incident_generation) !== generation) {
    throw new TypeError("snapshot incident redundant values drifted");
  }
  return incident;
}

/**
 * The ceiling that keeps the list back, `null` where something else may. Too many open instances do so whatever the
 * generation is like: it is often too old just because there are so many. But while the engine answers nobody, no one
 * learns how many have ended, so that is not told as the limit. Only a sound generation tells how many entries there are.
 */
function exceededCeiling(row: SnapshotReadRow, options: PostgresqlIncidentSnapshotReaderOptions): ListCeiling | null {
  if (row.engine_answers === true && safeCount(row.open_registration_count) > options.maxProcesses) {
    return { counted: "openInstances", limit: options.maxProcesses };
  }
  return row.sound === true && safeCount(row.incident_count) > options.maxIncidents
    ? { counted: "entries", limit: options.maxIncidents }
    : null;
}

function decodeUnread(
  row: SnapshotReadRow,
  hostingInstance: PublicUnreadInstance["hostingInstance"],
  nowEpochMs: number,
): PublicUnreadInstance {
  const cause = decodeUnreadCause(row.unread_cause, "stored unread cause");
  const sinceEpochMs = epochMs(row.unread_since_at);
  if (sinceEpochMs > nowEpochMs || row.unsupported_incidents_json !== "[]" || row.held_steps_json !== "[]" ||
      row.untaken_steps_json !== null ||
      (row.item_observed_at !== null && cause !== UnreadCause.Unreadable)) {
    throw new TypeError("unread snapshot item contradicts itself");
  }
  return { hostingInstance, cause, sinceEpochMs };
}

function decodeStoredUnsupportedIncidents(encoded: unknown): readonly UnsupportedIncident[] {
  const text = requireString(encoded);
  const decoded = decodeUnsupportedEntries(JSON.parse(text), "stored incident notices", decodeUnsupportedIncident);
  if (JSON.stringify(decoded) !== text) throw new TypeError("stored incident notices are not exact canonical JSON");
  return decoded;
}

export function decodeStoredHeldSteps(encoded: unknown): readonly HeldStep[] {
  const text = requireString(encoded);
  const decoded = decodeHeldSteps(JSON.parse(text), "stored held steps");
  if (JSON.stringify(decoded) !== text) throw new TypeError("stored held steps are not exact canonical JSON");
  return decoded;
}

/** `null` for an item stored before migration 0030, whose observation did not ask for these steps. */
function decodeStoredUntakenSteps(encoded: unknown): UntakenStepsReading | null {
  if (encoded === null) return null;
  const text = requireString(encoded);
  const decoded = decodeUntakenStepsReading(JSON.parse(text), "stored untaken steps");
  if (JSON.stringify(decoded) !== text) throw new TypeError("stored untaken steps are not exact canonical JSON");
  return decoded;
}

function decodeExpectedRegistration(row: SnapshotReadRow) {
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

function numeric(value: unknown): number {
  if (typeof value === "number") return value;
  if (typeof value === "bigint") return Number(value);
  if (typeof value === "string" && /^[0-9]+$/u.test(value)) return Number(value);
  throw new TypeError("stored incident snapshot number is invalid");
}

function safeCount(value: unknown): number {
  const decoded = numeric(value);
  if (!Number.isSafeInteger(decoded) || decoded < 0) throw new TypeError("unsafe count");
  return decoded;
}

function positive(value: unknown): number {
  const decoded = safeCount(value);
  if (decoded < 1) throw new TypeError("nonpositive count");
  return decoded;
}

export function epochMs(value: unknown): number {
  if (!(value instanceof Date) || !Number.isSafeInteger(value.getTime())) {
    throw new TypeError("stored incident snapshot timestamp is invalid");
  }
  return value.getTime();
}

function decodeByteText(value: unknown): string {
  if (!(value instanceof Uint8Array) || value.byteLength === 0) {
    throw new TypeError("stored incident snapshot byte text is invalid");
  }
  return decodeExactText(value);
}

function requireString(value: unknown): string {
  if (typeof value !== "string" || value.length === 0) throw new TypeError("invalid text");
  return value;
}

function requirePositive(value: number, label: string): void {
  if (!Number.isSafeInteger(value) || value < 1) {
    throw new TypeError(`${label} must be a positive safe integer`);
  }
}

type SnapshotReadRow = SnapshotIncidentRow & Readonly<{
  valid: unknown;
  sound: unknown;
  engine_answers: unknown;
  now_epoch_ms: unknown;
  population_head: unknown;
  completed_generation: unknown;
  generation_state: unknown;
  target_population_head: unknown;
  materialized_through: unknown;
  succeeded_count: unknown;
  closed_count: unknown;
  item_count: unknown;
  registration_count: unknown;
  open_registration_count: unknown;
  uncovered_count: unknown;
  open_item_count: unknown;
  not_read_yet_count: unknown;
  closed_content_count: unknown;
  actual_settled_count: unknown;
  incident_count: unknown;
  actual_observed_after_at: unknown;
  not_read_yet: unknown;
  item_population_ordinal: unknown;
  item_process_instance_id: unknown;
  item_state: unknown;
  item_observed_at: unknown;
  unsupported_incidents_json: unknown;
  held_steps_json: unknown;
  untaken_steps_json: unknown;
  unread_cause: unknown;
  unread_since_at: unknown;
  expected_ordinal: unknown;
  expected_process_id: unknown;
  expected_definition_version: unknown;
  expected_source_sha256: unknown;
  expected_public_identity_json: unknown;
  expected_process_locator: unknown;
  expected_observation: unknown;
  current_population_ordinal: unknown;
}>;
