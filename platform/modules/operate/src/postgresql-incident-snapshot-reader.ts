import {
  decodeHeldSteps,
  decodePublicIncident,
  decodePublicIncidentSnapshot,
  decodeUnreadCause,
  decodeUnsupportedEntries,
  decodeUnsupportedIncident,
  decodeUntakenStepsReading,
  DiagnosedFailure,
  FailureDiagnosis,
  publicAgedReadings,
  UnreadCause,
} from "@bpmn-lean/platform-contracts";
import type {
  HeldStep,
  ProjectionRead,
  PublicIncident,
  PublicIncidentSnapshot,
  PublicUnreadInstance,
  UnsupportedIncident,
  UntakenStepsReading,
} from "@bpmn-lean/platform-contracts";
import type {
  PostgresqlRow,
  PostgresqlRuntime,
} from "@bpmn-lean/platform-postgresql-runtime";
import { SharedReading } from "@bpmn-lean/platform-postgresql-runtime/shared-reading";
import { decodeExactText } from "@bpmn-lean/platform-postgresql-runtime/exact-text";
import { decodeLaterActions, endsInstance, laterActionsByInstanceSql, laterActionsSql, onlyCompletesTasks } from "@bpmn-lean/platform-recovery-runtime";
import type { LaterAction } from "@bpmn-lean/platform-recovery-runtime";

import { IncidentSnapshotUnavailableError } from "./incident-contracts.js";
import { currentIncidentList, searchedParts } from "./incident-list.js";
import type { IncidentListParts, IncidentSearch, ReadInstance } from "./incident-list.js";
import { incidentAuditHeadSql, incidentKey, incidentsFinishedSinceSql, storedFinishedIncident, storedReleasedStep } from "./postgresql-finished-incidents.js";
import { sameJson } from "./incident-values.js";
import {
  requireIncidentSnapshotMaximumAge,
} from "./postgresql-incident-snapshot-generation.js";
import {
  decodePostgresqlOperateRegistration,
} from "./postgresql-process-instance-repository.js";

export type PostgresqlIncidentSnapshotReaderOptions = Readonly<{
  runtime: PostgresqlRuntime;
  /** The age from which on the list says how old it is. No age takes it away. */
  maxAgeMs: number;
  maxIncidentsPerProcess: number;
  /** How many incidents, and how many held steps, the list shows; the rest are counted. */
  shownEntries: number;
  /** Told once when the stored state of an instance begins to be unreadable, because the list itself goes on. */
  reportUnread(failure: DiagnosedFailure): void;
  /** For how long after it ended one reading serves everybody who looks. Without it each look reads for itself. */
  sharedForMs?: number;
}>;

/**
 * Reads the incidents, held steps and untaken steps from exactly one SQL statement: from the last complete generation, and
 * before there is one from the generation that is being built. Neither the number of instances nor the age of a reading
 * takes the list away.
 *
 * What is open is decided by the registrations as this statement sees them, not as the generation found them: an instance
 * that ended since is not delivered. Every other one is either read or told as missing, never left out unnoticed: one that
 * the generation has not come to as not read yet, and one whose stored rows are damaged as unreadable, whose damage takes
 * no other from the list. Closed is final, so an open registration whose item says closed is such damage. Registrations that
 * are gone are counted, since the population head says how many there were. Only where rows of the generation itself are
 * gone there is no list until the next one is complete.
 *
 * An action that the engine committed after an instance was read makes that reading out of date, as at the open tasks
 * (`PostgresqlWorkSnapshotReader`). What it ended is gone, and the instance is told as well, since it can have more by now.
 *
 * Looks can share a reading, as those at the open tasks do (`PostgresqlWorkSnapshotReader`). Whoever gets one that began
 * earlier gets it without what has ended since, by a statement of its own, so that an instance somebody just released and an
 * incident whose Retry or Cancel the engine just committed are gone from the next look, at whichever server.
 */
export class PostgresqlIncidentSnapshotReader {
  readonly #options: PostgresqlIncidentSnapshotReaderOptions;
  /** The instances whose damage has been reported and lasts, by their place in the population. */
  #reported: ReadonlySet<string> = new Set();
  readonly #shared: SharedReading<DecodedRead> | null;

  constructor(options: PostgresqlIncidentSnapshotReaderOptions) {
    requireIncidentSnapshotMaximumAge(options.maxAgeMs);
    requirePositive(options.maxIncidentsPerProcess, "incident snapshot per-Process ceiling");
    requirePositive(options.shownEntries, "shown entries of the incident list");
    this.#options = options;
    this.#shared = options.sharedForMs === undefined ? null : new SharedReading(async () => await this.#readAll(), options.sharedForMs);
  }

  /** The list, or with `search` its matching incidents and held steps, from the same reading as everybody's. */
  async read(search?: IncidentSearch): Promise<ProjectionRead<PublicIncidentSnapshot>> {
    if (this.#shared === null) return await this.#told(await this.#readAll(), search);
    const { value, isEarlier } = await this.#shared.look();
    if (!isEarlier) return await this.#told(value, search);
    const { rows } = await this.#options.runtime.query<ChangeRow>({ text: changesSql, values: [value.auditHead] });
    return await this.#told(withoutEnded(value, rows) ?? await this.#shared.renew(), search);
  }

  async #told({ parts, readings, freshness }: DecodedRead, search: IncidentSearch | undefined): Promise<ProjectionRead<PublicIncidentSnapshot>> {
    try {
      const list = currentIncidentList(await searchedParts(withLaterActions(parts, readings), search), this.#options.shownEntries);
      return { value: structuredClone(decodePublicIncidentSnapshot(list)), freshness: { ...freshness } };
    } catch (error: unknown) {
      throw new IncidentSnapshotUnavailableError(error);
    }
  }

  async #readAll(): Promise<DecodedRead> {
    const result = await this.#options.runtime.query<SnapshotReadRow>({
      text: incidentSnapshotReadSql,
    });
    try {
      const decoded = decodeRead(result.rows, this.#options);
      for (const [key, failure] of decoded.damaged) if (!this.#reported.has(key)) this.#options.reportUnread(failure);
      this.#reported = new Set(decoded.damaged.keys());
      return decoded;
    } catch (error: unknown) {
      throw error instanceof IncidentSnapshotUnavailableError ? error : new IncidentSnapshotUnavailableError(error);
    }
  }
}

const itemsTable = "bpmn_platform.operate_incident_snapshot_generation_items";
const servedGenerationSql = `(
  SELECT COALESCE(completed_generation, building_generation) FROM bpmn_platform.operate_incident_snapshot_control WHERE singleton = true
)`;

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
      ON item.generation = COALESCE(control.completed_generation, control.building_generation)
    LEFT JOIN bpmn_platform.operate_process_instances AS process
      ON process.process_instance_id = item.process_instance_id
    WHERE control.singleton = true
      AND process.observation IS DISTINCT FROM 'closed'
  ),
  not_read_yet AS MATERIALIZED (
    SELECT process.population_ordinal, process.process_instance_id
    FROM bpmn_platform.operate_incident_snapshot_control AS control
    JOIN bpmn_platform.operate_process_instances AS process
      ON process.observation IN ('active', 'indeterminate')
    WHERE control.singleton = true
      AND NOT EXISTS (
        SELECT 1 FROM bpmn_platform.operate_incident_snapshot_generation_items AS covering
        WHERE covering.generation = COALESCE(control.completed_generation, control.building_generation)
          AND covering.population_ordinal = process.population_ordinal
      )
  ),
  context AS MATERIALIZED (
    SELECT
      clock.now_epoch_ms,
      ${incidentAuditHeadSql} AS audit_head,
      control.population_head,
      generation.generation AS served_generation,
      generation.target_population_head,
      generation.completed_at,
      (SELECT count(*) FROM open_items) AS open_item_count,
      (SELECT count(*) FROM not_read_yet) AS not_read_yet_count,
      (SELECT count(*) FROM bpmn_platform.operate_process_instances) AS registration_count,
      (SELECT operate_records FROM bpmn_platform.lost_instance_records) AS lost_records,
      (SELECT work_records FROM bpmn_platform.lost_instance_records) AS lost_task_records,
      (SELECT count(*) FROM bpmn_platform.operate_incident_snapshot_incidents AS counted
        JOIN open_items ON open_items.process_instance_id = counted.process_instance_id
        WHERE counted.generation = generation.generation) AS incident_count,
      (SELECT min(counted.observed_at)
        FROM bpmn_platform.operate_incident_snapshot_generation_items AS counted
        WHERE counted.generation = generation.generation) AS observed_after_at,
      (SELECT max(counted.observed_at)
        FROM bpmn_platform.operate_incident_snapshot_generation_items AS counted
        WHERE counted.observed_at <= clock.observed_now) AS last_reading_at,
      (
        generation.target_population_head <= control.population_head
        AND (SELECT count(*) FROM bpmn_platform.operate_incident_snapshot_generation_items AS counted
          WHERE counted.generation = generation.generation) + generation.closed_count = generation.materialized_through
        AND (SELECT count(*) FROM bpmn_platform.operate_incident_snapshot_generation_items AS counted
          WHERE counted.generation = generation.generation
            AND counted.state IN ('succeeded', 'unread')) + generation.closed_count = generation.succeeded_count
        AND CASE WHEN control.completed_generation IS NULL
          THEN generation.state = 'building' AND generation.materialized_through <= generation.target_population_head
          ELSE generation.state = 'completed'
            AND generation.materialized_through = generation.target_population_head
            AND generation.succeeded_count = generation.target_population_head
        END
      ) AS sound
    FROM statement_clock AS clock
    LEFT JOIN bpmn_platform.operate_incident_snapshot_control AS control
      ON control.singleton = true
    LEFT JOIN bpmn_platform.operate_incident_snapshot_generations AS generation
      ON generation.generation = COALESCE(control.completed_generation, control.building_generation)
  ),
  told AS MATERIALIZED (
    SELECT population_ordinal, process_instance_id, false AS not_read_yet FROM open_items
    UNION ALL
    SELECT population_ordinal, process_instance_id, true FROM not_read_yet
  )
  SELECT
    context.*,
    told.population_ordinal AS told_population_ordinal,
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
    later.later_actions,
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
  FROM context
  LEFT JOIN told
    ON context.sound
  LEFT JOIN bpmn_platform.operate_incident_snapshot_generation_items AS item
    ON item.generation = context.served_generation
      AND item.population_ordinal = told.population_ordinal
  LEFT JOIN (${laterActionsByInstanceSql(itemsTable, servedGenerationSql)}) AS later
    ON later.process_instance_id = item.process_instance_id
  LEFT JOIN bpmn_platform.operate_process_instances AS process
    ON process.process_instance_id = told.process_instance_id
  LEFT JOIN bpmn_platform.operate_incident_snapshot_incidents AS image
    ON image.generation = context.served_generation
      AND image.process_instance_id = item.process_instance_id
  ORDER BY
    told.population_ordinal ASC,
    image.incident_process_instance_id ASC,
    image.incident_element_id ASC,
    image.incident_activation ASC,
    image.incident_generation ASC
`;

/**
 * The instances of the served generation that have ended, the actions committed since, and what was done with an instance after that
 * was read. There is an empty row where nothing did.
 */
const changesSql = `
  WITH served AS MATERIALIZED (
    SELECT COALESCE(completed_generation, building_generation) AS generation
    FROM bpmn_platform.operate_incident_snapshot_control
    WHERE singleton = true
  )
  SELECT served.generation AS served_generation, changed.*
  FROM served
  LEFT JOIN LATERAL (
    SELECT item.process_instance_id, NULL::text AS event_json, NULL::text AS action_kind, NULL::text AS action_event_json
    FROM bpmn_platform.operate_incident_snapshot_generation_items AS item
    JOIN bpmn_platform.operate_process_instances AS process
      ON process.process_instance_id = item.process_instance_id AND process.observation = 'closed'
    WHERE item.generation = served.generation
    UNION ALL
    SELECT NULL, finished.event_json, NULL, NULL FROM (${incidentsFinishedSinceSql("$1")}) AS finished
    UNION ALL
    SELECT later.process_instance_id, NULL, later.action_kind, later.action_event_json
    FROM (${laterActionsSql(itemsTable, servedGenerationSql)}) AS later
  ) AS changed ON true
`;

type ChangeRow = PostgresqlRow & Readonly<{ served_generation: unknown; process_instance_id: unknown; event_json: unknown; action_kind: unknown; action_event_json: unknown }>;

/** The reading without what `rows` say has ended, or `null` where they are of another generation, so that only a new reading can tell. */
function withoutEnded(earlier: DecodedRead, rows: readonly ChangeRow[]): DecodedRead | null {
  if (String(rows[0]?.served_generation) !== earlier.generation) return null;
  const ended = new Set<string>();
  const later = new Map<string, LaterAction[]>();
  for (const { process_instance_id: id, action_kind: kind, action_event_json: event } of rows) {
    if (id === null) continue;
    const hosting = Buffer.from(id as Uint8Array).toString("utf8");
    if (kind === null) ended.add(hosting);
    else later.set(hosting, [...later.get(hosting) ?? [], { kind: String(kind), event: event === null ? null : String(event) }]);
  }
  const finished = new Set(rows.map(({ event_json: json }) => json === null ? null : storedFinishedIncident(json)).filter((incident) => incident !== null).map(incidentKey));
  const isOpen = ({ hostingInstance }: Pick<ReadInstance, "hostingInstance">) => !ended.has(hostingInstance.processInstanceId);
  const read = earlier.parts.read.filter(isOpen).map((instance) => ({
    ...instance,
    incidents: instance.incidents.filter(({ incident: { id } }) =>
      !finished.has(incidentKey({ hostingProcessInstanceId: instance.hostingInstance.processInstanceId, incidentId: id }))),
  }));
  const readings = new Map([...earlier.readings].map(([id, reading]) => [id, { ...reading, later: later.get(id) ?? [] }]));
  return { ...earlier, readings, parts: { ...earlier.parts, read, unread: earlier.parts.unread.filter(isOpen) } };
}

/** When an instance was read, and what was done with it since. */
type Reading = Readonly<{ readEpochMs: number; later: readonly LaterAction[] }>;

/** The parts with the instances whose reading is out of date, and without what an action ended. What stays of such an instance may be over too. */
function withLaterActions(parts: IncidentListParts, readings: DecodedRead["readings"]): IncidentListParts {
  const outdated: PublicUnreadInstance[] = [];
  const read = parts.read.flatMap((instance): readonly ReadInstance[] => {
    const { hostingInstance } = instance;
    const { readEpochMs, later } = readings.get(hostingInstance.processInstanceId)!;
    if (later.length === 0) return [instance];
    outdated.push({ hostingInstance, cause: onlyCompletesTasks(later) ? UnreadCause.TaskCompleted : UnreadCause.NotReadYet, sinceEpochMs: readEpochMs });
    if (endsInstance(later)) return [];
    const released = later.flatMap(({ event }) => event === null ? [] : [storedReleasedStep(event)]);
    return [{ ...instance, mayBeOver: true, heldSteps: instance.heldSteps.filter(({ id }) => !released.some((step) => sameJson(step, id))) }];
  });
  return outdated.length === 0 ? parts : { ...parts, read, unread: [...parts.unread, ...outdated] };
}

type DecodedRead = Readonly<{
  generation: string;
  auditHead: number;
  parts: IncidentListParts;
  /** Of each instance in `parts.read`, by its id. */
  readings: ReadonlyMap<string, Reading>;
  freshness: NonNullable<ProjectionRead<PublicIncidentSnapshot>["freshness"]>;
  damaged: ReadonlyMap<string, DiagnosedFailure>;
}>;

function decodeRead(
  rows: readonly SnapshotReadRow[],
  { maxAgeMs, maxIncidentsPerProcess }: PostgresqlIncidentSnapshotReaderOptions,
): DecodedRead {
  const first = rows[0];
  // Before recovery has begun a first generation there is nothing to tell of any instance. That is no failure to report.
  if (first === undefined || first.served_generation === null) throw new IncidentSnapshotUnavailableError();
  const populationHead = safeCount(first.population_head);
  if (first.sound !== true) throw new TypeError("snapshot generation lacks rows");
  if (safeCount(first.registration_count) > populationHead) throw new TypeError("more instances are registered than the population head says");
  const lostRecords = safeCount(first.lost_records);
  const nowEpochMs = safeCount(first.now_epoch_ms);
  const observedAfterEpochMs = Math.min(nowEpochMs, first.observed_after_at !== null
    ? epochMs(first.observed_after_at)
    // A generation that asked for nobody holds ended instances only, which stay ended: only what came since makes it older.
    : first.completed_at !== null && safeCount(first.target_population_head) < populationHead ? epochMs(first.completed_at) : nowEpochMs);

  const instances = new Map<number, SnapshotReadRow[]>();
  for (const row of rows) {
    if (row.told_population_ordinal === null) continue;
    const ordinal = positive(row.told_population_ordinal);
    const known = instances.get(ordinal);
    if (known === undefined) instances.set(ordinal, [row]);
    else known.push(row);
  }
  const openInstances = safeCount(first.open_item_count) + safeCount(first.not_read_yet_count);
  if (instances.size !== openInstances || rows.filter(({ incident_json: json }) => json !== null).length !== safeCount(first.incident_count)) {
    throw new TypeError("snapshot coverage is incomplete");
  }

  const read: ReadInstance[] = [];
  const unread: PublicUnreadInstance[] = [];
  const unnamedSinceEpochMs: number[] = [];
  const readings = new Map<string, Reading>();
  const damaged = new Map<string, DiagnosedFailure>();
  // Reported again when more are lost.
  if (lostRecords > 0) damaged.set(`lost ${String(lostRecords)}`, new DiagnosedFailure(FailureDiagnosis.RecordsLost));
  for (const [ordinal, [row, ...others]] of instances) {
    try {
      const instance = decodeInstance([row!, ...others], ordinal, nowEpochMs, observedAfterEpochMs, maxIncidentsPerProcess);
      if ("unread" in instance) {
        unread.push(instance.unread);
        continue;
      }
      read.push(instance.read);
      readings.set(instance.read.hostingInstance.processInstanceId, instance);
    } catch (cause: unknown) {
      const hostingInstance = damagedInstance(row!);
      const sinceEpochMs = damagedSince(row!, nowEpochMs);
      if (hostingInstance === null) unnamedSinceEpochMs.push(sinceEpochMs);
      else unread.push({ hostingInstance, cause: UnreadCause.Unreadable, sinceEpochMs });
      damaged.set(String(ordinal), new DiagnosedFailure(FailureDiagnosis.IncidentsUnreadable, {
        ...(hostingInstance === null ? {} : { processInstanceId: hostingInstance.processInstanceId }), cause,
      }));
    }
  }
  const aged = publicAgedReadings([...readings.values()].map(({ readEpochMs }) => readEpochMs), {
    openInstances,
    lastReadingEpochMs: first.last_reading_at === null ? observedAfterEpochMs : epochMs(first.last_reading_at),
    nowEpochMs, maxAgeMs,
  });
  return {
    generation: String(first.served_generation),
    auditHead: safeCount(first.audit_head),
    parts: { read, unread, unnamedSinceEpochMs, lostRecords, lostTaskRecords: safeCount(first.lost_task_records), aged },
    readings,
    freshness: { observedAfterEpochMs, maxAgeMs },
    damaged,
  };
}

type DecodedInstance = Readonly<{ unread: PublicUnreadInstance }> | Reading & Readonly<{ read: ReadInstance }>;

/** One open instance from its rows, one for each incident or a single one. Throws where they contradict each other. */
function decodeInstance(
  rows: readonly [SnapshotReadRow, ...SnapshotReadRow[]],
  ordinal: number,
  nowEpochMs: number,
  observedAfterEpochMs: number,
  maxIncidentsPerProcess: number,
): DecodedInstance {
  const [row] = rows;
  const current = decodePostgresqlOperateRegistration(row);
  if (positive(row.current_population_ordinal) !== ordinal || current.observation === "closed") {
    throw new TypeError("snapshot registration contradicts its place");
  }
  const notReadYet = (): DecodedInstance =>
    ({ unread: { hostingInstance: current.instance, cause: UnreadCause.NotReadYet, sinceEpochMs: observedAfterEpochMs } });
  if (row.not_read_yet === true) {
    if (row.item_state !== null) throw new TypeError("a registration that is not read yet has an item");
    return notReadYet();
  }
  const expected = decodeExpectedRegistration(row);
  const succeeded = row.item_state === "succeeded";
  if (!sameJson(expected.instance, current.instance) ||
      expected.locator !== current.locator ||
      // An answer given to the next generation changes what is known of an instance that is unread in this one.
      (succeeded ? expected.observation !== current.observation : expected.observation === "closed")) {
    throw new TypeError("snapshot registration drifted");
  }
  if (!succeeded) {
    if (row.incident_json !== null) throw new TypeError("unread snapshot item holds an incident");
    if (row.item_state === "pending" && row.unread_cause === null) return notReadYet();
    return { unread: decodeUnread(row, current.instance, nowEpochMs) };
  }
  if (row.item_observed_at === null) throw new TypeError("nonterminal snapshot item lacks a Product 1 observation");
  const readEpochMs = epochMs(row.item_observed_at);
  if (readEpochMs > nowEpochMs) throw new TypeError("snapshot item timestamp is in the future");
  const incidents = rows.filter(({ incident_json: json }) => json !== null).map((incidentRow) => decodeSnapshotIncident(incidentRow, current.instance));
  if (new Set(incidents.map(({ incident }) => JSON.stringify(incident.id))).size !== incidents.length) {
    throw new TypeError("snapshot incident identity duplicated");
  }
  const unsupportedIncidents = decodeStoredUnsupportedIncidents(row.unsupported_incidents_json);
  const heldSteps = decodeStoredHeldSteps(row.held_steps_json);
  if (incidents.length + unsupportedIncidents.length + heldSteps.length > maxIncidentsPerProcess) {
    throw new TypeError("snapshot per-Process ceiling exceeded");
  }
  return {
    readEpochMs,
    later: decodeLaterActions(row.later_actions),
    read: { hostingInstance: current.instance, incidents, unsupportedIncidents, heldSteps, untakenSteps: decodeStoredUntakenSteps(row.untaken_steps_json) },
  };
}

/** Which instance the damaged rows are of, as far as its registration or the copy of it in the item still tells. */
function damagedInstance(row: SnapshotReadRow): PublicUnreadInstance["hostingInstance"] | null {
  for (const registration of [() => decodePostgresqlOperateRegistration(row), () => decodeExpectedRegistration(row)]) {
    try {
      return registration().instance;
    } catch {
      // The other copy may be whole. The damage itself is reported with its own cause.
    }
  }
  return null;
}

/** The first failed reading where recovery noted one, or else the reading whose stored result is damaged. */
function damagedSince(row: SnapshotReadRow, nowEpochMs: number): number {
  const known = [row.unread_since_at, row.item_observed_at].find((value) => value instanceof Date && value.getTime() >= 0 && value.getTime() <= nowEpochMs);
  return known instanceof Date ? known.getTime() : nowEpochMs;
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
  now_epoch_ms: unknown;
  population_head: unknown;
  served_generation: unknown;
  target_population_head: unknown;
  completed_at: unknown;
  open_item_count: unknown;
  not_read_yet_count: unknown;
  registration_count: unknown;
  lost_records: unknown;
  lost_task_records: unknown;
  incident_count: unknown;
  audit_head: unknown;
  observed_after_at: unknown;
  last_reading_at: unknown;
  sound: unknown;
  told_population_ordinal: unknown;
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
  later_actions: unknown;
  expected_ordinal: unknown;
  expected_process_id: unknown;
  expected_definition_version: unknown;
  expected_source_sha256: unknown;
  expected_public_identity_json: unknown;
  expected_process_locator: unknown;
  expected_observation: unknown;
  current_population_ordinal: unknown;
}>;
