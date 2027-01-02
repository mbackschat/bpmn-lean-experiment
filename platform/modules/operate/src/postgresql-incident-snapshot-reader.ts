import {
  agedReadingsNow,
  decodeHeldSteps,
  decodePublicIncident,
  decodePublicIncidentSnapshot,
  decodeUnreadCause,
  decodeUnsupportedEntries,
  decodeUnsupportedIncident,
  decodeUntakenStepsReading,
  decodeWaitingStepsReading,
  readAlone,
  unknownUntakenSteps,
  waitingStepsNotKnown,
  DiagnosedFailure,
  FailureDiagnosis,
  everyInstanceAskedSince,
  nowOfReadings,
  parseStoredJson,
  UndecodableValueError,
  UnreadCause,
} from "@bpmn-lean/platform-contracts";
import type {
  AgeOfReadings,
  HeldStep,
  ProjectionRead,
  PublicIncident,
  PublicIncidentSnapshot,
  PublicUnreadInstance,
  UnsupportedIncident,
  UntakenStepsReading,
  InstanceWaitingSteps,
  PublicInstanceWaitingSteps,
  StepNoticeFailure,
} from "@bpmn-lean/platform-contracts";
import type {
  PostgresqlRow,
  PostgresqlRuntime,
} from "@bpmn-lean/platform-postgresql-runtime";
import { SharedReading } from "@bpmn-lean/platform-postgresql-runtime/shared-reading";
import type { SharedFor } from "@bpmn-lean/platform-postgresql-runtime/shared-reading";
import { actionsSinceSql, decodeLaterActions, endsInstance, freshWithActivitiesSql, joinByKeySql, laterActionsValueSql, onlyCompletesTasks, readingsContextSql } from "@bpmn-lean/platform-recovery-runtime";
import type { ActionHeads, LaterAction } from "@bpmn-lean/platform-recovery-runtime";

import { IncidentSnapshotUnavailableError } from "./incident-contracts.js";
import { currentIncidentList, searchedParts } from "./incident-list.js";
import type { IncidentListParts, IncidentSearch, ReadInstance } from "./incident-list.js";
import { incidentKey, incidentsFinishedSinceSql, storedFinishedIncident, storedReleasedStep } from "./postgresql-finished-incidents.js";
import { sameJson } from "./incident-values.js";
import {
  decodePostgresqlOperateRegistration,
  storedKey,
} from "./postgresql-process-instance-repository.js";
import { requireProjectionMaximumAge } from "./postgresql-projection-read.js";
import { leftOutInstance, requirePostgresqlByteText } from "./process-instance-values.js";

export type PostgresqlIncidentSnapshotReaderOptions = Readonly<{
  runtime: PostgresqlRuntime;
  /** The age from which on the list says how old it is. No age takes it away. */
  maxAgeMs: number;
  maxIncidentsPerProcess: number;
  /** How many incidents, and how many held steps, the list shows; the rest are counted. */
  shownEntries: number;
  /** Told once when the stored state of an instance begins to be unreadable, because the list itself goes on, and once while nothing was ever read. */
  reportUnread(failure: DiagnosedFailure): void;
  /** For how long after it ended one reading serves everybody who looks. Without it each look reads for itself. */
  sharedForMs?: SharedFor;
}>;

/**
 * Reads the incidents, held steps and untaken steps from exactly one SQL statement, each instance as its own last reading left it, as
 * `PostgresqlWorkSnapshotReader` does with the open tasks. Neither the number of instances nor the age of a reading takes the list away.
 *
 * What is open is decided by the registrations as this statement sees them: an instance that ended since it was read is not delivered.
 * Every other one is either read or told as missing, never left out unnoticed: one that was never read as not read yet or without an
 * answer, and one whose stored rows cannot be read as unreadable, which takes no other from the list. Registrations that are gone are
 * counted, since the population head says how many there were.
 *
 * An action that the engine committed after an instance was read makes that reading out of date, as at the open tasks. What it ended is
 * gone, and the instance is told as well, since it can have more by now.
 *
 * Looks can share a reading, as those at the open tasks do. Whoever gets one that began
 * earlier gets it without what has ended since, by a statement of its own, so that an instance somebody just released and an
 * incident whose Retry or Cancel the engine just committed are gone from the next look, at whichever server.
 */
export class PostgresqlIncidentSnapshotReader {
  readonly #options: PostgresqlIncidentSnapshotReaderOptions;
  /** The instances whose damage has been reported and lasts, by their place in the population. */
  #reported: ReadonlySet<string> = new Set();
  #hasToldNothingRead = false;
  readonly #shared: SharedReading<DecodedRead> | null;
  readonly #damagedWaiting = new Set<string>();

  constructor(options: PostgresqlIncidentSnapshotReaderOptions) {
    requireProjectionMaximumAge(options.maxAgeMs);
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
    const { rows } = await this.#options.runtime.query<ChangeRow>({ text: changesSql, values: [value.actionHeads.work, value.actionHeads.operate] });
    return await this.#told(withoutEnded(value, rows) ?? await this.#shared.renew(), search);
  }

  /** The stored waiting steps of one registered instance, with when the engine was asked; `null` where no such instance is registered. */
  async waitingStepsOf(processInstanceId: string): Promise<PublicInstanceWaitingSteps | null> {
    const { rows: [row] } = await this.#options.runtime.query<InstanceWaitingRow>({ text: instanceWaitingSql, values: [Buffer.from(processInstanceId, "utf8")] });
    if (row === undefined) return null;
    // Without a part the instance was read before its incidents were asked for, which the list calls not read yet.
    if (row.read_at_epoch_ms === null || row.held_steps_json === null) return { readAt: null, waitingSteps: null };
    const readAt = new Date(safeCount(row.read_at_epoch_ms)).toISOString();
    if (row.unread_cause !== null) return { readAt, waitingSteps: waitingStepsNotKnown };
    const waitingSteps = readAlone<InstanceWaitingSteps | null>(
      () => row.waiting_steps_json === null ? null : decodeStoredWaitingSteps(row.waiting_steps_json), waitingStepsNotKnown, ({ cause }) => {
        // Once for each instance, since an open page asks again and again.
        if (this.#damagedWaiting.has(processInstanceId)) return;
        this.#damagedWaiting.add(processInstanceId);
        this.#options.reportUnread(leftOutInstance(FailureDiagnosis.StepNoticesUnreadable, processInstanceId, cause));
      });
    return { readAt, waitingSteps };
  }

  async #told({ parts, readings, age, freshness }: DecodedRead, search: IncidentSearch | undefined): Promise<ProjectionRead<PublicIncidentSnapshot>> {
    try {
      const searched = await searchedParts(withLaterActions({ ...parts, aged: null }, readings), search);
      const aged = agedReadingsNow([...readings.values()].map(({ readEpochMs }) => readEpochMs), age, this.#options.maxAgeMs);
      const list = currentIncidentList({ ...searched, aged }, this.#options.shownEntries);
      return { value: structuredClone(decodePublicIncidentSnapshot(list)), freshness: { ...freshness, nowEpochMs: nowOfReadings(age) } };
    } catch (error: unknown) {
      throw new IncidentSnapshotUnavailableError(error);
    }
  }

  async #readAll(): Promise<DecodedRead> {
    const askedAtMs = performance.now();
    const result = await this.#options.runtime.query<SnapshotReadRow>({
      text: incidentSnapshotReadSql,
    });
    if (result.rows[0]?.has_begun === false && !this.#hasToldNothingRead) {
      this.#hasToldNothingRead = true;
      this.#options.reportUnread(new DiagnosedFailure(FailureDiagnosis.NothingReadYet));
    }
    try {
      const decoded = decodeRead(result.rows, this.#options, askedAtMs);
      for (const [key, failure] of decoded.damaged) if (!this.#reported.has(key)) this.#options.reportUnread(failure);
      this.#reported = new Set(decoded.damaged.keys());
      return decoded;
    } catch (error: unknown) {
      throw error instanceof IncidentSnapshotUnavailableError ? error : new IncidentSnapshotUnavailableError(error);
    }
  }
}

const incidentSnapshotReadSql = `
  WITH context AS MATERIALIZED (
    SELECT readings.*, control.population_head,
      (SELECT count(*) FROM bpmn_platform.operate_process_instances) AS registration_count,
      (SELECT operate_records FROM bpmn_platform.lost_instance_records) AS lost_records,
      (SELECT work_records FROM bpmn_platform.lost_instance_records) AS lost_task_records
    FROM (${readingsContextSql}) AS readings
    LEFT JOIN bpmn_platform.operate_incident_snapshot_control AS control ON control.singleton
  )
  SELECT
    context.*,
    process.ordinal,
    process.process_instance_id,
    process.process_id,
    process.definition_version,
    process.source_sha256,
    process.public_identity_json,
    process.process_locator,
    process.observation,
    process.population_ordinal,
    reading.read_at_epoch_ms,
    reading.unanswered_since_epoch_ms,
    ${freshWithActivitiesSql("reading", "fresh")} AS fresh_at_epoch_ms,
    ${laterActionsValueSql("reading")} AS later_actions,
    part.unsupported_incidents_json,
    part.held_steps_json,
    part.untaken_steps_json,
    part.waiting_steps_json,
    part.unread_cause,
    part.unread_since_epoch_ms,
    image.incident_process_instance_id,
    image.incident_element_id,
    image.incident_activation,
    image.incident_generation,
    image.incident_json
  FROM context
  LEFT JOIN bpmn_platform.operate_process_instances AS process ON process.observation IN ('active', 'indeterminate')
  ${joinByKeySql("bpmn_platform.instance_readings", "reading", "reading.process_instance_id = process.process_instance_id")}
  ${joinByKeySql("bpmn_platform.fresh_readings", "fresh", "fresh.process_instance_id = process.process_instance_id")}
  ${joinByKeySql("bpmn_platform.operate_instance_readings", "part", "part.process_instance_id = process.process_instance_id")}
  ${joinByKeySql("bpmn_platform.operate_open_incidents", "image", "image.process_instance_id = process.process_instance_id")}
  ORDER BY
    process.population_ordinal ASC,
    image.incident_process_instance_id ASC,
    image.incident_element_id ASC,
    image.incident_activation ASC,
    image.incident_generation ASC
`;

type InstanceWaitingRow = Readonly<{ read_at_epoch_ms: unknown; unread_cause: unknown; held_steps_json: unknown; waiting_steps_json: unknown }>;

const instanceWaitingSql = `
  SELECT reading.read_at_epoch_ms, part.unread_cause, part.held_steps_json, part.waiting_steps_json
  FROM bpmn_platform.operate_process_instances AS registered
  LEFT JOIN bpmn_platform.instance_readings AS reading USING (process_instance_id)
  LEFT JOIN bpmn_platform.operate_instance_readings AS part USING (process_instance_id)
  WHERE registered.process_instance_id = $1 AND registered.observation <> 'deleted'
`;

/**
 * The instances that have ended since a reading of the list with the action numbers `$1` and `$2`, and the actions committed since. There
 * is an empty row where nothing did.
 */
const changesSql = `
  SELECT (SELECT deleted_readings FROM bpmn_platform.instance_look) AS deleted_readings, changed.*
  FROM (SELECT 1) AS always
  LEFT JOIN (
    SELECT reading.process_instance_id, NULL::text AS event_json, NULL::text AS action_kind, NULL::text AS action_event_json
    FROM bpmn_platform.instance_readings AS reading
    JOIN bpmn_platform.operate_process_instances AS process
      ON process.process_instance_id = reading.process_instance_id AND process.observation = 'closed'
    UNION ALL
    SELECT NULL, finished.event_json, NULL, NULL FROM (${incidentsFinishedSinceSql("$2")}) AS finished
    UNION ALL
    SELECT later.process_instance_id, NULL, later.action_kind, later.action_event_json
    FROM (${actionsSinceSql({ work: "$1", operate: "$2" })}) AS later
  ) AS changed ON true
`;

type ChangeRow = PostgresqlRow & Readonly<{ deleted_readings: unknown; process_instance_id: unknown; event_json: unknown; action_kind: unknown; action_event_json: unknown }>;

/** The reading without what `rows` say has ended, or `null` where only a new reading can tell, since readings of ended instances were deleted meanwhile. */
function withoutEnded(earlier: DecodedRead, rows: readonly ChangeRow[]): DecodedRead | null {
  if (rows[0] === undefined || countOrZero(rows[0].deleted_readings) !== earlier.deletedReadings) return null;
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
  const readings = new Map([...earlier.readings].filter(([id]) => !ended.has(id)).map(([id, reading]) => [id, { ...reading, later: [...reading.later, ...later.get(id) ?? []] }]));
  return { ...earlier, readings, parts: { ...earlier.parts, read, unread: earlier.parts.unread.filter(isOpen) } };
}

/** Up to when the reading of an instance holds, when the instance was asked itself, and what was done with it since. */
type Reading = Readonly<{ readEpochMs: number; askedEpochMs: number; later: readonly LaterAction[] }>;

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
  /** How many readings of ended instances were deleted before it. */
  deletedReadings: number;
  /** The numbers of the newest actions that it knows. */
  actionHeads: ActionHeads;
  /** All of the list but its age. */
  parts: Omit<IncidentListParts, "aged">;
  age: AgeOfReadings;
  /** Of each instance in `parts.read`, by its id. */
  readings: ReadonlyMap<string, Reading>;
  freshness: NonNullable<ProjectionRead<PublicIncidentSnapshot>["freshness"]>;
  damaged: ReadonlyMap<string, DiagnosedFailure>;
}>;

function decodeRead(
  rows: readonly SnapshotReadRow[],
  { maxAgeMs, maxIncidentsPerProcess }: PostgresqlIncidentSnapshotReaderOptions,
  askedAtMs: number,
): DecodedRead {
  const first = rows[0];
  // Before a recovery Worker has read anything there is nothing to tell of any instance.
  if (first === undefined || first.has_begun !== true) throw new IncidentSnapshotUnavailableError();
  if (safeCount(first.registration_count) > safeCount(first.population_head)) throw new TypeError("more instances are registered than the population head says");
  const lostRecords = safeCount(first.lost_records);
  const nowEpochMs = safeCount(first.now_epoch_ms);

  const instances = new Map<string, SnapshotReadRow[]>();
  for (const row of rows) {
    if (row.population_ordinal === null) continue;
    const ordinal = String(row.population_ordinal);
    const known = instances.get(ordinal);
    if (known === undefined) instances.set(ordinal, [row]);
    else known.push(row);
  }
  const freshAt = [...instances.values()].flatMap(([row]) => row!.unread_cause === null ? readableTime(row!.fresh_at_epoch_ms) ?? [] : []);
  const lastReadingEpochMs = Math.min(nowEpochMs, safeCount(first.last_answer_at_epoch_ms));
  const observedAfterEpochMs = freshAt.reduce((oldest, epochMs) => Math.min(oldest, epochMs), lastReadingEpochMs);

  const read: ReadInstance[] = [];
  const unread: PublicUnreadInstance[] = [];
  const unnamedSinceEpochMs: number[] = [];
  const readings = new Map<string, Reading>();
  const damaged = new Map<string, DiagnosedFailure>();
  // Reported again when more are lost.
  if (lostRecords > 0) damaged.set(`lost ${String(lostRecords)}`, new DiagnosedFailure(FailureDiagnosis.RecordsLost));
  for (const [ordinal, [row, ...others]] of instances) {
    try {
      const instance = decodeInstance([row!, ...others], nowEpochMs, observedAfterEpochMs, maxIncidentsPerProcess);
      if ("unread" in instance) {
        unread.push(instance.unread);
        continue;
      }
      read.push(instance.read);
      readings.set(instance.read.hostingInstance.processInstanceId, instance);
      if (instance.stepsFailure !== undefined) damaged.set(`${ordinal} steps`, leftOutInstance(FailureDiagnosis.StepNoticesUnreadable, storedKey(row!), instance.stepsFailure.cause));
    } catch (cause: unknown) {
      const hostingInstance = registeredInstance(row!);
      const sinceEpochMs = damagedSince(row!, nowEpochMs);
      if (hostingInstance === null) unnamedSinceEpochMs.push(sinceEpochMs);
      else unread.push({ hostingInstance, cause: UnreadCause.Unreadable, sinceEpochMs });
      damaged.set(ordinal, leftOutInstance(FailureDiagnosis.IncidentsUnreadable, storedKey(row!), cause));
    }
  }
  const askedSince = everyInstanceAskedSince([...readings.values()].map(({ askedEpochMs }) => askedEpochMs));
  return {
    deletedReadings: countOrZero(first.deleted_readings),
    actionHeads: { work: safeCount(first.work_action_head), operate: safeCount(first.operate_action_head) },
    parts: {
      read, unread, unnamedSinceEpochMs, lostRecords, lostTaskRecords: safeCount(first.lost_task_records),
      ...(askedSince === null ? {} : { everyInstanceAskedSinceEpochMs: askedSince }),
    },
    readings,
    age: { openInstances: instances.size, lastReadingEpochMs, nowEpochMs, askedAtMs },
    freshness: { observedAfterEpochMs, nowEpochMs, maxAgeMs },
    damaged,
  };
}

type DecodedInstance = Readonly<{ unread: PublicUnreadInstance }> | Reading & Readonly<{ read: ReadInstance; stepsFailure?: StepNoticeFailure }>;

/** One open instance from its rows, one for each incident or a single one. Throws where they contradict each other. */
function decodeInstance(
  rows: readonly [SnapshotReadRow, ...SnapshotReadRow[]],
  nowEpochMs: number,
  observedAfterEpochMs: number,
  maxIncidentsPerProcess: number,
): DecodedInstance {
  const [row] = rows;
  positive(row.population_ordinal);
  const { instance: hostingInstance } = decodePostgresqlOperateRegistration(row);
  if (row.unread_cause !== null) {
    if (row.incident_json !== null) throw new UndecodableValueError("an instance that could not be read has an incident");
    return { unread: { hostingInstance, cause: decodeUnreadCause(row.unread_cause, "stored unread cause"), sinceEpochMs: Math.min(nowEpochMs, safeCount(row.unread_since_epoch_ms)) } };
  }
  if (row.fresh_at_epoch_ms === null || row.held_steps_json === null) {
    // Without a part the instance was read before its incidents were asked for, so it is read again.
    return { unread: row.fresh_at_epoch_ms !== null || row.unanswered_since_epoch_ms === null
      ? { hostingInstance, cause: UnreadCause.NotReadYet, sinceEpochMs: observedAfterEpochMs }
      : { hostingInstance, cause: UnreadCause.Unanswered, sinceEpochMs: Math.min(nowEpochMs, safeCount(row.unanswered_since_epoch_ms)) } };
  }
  const incidents = rows.filter(({ incident_json: json }) => json !== null).map((incidentRow) => decodeSnapshotIncident(incidentRow, hostingInstance));
  const unsupportedIncidents = decodeStoredUnsupportedIncidents(row.unsupported_incidents_json);
  const heldSteps = decodeStoredHeldSteps(row.held_steps_json);
  if (incidents.length + unsupportedIncidents.length + heldSteps.length > maxIncidentsPerProcess) {
    throw new UndecodableValueError("snapshot per-Process ceiling exceeded");
  }
  // What only tells of waiting steps is read by itself, so that damage there takes no incident and no held step out of the list.
  let stepsFailure: StepNoticeFailure | undefined;
  const failed = (failure: StepNoticeFailure): void => { stepsFailure ??= failure; };
  const untakenSteps = readAlone(() => decodeStoredUntakenSteps(row.untaken_steps_json), unknownUntakenSteps, failed);
  const waitingSteps = readAlone<InstanceWaitingSteps | undefined>(
    () => row.waiting_steps_json === null ? undefined : decodeStoredWaitingSteps(row.waiting_steps_json), waitingStepsNotKnown, failed);
  return {
    readEpochMs: Math.min(nowEpochMs, safeCount(row.fresh_at_epoch_ms)),
    askedEpochMs: safeCount(row.read_at_epoch_ms),
    later: decodeLaterActions(row.later_actions),
    read: { hostingInstance, incidents, unsupportedIncidents, heldSteps, untakenSteps, ...(waitingSteps === undefined ? {} : { waitingSteps }) },
    ...(stepsFailure === undefined ? {} : { stepsFailure }),
  };
}

/** Which instance the rows are of that could not be read, as far as its registration still tells. Why is reported with its own cause. */
function registeredInstance(row: SnapshotReadRow): PublicUnreadInstance["hostingInstance"] | null {
  try {
    return decodePostgresqlOperateRegistration(row).instance;
  } catch {
    return null;
  }
}

/** The first failed reading where recovery noted one, or else the reading whose stored result is damaged. */
function damagedSince(row: SnapshotReadRow, nowEpochMs: number): number {
  return Math.min(nowEpochMs, readableTime(row.unread_since_epoch_ms) ?? readableTime(row.read_at_epoch_ms) ?? nowEpochMs);
}

/** A stored time as far as it can be read; whoever needs it to be sound decodes it where a damaged one leaves out its instance alone. */
function readableTime(value: unknown): number | null {
  try {
    return value === null ? null : safeCount(value);
  } catch {
    return null;
  }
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
  const encoded = row.incident_json;
  const incident = decodePublicIncident(parseStoredJson(encoded, "stored incident"));
  const { effectId, generation } = incident.incident.id;
  if (JSON.stringify(incident) !== encoded ||
      !sameJson(incident.hostingInstance, hostingInstance) ||
      requirePostgresqlByteText(row, "incident_process_instance_id") !== effectId.processInstanceId ||
      requirePostgresqlByteText(row, "incident_element_id") !== effectId.elementId ||
      positive(row.incident_activation) !== effectId.activation ||
      positive(row.incident_generation) !== generation) {
    throw new UndecodableValueError("snapshot incident redundant values drifted");
  }
  return incident;
}

function decodeStoredUnsupportedIncidents(encoded: unknown): readonly UnsupportedIncident[] {
  const decoded = decodeUnsupportedEntries(parseStoredJson(encoded, "stored incident notices"), "stored incident notices", decodeUnsupportedIncident);
  if (JSON.stringify(decoded) !== encoded) throw new UndecodableValueError("stored incident notices are not exact canonical JSON");
  return decoded;
}

export function decodeStoredHeldSteps(encoded: unknown): readonly HeldStep[] {
  const decoded = decodeHeldSteps(parseStoredJson(encoded, "stored held steps"), "stored held steps");
  if (JSON.stringify(decoded) !== encoded) throw new UndecodableValueError("stored held steps are not exact canonical JSON");
  return decoded;
}

function decodeStoredUntakenSteps(encoded: unknown): UntakenStepsReading {
  const decoded = decodeUntakenStepsReading(parseStoredJson(encoded, "stored untaken steps"), "stored untaken steps");
  if (JSON.stringify(decoded) !== encoded) throw new UndecodableValueError("stored untaken steps are not exact canonical JSON");
  return decoded;
}

function decodeStoredWaitingSteps(encoded: unknown): InstanceWaitingSteps {
  const stored = parseStoredJson(encoded, "stored waiting steps");
  const decoded = stored === waitingStepsNotKnown ? stored : decodeWaitingStepsReading(stored, "stored waiting steps");
  if (JSON.stringify(decoded) !== encoded) throw new UndecodableValueError("stored waiting steps are not exact canonical JSON");
  return decoded;
}

function numeric(value: unknown): number {
  if (typeof value === "number") return value;
  if (typeof value === "bigint") return Number(value);
  if (typeof value === "string" && /^[0-9]+$/u.test(value)) return Number(value);
  throw new UndecodableValueError("stored incident snapshot number is invalid");
}

function safeCount(value: unknown): number {
  const decoded = numeric(value);
  if (!Number.isSafeInteger(decoded) || decoded < 0) throw new UndecodableValueError("unsafe count");
  return decoded;
}

function countOrZero(value: unknown): number {
  return value === null ? 0 : safeCount(value);
}

function positive(value: unknown): number {
  const decoded = safeCount(value);
  if (decoded < 1) throw new UndecodableValueError("nonpositive count");
  return decoded;
}

function requirePositive(value: number, label: string): void {
  if (!Number.isSafeInteger(value) || value < 1) {
    throw new TypeError(`${label} must be a positive safe integer`);
  }
}

type SnapshotReadRow = SnapshotIncidentRow & Readonly<{
  now_epoch_ms: unknown;
  has_begun: unknown;
  last_answer_at_epoch_ms: unknown;
  deleted_readings: unknown;
  work_action_head: unknown;
  operate_action_head: unknown;
  population_head: unknown;
  registration_count: unknown;
  lost_records: unknown;
  lost_task_records: unknown;
  population_ordinal: unknown;
  read_at_epoch_ms: unknown;
  unanswered_since_epoch_ms: unknown;
  fresh_at_epoch_ms: unknown;
  later_actions: unknown;
  unsupported_incidents_json: unknown;
  held_steps_json: unknown;
  untaken_steps_json: unknown;
  waiting_steps_json: unknown;
  unread_cause: unknown;
  unread_since_epoch_ms: unknown;
}>;
