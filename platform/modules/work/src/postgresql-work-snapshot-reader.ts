import { agedReadingsNow, decodeUnreadCause, DiagnosedFailure, everyInstanceAskedSince, FailureDiagnosis, nowOfReadings, UndecodableValueError, UnreadCause } from "@bpmn-lean/platform-contracts";
import type { AgeOfReadings, ProjectionRead, PublicUnreadInstance, PublicUnsupportedTask } from "@bpmn-lean/platform-contracts";
import { platformSchemaEpoch } from "@bpmn-lean/platform-postgresql-runtime";
import type {
  PostgresqlRow,
  PostgresqlRuntime,
} from "@bpmn-lean/platform-postgresql-runtime";
import { SharedReading } from "@bpmn-lean/platform-postgresql-runtime/shared-reading";
import type { SharedFor } from "@bpmn-lean/platform-postgresql-runtime/shared-reading";
import { actionsSinceSql, decodeLaterActions, endsInstance, joinByKeySql, laterActionsValueSql, onlyCompletesTasks, readingsContextSql } from "@bpmn-lean/platform-recovery-runtime";
import type { ActionHeads, LaterAction } from "@bpmn-lean/platform-recovery-runtime";

import { finishedSinceSql, finishedTask } from "./postgresql-finished-tasks.js";
import {
  decodePostgresqlClaim,
  decodePostgresqlRegistration,
  decodePostgresqlWorkText,
  numeric,
} from "./postgresql-work-values.js";
import type { ListedWorkTask, SystemWorkSnapshot, SystemWorkTask } from "./work-service.js";
import { WorkSnapshotUnavailableError } from "./work-service.js";
import {
  decodeStoredOpenWorkTask,
  decodeStoredStructuredTask,
  decodeStoredUnsupportedTasks,
} from "./work-task-projection.js";
import {
  leftOutTasks,
  requireNonnegativeSafeInteger,
  requirePositiveSafeInteger,
} from "./work-repository-values.js";

export type PostgresqlWorkSnapshotReaderOptions = Readonly<{
  runtime: PostgresqlRuntime;
  /** The age from which on the list says how old it is. No age takes it away. */
  maxAgeMs: number;
  /** Told once when the stored state of an instance begins to be unreadable, because the list itself goes on, and once while nothing was ever read. */
  reportUnread(failure: DiagnosedFailure): void;
  /** For how long after it ended one reading serves everybody who looks. Without it each look reads for itself. */
  sharedForMs?: SharedFor;
}>;

export function requireMaximumAge(value: number): number {
  if (!Number.isSafeInteger(value) || value < 1) throw new TypeError("the maximum age of the open tasks must be a positive safe integer");
  return value;
}

/**
 * Reads the open tasks from one PostgreSQL statement snapshot, each instance as its own last reading left it. Neither the number of
 * instances nor the age of a reading takes the list away.
 *
 * What is open is decided by the registrations as this statement sees them: an instance that ended since it was read is not delivered.
 * Every other one is either read or told as missing, never left out unnoticed: one that was never read as not read yet or without an
 * answer, and one whose stored rows cannot be read as unreadable, which takes no other from the list. Registrations that are gone are
 * counted, since the population head says how many there were.
 *
 * An action that the engine committed after an instance was read makes that reading out of date (`laterActionsValueSql`). What was read
 * stays in the list, except after a Cancel, which leaves nothing open; and the instance is told as well, since it can have more by now.
 *
 * Checking what is stored takes the server's one thread long where much is open, so looks can share a reading. Whoever gets
 * one that began earlier gets it with the claims of now and without what has ended or was completed since, by a statement of
 * their own that brings only these: what somebody just claimed, gave up or completed is right at the next look, at whichever server.
 * How old it is by now is told anew each time, too, or a list could pass the permitted age unsaid while it is shared.
 * What is shared is the same for everybody. Who may see what of it is decided after it, for each look.
 */
export class PostgresqlWorkSnapshotReader {
  readonly #options: PostgresqlWorkSnapshotReaderOptions;
  /** The instances that were reported as not readable and still are, by their key, and how many records were lost. */
  readonly #reported = new Set<string>();
  #hasToldNothingRead = false;
  readonly #shared: SharedReading<DecodedRead> | null;

  constructor(options: PostgresqlWorkSnapshotReaderOptions) {
    requireMaximumAge(options.maxAgeMs);
    this.#options = options;
    this.#shared = options.sharedForMs === undefined ? null : new SharedReading(async () => await this.#readAll(), options.sharedForMs);
  }

  async read(): Promise<ProjectionRead<SystemWorkSnapshot>> {
    const { maxAgeMs } = this.#options;
    if (this.#shared === null) return asOfNow(await this.#readAll(), maxAgeMs);
    const { value, isEarlier } = await this.#shared.look();
    if (!isEarlier) return asOfNow(value, maxAgeMs);
    const { rows } = await this.#options.runtime.query<ChangeRow>({ text: changesSql, values: [value.actionHeads.work, value.actionHeads.operate] });
    return asOfNow(withChanges(value, rows, (key, failure) => { this.#report(key, failure); }) ?? await this.#shared.renew(), maxAgeMs);
  }

  /** Once for as long as it lasts, whether the whole list or a look at what changed since finds it. */
  #report(key: string, failure: DiagnosedFailure): void {
    if (this.#reported.has(key)) return;
    this.#reported.add(key);
    this.#options.reportUnread(failure);
  }

  async #readAll(): Promise<DecodedRead> {
    const askedAtMs = performance.now();
    const result = await this.#options.runtime.query<SnapshotReadRow>({
      text: workSnapshotReadSql,
    });
    if (result.rows[0]?.has_begun === false && !this.#hasToldNothingRead) {
      this.#hasToldNothingRead = true;
      this.#options.reportUnread(new DiagnosedFailure(FailureDiagnosis.NothingReadYet));
    }
    try {
      const decoded = decodeRead(result.rows, this.#options.maxAgeMs, askedAtMs);
      for (const key of this.#reported) if (!decoded.damaged.has(key)) this.#reported.delete(key);
      for (const [key, failure] of decoded.damaged) this.#report(key, failure);
      return decoded;
    } catch (error: unknown) {
      throw error instanceof WorkSnapshotUnavailableError ? error : new WorkSnapshotUnavailableError(error);
    }
  }
}

const workSnapshotReadSql = `
  WITH context AS MATERIALIZED (
    SELECT readings.*, control.population_head,
      (SELECT count(*) FROM bpmn_platform.work_processes) AS registration_count,
      (SELECT work_records FROM bpmn_platform.lost_instance_records) AS lost_records
    FROM (${readingsContextSql}) AS readings
    LEFT JOIN bpmn_platform.work_snapshot_control AS control ON control.singleton
  )
  SELECT
    context.*,
    process.process_instance_id,
    process.public_instance_json,
    process.work_locator,
    process.observation,
    process.population_ordinal,
    reading.read_at_epoch_ms,
    reading.unanswered_since_epoch_ms,
    reading.schema_epoch,
    fresh.fresh_at_epoch_ms,
    ${laterActionsValueSql("reading")} AS later_actions,
    part.process_instance_id AS part_key,
    part.unsupported_tasks_json,
    part.unread_cause,
    part.unread_since_epoch_ms,
    task.task_process_instance_id,
    task.element_id,
    task.activation,
    task.task_json,
    task.structured_task_json,
    task.worklist_priority,
    claim.claim_generation,
    claim.actor_id
  FROM context
  LEFT JOIN bpmn_platform.work_processes AS process ON process.observation IN ('active', 'indeterminate')
  ${joinByKeySql("bpmn_platform.instance_readings", "reading", "reading.process_instance_id = process.process_instance_id")}
  ${joinByKeySql("bpmn_platform.fresh_readings", "fresh", "fresh.process_instance_id = process.process_instance_id")}
  ${joinByKeySql("bpmn_platform.work_instance_readings", "part", "part.process_instance_id = process.process_instance_id")}
  ${joinByKeySql("bpmn_platform.work_open_tasks", "task", "task.process_instance_id = process.process_instance_id")}
  ${joinByKeySql("bpmn_platform.work_claims", "claim", `claim.hosting_process_instance_id = task.process_instance_id
    AND claim.task_process_instance_id = task.task_process_instance_id
    AND claim.element_id = task.element_id
    AND claim.activation = task.activation`)}
  ORDER BY
    process.population_ordinal ASC,
    task.worklist_priority DESC NULLS LAST,
    task.task_process_instance_id ASC,
    task.element_id ASC,
    task.activation ASC
`;

/**
 * What can have changed since a reading of the list with the action numbers `$1` and `$2`: which of its instances have ended, who has
 * claimed a task, which were completed, and what else was done with an instance. There is a row without an instance where nothing did.
 */
const changesSql = `
  SELECT (SELECT deleted_readings FROM bpmn_platform.instance_look) AS deleted_readings, changed.*
  FROM (SELECT 1) AS always
  LEFT JOIN (
    SELECT reading.process_instance_id, NULL::bytea AS task_process_instance_id, NULL::bytea AS element_id, NULL::bigint AS activation,
      NULL::bigint AS claim_generation, NULL::bytea AS actor_id, NULL::text AS event_json, NULL::text AS action_kind
    FROM bpmn_platform.instance_readings AS reading
    JOIN bpmn_platform.work_processes AS process
      ON process.process_instance_id = reading.process_instance_id AND process.observation = 'closed'
    UNION ALL
    SELECT task.process_instance_id, task.task_process_instance_id, task.element_id, task.activation,
      claim.claim_generation, claim.actor_id, NULL, NULL
    FROM bpmn_platform.work_open_tasks AS task
    JOIN bpmn_platform.work_claims AS claim
      ON claim.hosting_process_instance_id = task.process_instance_id
        AND claim.task_process_instance_id = task.task_process_instance_id
        AND claim.element_id = task.element_id
        AND claim.activation = task.activation
    UNION ALL
    SELECT NULL, NULL, NULL, NULL, NULL, NULL, finished.event_json, NULL
    FROM (${finishedSinceSql("$1")}) AS finished
    UNION ALL
    SELECT later.process_instance_id, NULL, NULL, NULL, NULL, NULL, NULL, later.action_kind
    FROM (${actionsSinceSql({ work: "$1", operate: "$2" })}) AS later
  ) AS changed ON true
`;

type ChangeRow = PostgresqlRow & Readonly<{
  deleted_readings: unknown;
  process_instance_id: unknown;
  task_process_instance_id: unknown;
  element_id: unknown;
  activation: unknown;
  claim_generation: unknown;
  actor_id: unknown;
  event_json: unknown;
  action_kind: unknown;
}>;

/**
 * The reading with the claims of `rows` and without what ended or was completed, or `null` where only a new reading can tell: readings of
 * ended instances were deleted since, or a claim was damaged, which a reading tells of its instance.
 */
function withChanges(earlier: DecodedRead, rows: readonly ChangeRow[], report: (key: string, failure: DiagnosedFailure) => void): DecodedRead | null {
  const { read, deletedReadings } = earlier;
  if (rows[0] === undefined || countOrZero(rows[0].deleted_readings) !== deletedReadings) return null;
  const { value } = read;
  const later = new Map<string, LaterAction[]>();
  const ended = new Set<string>();
  const finished = new Set<string>();
  const claims = new Map<string, SystemWorkTask["storedClaim"]>();
  for (const row of rows) {
    if (row.event_json !== null) {
      const task = finishedTask(row.event_json);
      if (task !== null) finished.add(claimKey(task.hostingProcessInstanceId, task.taskId));
      continue;
    }
    if (row.process_instance_id === null) continue;
    // A damaged identity is that of no instance read, and must not take the list from anybody.
    const hosting = Buffer.from(row.process_instance_id as Uint8Array).toString("utf8");
    if (row.action_kind !== null) {
      later.set(hosting, [...later.get(hosting) ?? [], { kind: String(row.action_kind), event: null }]);
      continue;
    }
    if (row.claim_generation === null) {
      ended.add(hosting);
      continue;
    }
    try {
      claims.set(claimKey(hosting, {
        processInstanceId: decodePostgresqlWorkText(row.task_process_instance_id, "claimed task process_instance_id"),
        elementId: decodePostgresqlWorkText(row.element_id, "claimed task element_id"),
        activation: positive(row.activation, "claimed task activation"),
      }), decodePostgresqlClaim(row));
    } catch (cause: unknown) {
      if (value.tasks.some(({ registration }) => registration.instance.processInstanceId === hosting)) return null;
      // This reading shows no task of the instance that the claim could belong to, so reading again for each look would help nobody.
      const processInstanceId = storedKey(row.process_instance_id);
      report(instanceKey(processInstanceId), leftOutTasks(processInstanceId, cause));
    }
  }
  const isOpen = (instance: PublicUnreadInstance["hostingInstance"]) => !ended.has(instance.processInstanceId);
  return {
    ...earlier,
    instances: new Map([...earlier.instances].filter(([, { hostingInstance }]) => isOpen(hostingInstance)).map(([id, instance]) => [id, { ...instance, later: [...instance.later, ...later.get(id) ?? []] }])),
    read: {
      ...read,
      value: {
        ...value,
        tasks: value.tasks.flatMap((item) => {
          const key = claimKey(item.registration.instance.processInstanceId, item.task.id);
          return isOpen(item.registration.instance) && !finished.has(key) ? [{ ...item, storedClaim: claims.get(key) ?? unclaimed }] : [];
        }),
        unsupportedTasks: value.unsupportedTasks.filter(({ hostingInstance }) => isOpen(hostingInstance)),
        unread: value.unread.filter(({ hostingInstance }) => isOpen(hostingInstance)),
      },
    },
  };
}

/** The list as somebody gets it now. */
function asOfNow(decoded: DecodedRead, maxAgeMs: number): ProjectionRead<SystemWorkSnapshot> {
  const read = withLaterActions(decoded);
  const aged = agedReadingsNow([...decoded.instances.values()].map(({ readEpochMs }) => readEpochMs), decoded.age, maxAgeMs);
  return {
    value: aged === null ? read.value : { ...read.value, aged },
    freshness: read.freshness === null ? null : { ...read.freshness, nowEpochMs: nowOfReadings(decoded.age) },
  };
}

/**
 * The list of the reading: with the instances whose reading is out of date, and without the tasks of those that somebody cancelled. Any
 * other task of such an instance may be over too, as one is that waited beside a completed one, and says so.
 */
function withLaterActions({ read, instances }: DecodedRead): ProjectionRead<SystemWorkSnapshot> {
  const changed = [...instances.values()].filter(({ later }) => later.length > 0);
  if (changed.length === 0) return read;
  const { value } = read;
  const marked = new Set(changed.map(({ hostingInstance }) => hostingInstance.processInstanceId));
  const over = new Set(changed.filter(({ later }) => endsInstance(later)).map(({ hostingInstance }) => hostingInstance.processInstanceId));
  const isOpen = ({ processInstanceId }: PublicUnreadInstance["hostingInstance"]) => !over.has(processInstanceId);
  return {
    ...read,
    value: {
      ...value,
      tasks: value.tasks.filter(({ registration }) => isOpen(registration.instance))
        .map((item) => marked.has(item.registration.instance.processInstanceId) ? { ...item, mayBeOver: true } : item),
      unsupportedTasks: value.unsupportedTasks.filter(({ hostingInstance }) => isOpen(hostingInstance)),
      unread: [...value.unread, ...changed.map(({ hostingInstance, readEpochMs, later }) =>
        ({ hostingInstance, cause: onlyCompletesTasks(later) ? UnreadCause.TaskCompleted : UnreadCause.NotReadYet, sinceEpochMs: readEpochMs }))],
    },
  };
}

function claimKey(hostingProcessInstanceId: string, { processInstanceId, elementId, activation }: SystemWorkTask["task"]["id"]): string {
  return JSON.stringify([hostingProcessInstanceId, processInstanceId, elementId, activation]);
}

const unclaimed: SystemWorkTask["storedClaim"] = { claimGeneration: 0, claim: null };

type DecodedRead = Readonly<{
  /** How many readings of ended instances were deleted before it. */
  deletedReadings: number;
  /** The numbers of the newest actions that it knows. */
  actionHeads: ActionHeads;
  /** All of the list but its age. */
  read: ProjectionRead<SystemWorkSnapshot>;
  age: AgeOfReadings;
  /** The open instances that were read, by their id. */
  instances: ReadonlyMap<string, ReadingOfInstance>;
  damaged: ReadonlyMap<string, DiagnosedFailure>;
}>;

type ReadingOfInstance = Readonly<{ hostingInstance: PublicUnreadInstance["hostingInstance"]; readEpochMs: number; askedEpochMs: number; later: readonly LaterAction[] }>;

function decodeRead(rows: readonly SnapshotReadRow[], maxAgeMs: number, askedAtMs: number): DecodedRead {
  const first = rows[0];
  // Before a recovery Worker has read anything there is nothing to tell of any instance.
  if (first === undefined || first.has_begun !== true) throw new WorkSnapshotUnavailableError();
  if (safeCount(first.registration_count, "registration count") > safeCount(first.population_head, "population head")) {
    throw new TypeError("more instances are registered than the population head says");
  }
  const lostRecords = safeCount(first.lost_records, "lost records");
  const nowEpochMs = safeCount(first.now_epoch_ms, "statement clock");

  const instances = new Map<string, SnapshotReadRow[]>();
  for (const row of rows) {
    if (row.population_ordinal === null) continue;
    const ordinal = String(row.population_ordinal);
    const known = instances.get(ordinal);
    if (known === undefined) instances.set(ordinal, [row]);
    else known.push(row);
  }
  // The list has nothing of an instance without a part, so its age is not that of the list.
  const freshAt = [...instances.values()].flatMap(([row]) => row!.unread_cause === null && row!.part_key !== null ? readableTime(row!.fresh_at_epoch_ms) ?? [] : []);
  const lastReadingEpochMs = Math.min(nowEpochMs, safeCount(first.last_answer_at_epoch_ms, "last answer"));
  const observedAfterEpochMs = freshAt.reduce((oldest, epochMs) => Math.min(oldest, epochMs), lastReadingEpochMs);

  const tasks: ListedWorkTask[] = [];
  const unsupportedTasks: PublicUnsupportedTask[] = [];
  const unread: PublicUnreadInstance[] = [];
  const unnamedSinceEpochMs: number[] = [];
  const read = new Map<string, ReadingOfInstance>();
  const damaged = new Map<string, DiagnosedFailure>();
  // Reported again when more are lost.
  if (lostRecords > 0) damaged.set(`lost ${String(lostRecords)}`, new DiagnosedFailure(FailureDiagnosis.RecordsLost));
  for (const [row, ...others] of instances.values()) {
    try {
      const instance = decodeInstance([row!, ...others], nowEpochMs, observedAfterEpochMs);
      if ("unread" in instance) {
        unread.push(instance.unread);
        continue;
      }
      tasks.push(...instance.tasks);
      unsupportedTasks.push(...instance.unsupportedTasks);
      read.set(instance.hostingInstance.processInstanceId, instance);
    } catch (cause: unknown) {
      const hostingInstance = registeredInstance(row!);
      const sinceEpochMs = damagedSince(row!, nowEpochMs);
      if (hostingInstance === null) unnamedSinceEpochMs.push(sinceEpochMs);
      else unread.push({ hostingInstance, cause: UnreadCause.Unreadable, sinceEpochMs });
      const processInstanceId = storedKey(row!.process_instance_id);
      damaged.set(instanceKey(processInstanceId), leftOutTasks(processInstanceId, cause));
    }
  }
  const askedSince = everyInstanceAskedSince([...read.values()].map(({ askedEpochMs }) => askedEpochMs));
  return {
    deletedReadings: countOrZero(first.deleted_readings),
    actionHeads: { work: safeCount(first.work_action_head, "work action head"), operate: safeCount(first.operate_action_head, "operate action head") },
    instances: read,
    age: { openInstances: instances.size, lastReadingEpochMs, nowEpochMs, askedAtMs },
    read: {
      value: {
        tasks, unsupportedTasks, unread,
        ...(unnamedSinceEpochMs.length === 0 ? {} : { unnamedSinceEpochMs }),
        ...(lostRecords === 0 ? {} : { lostRecords }),
        ...(askedSince === null ? {} : { everyInstanceAskedSinceEpochMs: askedSince }),
      },
      freshness: { observedAfterEpochMs, nowEpochMs, maxAgeMs },
    },
    damaged,
  };
}

type DecodedInstance =
  | Readonly<{ unread: PublicUnreadInstance }>
  | ReadingOfInstance & Readonly<{ tasks: readonly ListedWorkTask[]; unsupportedTasks: readonly PublicUnsupportedTask[] }>;

/** One open instance from its rows, one for each task or a single one. Throws where they contradict each other. */
function decodeInstance(
  rows: readonly [SnapshotReadRow, ...SnapshotReadRow[]],
  nowEpochMs: number,
  observedAfterEpochMs: number,
): DecodedInstance {
  const [row] = rows;
  const place = positive(row.population_ordinal, "population ordinal");
  const registration = decodePostgresqlRegistration(row);
  const { instance: hostingInstance } = registration;
  if (row.unread_cause !== null) {
    if (row.task_json !== null) throw new UndecodableValueError("an instance that could not be read has a task");
    return { unread: { hostingInstance, cause: decodeUnreadCause(row.unread_cause, "stored unread cause"), sinceEpochMs: Math.min(nowEpochMs, safeCount(row.unread_since_epoch_ms, "unread since")) } };
  }
  if (row.fresh_at_epoch_ms === null || row.unsupported_tasks_json === null) {
    // Without a part the instance was read before the tasks were asked for, so it is read again.
    return { unread: row.fresh_at_epoch_ms !== null || row.unanswered_since_epoch_ms === null
      ? { hostingInstance, cause: UnreadCause.NotReadYet, sinceEpochMs: observedAfterEpochMs }
      : { hostingInstance, cause: UnreadCause.Unanswered, sinceEpochMs: Math.min(nowEpochMs, safeCount(row.unanswered_since_epoch_ms, "unanswered since")) } };
  }
  const beforeUpdate = row.schema_epoch === platformSchemaEpoch ? {} : { beforeUpdate: true } as const;
  const tasks = rows.filter(({ task_json: json }) => json !== null).map((taskRow) => ({ ...decodeSnapshotTask(taskRow, registration), place }));
  return {
    hostingInstance,
    readEpochMs: Math.min(nowEpochMs, safeCount(row.fresh_at_epoch_ms, "time of a reading")),
    askedEpochMs: safeCount(row.read_at_epoch_ms, "time of a question"),
    later: decodeLaterActions(row.later_actions),
    tasks,
    unsupportedTasks: decodeStoredUnsupportedTasks(row.unsupported_tasks_json).map((entry) => ({ hostingInstance, entry, ...beforeUpdate })),
  };
}

/** Which instance the rows are of that could not be read, as far as its registration still tells. Why is reported with its own cause. */
function registeredInstance(row: SnapshotReadRow): PublicUnreadInstance["hostingInstance"] | null {
  try {
    return decodePostgresqlRegistration(row).instance;
  } catch {
    return null;
  }
}

/** What was reported of an instance, apart from what was reported of lost records. */
function instanceKey(processInstanceId: string): string {
  return `instance ${processInstanceId}`;
}

/** The key that the rows of an instance are stored under, for the log: its bytes in hexadecimal digits where they are no text. */
export function storedKey(key: unknown): string {
  try {
    return decodePostgresqlWorkText(key, "process_instance_id");
  } catch {
    return `bytes ${Buffer.from(key as Uint8Array).toString("hex")}`;
  }
}

/** The first failed reading where recovery noted one, or else the reading whose stored result is damaged. */
function damagedSince(row: SnapshotReadRow, nowEpochMs: number): number {
  return Math.min(nowEpochMs, readableTime(row.unread_since_epoch_ms) ?? readableTime(row.read_at_epoch_ms) ?? nowEpochMs);
}

/** A stored time as far as it can be read; whoever needs it to be sound decodes it where a damaged one leaves out its instance alone. */
function readableTime(value: unknown): number | null {
  try {
    return value === null ? null : safeCount(value, "stored time");
  } catch {
    return null;
  }
}

/** The columns of one stored task and its claim. */
export type SnapshotTaskRow = PostgresqlRow & Readonly<{
  task_process_instance_id: unknown;
  element_id: unknown;
  activation: unknown;
  task_json: unknown;
  structured_task_json: unknown;
  worklist_priority: unknown;
  claim_generation: unknown;
  actor_id: unknown;
}>;

/** Decodes one stored task of the instance registered as `registration`, and refuses columns that contradict each other. */
export function decodeSnapshotTask(row: SnapshotTaskRow, registration: SystemWorkTask["registration"]): SystemWorkTask {
  const task = decodeStoredOpenWorkTask(row.task_json, registration.instance);
  if (decodePostgresqlWorkText(
    row.task_process_instance_id,
    "snapshot task process_instance_id",
  ) !== task.id.processInstanceId ||
      decodePostgresqlWorkText(row.element_id, "snapshot task element_id") !== task.id.elementId ||
      positive(row.activation, "snapshot task activation") !== task.id.activation) {
    throw new UndecodableValueError("snapshot task disagrees with redundant columns");
  }
  const structuredTask = decodeStoredStructuredTask(row.structured_task_json, { registration, task });
  if ((structuredTask?.taskDefinition.worklistPriority ?? null) !== nullableNumber(row.worklist_priority)) {
    throw new UndecodableValueError("snapshot priority disagrees with structured task");
  }
  const storedClaim = row.claim_generation === null
    ? unclaimed
    : decodePostgresqlClaim(row);
  return { registration, task, storedClaim, structuredTask };
}

function safeCount(value: unknown, label: string): number {
  return requireNonnegativeSafeInteger(numeric(value), label);
}

function positive(value: unknown, label: string): number {
  return requirePositiveSafeInteger(numeric(value), label);
}

function countOrZero(value: unknown): number {
  return value === null ? 0 : safeCount(value, "stored count");
}

function nullableNumber(value: unknown): number | null {
  if (value === null) return null;
  return safeCount(value, "worklist priority");
}

type SnapshotReadRow = SnapshotTaskRow & Readonly<{
  now_epoch_ms: unknown;
  has_begun: unknown;
  last_answer_at_epoch_ms: unknown;
  deleted_readings: unknown;
  work_action_head: unknown;
  operate_action_head: unknown;
  population_head: unknown;
  registration_count: unknown;
  lost_records: unknown;
  population_ordinal: unknown;
  read_at_epoch_ms: unknown;
  unanswered_since_epoch_ms: unknown;
  schema_epoch: unknown;
  fresh_at_epoch_ms: unknown;
  later_actions: unknown;
  part_key: unknown;
  unsupported_tasks_json: unknown;
  unread_cause: unknown;
  unread_since_epoch_ms: unknown;
}>;
