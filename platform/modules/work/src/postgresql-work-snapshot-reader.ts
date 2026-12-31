import { decodeUnreadCause, DiagnosedFailure, FailureDiagnosis, publicAgedReadings, UnreadCause } from "@bpmn-lean/platform-contracts";
import type { ProjectionRead, PublicUnreadInstance, PublicUnsupportedTask } from "@bpmn-lean/platform-contracts";
import type {
  PostgresqlRow,
  PostgresqlRuntime,
} from "@bpmn-lean/platform-postgresql-runtime";
import { SharedReading } from "@bpmn-lean/platform-postgresql-runtime/shared-reading";
import { decodeLaterActions, endsInstance, laterActionsByInstanceSql, laterActionsSql, onlyCompletesTasks } from "@bpmn-lean/platform-recovery-runtime";
import type { LaterAction } from "@bpmn-lean/platform-recovery-runtime";

import { auditHeadSql, finishedSinceSql, finishedTask } from "./postgresql-finished-tasks.js";
import {
  decodePostgresqlClaim,
  decodePostgresqlRegistration,
  decodePostgresqlWorkText,
  numeric,
} from "./postgresql-work-values.js";
import { requireMaximumAge } from "./postgresql-work-snapshot-generation.js";
import type { SystemWorkSnapshot, SystemWorkTask } from "./work-service.js";
import { WorkSnapshotUnavailableError } from "./work-service.js";
import {
  decodeStoredOpenWorkTask,
  decodeStoredStructuredTask,
  decodeStoredUnsupportedTasks,
} from "./work-task-projection.js";
import {
  requireNonnegativeSafeInteger,
  requirePositiveSafeInteger,
  sameJson,
} from "./work-repository-values.js";

export type PostgresqlWorkSnapshotReaderOptions = Readonly<{
  runtime: PostgresqlRuntime;
  /** The age from which on the list says how old it is. No age takes it away. */
  maxAgeMs: number;
  /** Told once when the stored state of an instance begins to be unreadable, because the list itself goes on. */
  reportUnread(failure: DiagnosedFailure): void;
  /** For how long after it ended one reading serves everybody who looks. Without it each look reads for itself. */
  sharedForMs?: number;
}>;

/**
 * Reads the open tasks from one PostgreSQL statement snapshot: from the last complete generation, and before there is one
 * from the generation that is being built. Neither the number of instances nor the age of a reading takes the list away.
 *
 * What is open is decided by the registrations as this statement sees them, not as the generation found them: an instance
 * that ended since is not delivered. Every other one is either read or told as missing, never left out unnoticed: one that
 * the generation has not come to as not read yet, and one whose stored rows are damaged as unreadable, whose damage takes
 * no other from the list. Closed is final, so an open registration whose item says closed is such damage. Registrations that
 * are gone are counted, since the population head says how many there were. Only where rows of the generation itself are
 * gone there is no list until the next one is complete.
 *
 * An action that the engine committed after an instance was read makes that reading out of date (`laterActionsSql`). What was read
 * stays in the list, except after a Cancel, which leaves nothing open; and the instance is told as well, since it can have more by now.
 *
 * Checking what is stored takes the server's one thread long where much is open, so looks can share a reading. Whoever gets
 * one that began earlier gets it with the claims of now and without what has ended or was completed since, by a statement of
 * their own that brings only these: what somebody just claimed, gave up or completed is right at the next look, at whichever server.
 * What is shared is the same for everybody. Who may see what of it is decided after it, for each look.
 */
export class PostgresqlWorkSnapshotReader {
  readonly #options: PostgresqlWorkSnapshotReaderOptions;
  /** The instances whose damage has been reported and lasts, by their place in the population. */
  #reported: ReadonlySet<string> = new Set();
  readonly #shared: SharedReading<DecodedRead> | null;

  constructor(options: PostgresqlWorkSnapshotReaderOptions) {
    requireMaximumAge(options.maxAgeMs);
    this.#options = options;
    this.#shared = options.sharedForMs === undefined ? null : new SharedReading(async () => await this.#readAll(), options.sharedForMs);
  }

  async read(): Promise<ProjectionRead<SystemWorkSnapshot>> {
    if (this.#shared === null) return withLaterActions(await this.#readAll());
    const { value, isEarlier } = await this.#shared.look();
    if (!isEarlier) return withLaterActions(value);
    const { rows } = await this.#options.runtime.query<ChangeRow>({ text: changesSql, values: [value.auditHead] });
    return withLaterActions(withChanges(value, rows) ?? await this.#shared.renew());
  }

  async #readAll(): Promise<DecodedRead> {
    const result = await this.#options.runtime.query<SnapshotReadRow>({
      text: workSnapshotReadSql,
    });
    try {
      const decoded = decodeRead(result.rows, this.#options.maxAgeMs);
      for (const [key, failure] of decoded.damaged) if (!this.#reported.has(key)) this.#options.reportUnread(failure);
      this.#reported = new Set(decoded.damaged.keys());
      return decoded;
    } catch (error: unknown) {
      throw error instanceof WorkSnapshotUnavailableError ? error : new WorkSnapshotUnavailableError(error);
    }
  }
}

const itemsTable = "bpmn_platform.work_snapshot_generation_items";
const servedGenerationSql = `(
  SELECT COALESCE(completed_generation, building_generation) FROM bpmn_platform.work_snapshot_control WHERE singleton = true
)`;

const workSnapshotReadSql = `
  WITH statement_clock AS MATERIALIZED (
    SELECT
      captured.observed_now,
      floor(extract(epoch FROM captured.observed_now) * 1000)::bigint AS now_epoch_ms
    FROM (SELECT clock_timestamp() AS observed_now) AS captured
  ),
  open_items AS MATERIALIZED (
    SELECT item.population_ordinal, item.process_instance_id
    FROM bpmn_platform.work_snapshot_control AS control
    JOIN bpmn_platform.work_snapshot_generation_items AS item
      ON item.generation = COALESCE(control.completed_generation, control.building_generation)
    LEFT JOIN bpmn_platform.work_processes AS process
      ON process.process_instance_id = item.process_instance_id
    WHERE control.singleton = true
      AND process.observation IS DISTINCT FROM 'closed'
  ),
  not_read_yet AS MATERIALIZED (
    SELECT process.population_ordinal, process.process_instance_id
    FROM bpmn_platform.work_snapshot_control AS control
    JOIN bpmn_platform.work_processes AS process
      ON process.observation IN ('active', 'indeterminate')
    WHERE control.singleton = true
      AND NOT EXISTS (
        SELECT 1 FROM bpmn_platform.work_snapshot_generation_items AS covering
        WHERE covering.generation = COALESCE(control.completed_generation, control.building_generation)
          AND covering.population_ordinal = process.population_ordinal
      )
  ),
  context AS MATERIALIZED (
    SELECT
      clock.now_epoch_ms,
      ${auditHeadSql} AS audit_head,
      control.population_head,
      generation.generation AS served_generation,
      generation.target_population_head,
      generation.completed_at,
      (SELECT count(*) FROM open_items) AS open_item_count,
      (SELECT count(*) FROM not_read_yet) AS not_read_yet_count,
      (SELECT count(*) FROM bpmn_platform.work_processes) AS registration_count,
      (SELECT work_records FROM bpmn_platform.lost_instance_records) AS lost_records,
      (SELECT count(*) FROM bpmn_platform.work_snapshot_tasks AS counted
        JOIN open_items ON open_items.process_instance_id = counted.process_instance_id
        WHERE counted.generation = generation.generation) AS task_count,
      (SELECT min(counted.observed_at)
        FROM bpmn_platform.work_snapshot_generation_items AS counted
        WHERE counted.generation = generation.generation) AS observed_after_at,
      (SELECT max(counted.observed_at)
        FROM bpmn_platform.work_snapshot_generation_items AS counted
        WHERE counted.observed_at <= clock.observed_now) AS last_reading_at,
      (
        generation.target_population_head <= control.population_head
        AND (SELECT count(*) FROM bpmn_platform.work_snapshot_generation_items AS counted
          WHERE counted.generation = generation.generation) + generation.closed_count = generation.materialized_through
        AND (SELECT count(*) FROM bpmn_platform.work_snapshot_generation_items AS counted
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
    LEFT JOIN bpmn_platform.work_snapshot_control AS control
      ON control.singleton = true
    LEFT JOIN bpmn_platform.work_snapshot_generations AS generation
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
    item.expected_public_instance_json,
    item.expected_work_locator,
    item.expected_observation,
    item.state AS item_state,
    item.observed_at AS item_observed_at,
    item.unsupported_tasks_json,
    item.unread_cause,
    item.unread_since_at,
    later.later_actions,
    process.process_instance_id,
    process.public_instance_json,
    process.work_locator,
    process.observation,
    process.population_ordinal AS current_population_ordinal,
    task.task_process_instance_id,
    task.element_id,
    task.activation,
    task.task_json,
    task.structured_task_json,
    task.worklist_priority,
    claim.claim_generation,
    claim.actor_id
  FROM context
  LEFT JOIN told
    ON context.sound
  LEFT JOIN bpmn_platform.work_snapshot_generation_items AS item
    ON item.generation = context.served_generation
      AND item.population_ordinal = told.population_ordinal
  LEFT JOIN (${laterActionsByInstanceSql(itemsTable, servedGenerationSql)}) AS later
    ON later.process_instance_id = item.process_instance_id
  LEFT JOIN bpmn_platform.work_processes AS process
    ON process.process_instance_id = told.process_instance_id
  LEFT JOIN bpmn_platform.work_snapshot_tasks AS task
    ON task.generation = context.served_generation
      AND task.process_instance_id = item.process_instance_id
  LEFT JOIN bpmn_platform.work_claims AS claim
    ON claim.hosting_process_instance_id = task.process_instance_id
      AND claim.task_process_instance_id = task.task_process_instance_id
      AND claim.element_id = task.element_id
      AND claim.activation = task.activation
  ORDER BY
    told.population_ordinal ASC,
    task.worklist_priority DESC NULLS LAST,
    task.task_process_instance_id ASC,
    task.element_id ASC,
    task.activation ASC
`;

/**
 * What can have changed in a reading without a new generation: which of its instances have ended, who has claimed a
 * task, which were completed after it began, and what was done with an instance after that was read.
 * There is a row without an instance where nothing did.
 */
const changesSql = `
  WITH served AS MATERIALIZED (
    SELECT COALESCE(completed_generation, building_generation) AS generation
    FROM bpmn_platform.work_snapshot_control
    WHERE singleton = true
  )
  SELECT served.generation AS served_generation, changed.*
  FROM served
  LEFT JOIN LATERAL (
    SELECT item.process_instance_id, NULL::bytea AS task_process_instance_id, NULL::bytea AS element_id, NULL::bigint AS activation,
      NULL::bigint AS claim_generation, NULL::bytea AS actor_id, NULL::text AS event_json, NULL::text AS action_kind
    FROM bpmn_platform.work_snapshot_generation_items AS item
    JOIN bpmn_platform.work_processes AS process
      ON process.process_instance_id = item.process_instance_id AND process.observation = 'closed'
    WHERE item.generation = served.generation
    UNION ALL
    SELECT task.process_instance_id, task.task_process_instance_id, task.element_id, task.activation,
      claim.claim_generation, claim.actor_id, NULL, NULL
    FROM bpmn_platform.work_snapshot_tasks AS task
    JOIN bpmn_platform.work_claims AS claim
      ON claim.hosting_process_instance_id = task.process_instance_id
        AND claim.task_process_instance_id = task.task_process_instance_id
        AND claim.element_id = task.element_id
        AND claim.activation = task.activation
    WHERE task.generation = served.generation
    UNION ALL
    SELECT NULL, NULL, NULL, NULL, NULL, NULL, finished.event_json, NULL
    FROM (${finishedSinceSql("$1")}) AS finished
    UNION ALL
    SELECT later.process_instance_id, NULL, NULL, NULL, NULL, NULL, NULL, later.action_kind
    FROM (${laterActionsSql(itemsTable, servedGenerationSql)}) AS later
  ) AS changed ON true
`;

type ChangeRow = PostgresqlRow & Readonly<{
  served_generation: unknown;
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
 * The reading with the claims of `rows` and without what ended or was completed, or `null` where only a new reading can tell: they are of
 * another generation, or a claim was damaged since, which a reading tells of its instance.
 */
function withChanges(earlier: DecodedRead, rows: readonly ChangeRow[]): DecodedRead | null {
  const { read, generation } = earlier;
  if (String(rows[0]?.served_generation) !== generation) return null;
  const { value } = read;
  const later = new Map<string, LaterAction[]>();
  const ended = new Set<string>();
  const finished = new Set<string>();
  const claims = new Map<string, SystemWorkTask["claim"]>();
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
    } catch {
      // A reading that knows of the damage has no task of the instance. Reading again for each look would help nobody.
      if (value.tasks.some(({ registration }) => registration.instance.processInstanceId === hosting)) return null;
    }
  }
  const isOpen = (instance: PublicUnreadInstance["hostingInstance"]) => !ended.has(instance.processInstanceId);
  return {
    ...earlier,
    instances: new Map([...earlier.instances].filter(([, { hostingInstance }]) => isOpen(hostingInstance)).map(([id, instance]) => [id, { ...instance, later: later.get(id) ?? [] }])),
    read: {
      ...read,
      value: {
        ...value,
        tasks: value.tasks.flatMap((item) => {
          const key = claimKey(item.registration.instance.processInstanceId, item.task.id);
          return isOpen(item.registration.instance) && !finished.has(key) ? [{ ...item, claim: claims.get(key) ?? unclaimed }] : [];
        }),
        unsupportedTasks: value.unsupportedTasks.filter(({ hostingInstance }) => isOpen(hostingInstance)),
        unread: value.unread.filter(({ hostingInstance }) => isOpen(hostingInstance)),
      },
    },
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

const unclaimed: SystemWorkTask["claim"] = { claimGeneration: 0, claim: null };

type DecodedRead = Readonly<{
  generation: string;
  auditHead: number;
  read: ProjectionRead<SystemWorkSnapshot>;
  /** The open instances that were read, by their id. */
  instances: ReadonlyMap<string, ReadingOfInstance>;
  damaged: ReadonlyMap<string, DiagnosedFailure>;
}>;

type ReadingOfInstance = Readonly<{ hostingInstance: PublicUnreadInstance["hostingInstance"]; readEpochMs: number; later: readonly LaterAction[] }>;

function decodeRead(rows: readonly SnapshotReadRow[], maxAgeMs: number): DecodedRead {
  const first = rows[0];
  // Before recovery has begun a first generation there is nothing to tell of any instance. That is no failure to report.
  if (first === undefined || first.served_generation === null) throw new WorkSnapshotUnavailableError();
  const populationHead = safeCount(first.population_head, "population head");
  if (first.sound !== true) throw new TypeError("snapshot generation lacks rows");
  if (safeCount(first.registration_count, "registration count") > populationHead) throw new TypeError("more instances are registered than the population head says");
  const lostRecords = safeCount(first.lost_records, "lost records");
  const nowEpochMs = safeCount(first.now_epoch_ms, "statement clock");
  const observedAfterEpochMs = Math.min(nowEpochMs, first.observed_after_at !== null
    ? epochMs(first.observed_after_at, "observed after")
    // A generation that asked for nobody holds ended instances only, which stay ended: only what came since makes it older.
    : first.completed_at !== null && safeCount(first.target_population_head, "target population head") < populationHead
      ? epochMs(first.completed_at, "completed")
      : nowEpochMs);

  const instances = new Map<number, SnapshotReadRow[]>();
  for (const row of rows) {
    if (row.told_population_ordinal === null) continue;
    const ordinal = positive(row.told_population_ordinal, "told population ordinal");
    const known = instances.get(ordinal);
    if (known === undefined) instances.set(ordinal, [row]);
    else known.push(row);
  }
  const openInstances = safeCount(first.open_item_count, "open item count") + safeCount(first.not_read_yet_count, "not read yet count");
  if (instances.size !== openInstances ||
      rows.filter(({ task_json: json }) => json !== null).length !== safeCount(first.task_count, "task count")) {
    throw new TypeError("snapshot row coverage is incomplete");
  }

  const tasks: SystemWorkTask[] = [];
  const unsupportedTasks: PublicUnsupportedTask[] = [];
  const unread: PublicUnreadInstance[] = [];
  const unnamedSinceEpochMs: number[] = [];
  const read = new Map<string, ReadingOfInstance>();
  const damaged = new Map<string, DiagnosedFailure>();
  // Reported again when more are lost.
  if (lostRecords > 0) damaged.set(`lost ${String(lostRecords)}`, new DiagnosedFailure(FailureDiagnosis.RecordsLost));
  for (const [ordinal, [row, ...others]] of instances) {
    try {
      const instance = decodeInstance([row!, ...others], ordinal, nowEpochMs, observedAfterEpochMs);
      if ("unread" in instance) {
        unread.push(instance.unread);
        continue;
      }
      tasks.push(...instance.tasks);
      unsupportedTasks.push(...instance.unsupportedTasks);
      read.set(instance.hostingInstance.processInstanceId, instance);
    } catch (cause: unknown) {
      const hostingInstance = damagedInstance(row!);
      const sinceEpochMs = damagedSince(row!, nowEpochMs);
      if (hostingInstance === null) unnamedSinceEpochMs.push(sinceEpochMs);
      else unread.push({ hostingInstance, cause: UnreadCause.Unreadable, sinceEpochMs });
      damaged.set(String(ordinal), new DiagnosedFailure(FailureDiagnosis.OpenTasksUnreadable, {
        ...(hostingInstance === null ? {} : { processInstanceId: hostingInstance.processInstanceId }), cause,
      }));
    }
  }
  const aged = publicAgedReadings([...read.values()].map(({ readEpochMs }) => readEpochMs), {
    openInstances,
    lastReadingEpochMs: first.last_reading_at === null ? observedAfterEpochMs : epochMs(first.last_reading_at, "last reading"),
    nowEpochMs, maxAgeMs,
  });
  return {
    generation: String(first.served_generation),
    auditHead: safeCount(first.audit_head, "audit head"),
    instances: read,
    read: {
      value: {
        tasks, unsupportedTasks, unread,
        ...(unnamedSinceEpochMs.length === 0 ? {} : { unnamedSinceEpochMs }),
        ...(lostRecords === 0 ? {} : { lostRecords }),
        ...(aged === null ? {} : { aged }),
      },
      freshness: { observedAfterEpochMs, maxAgeMs },
    },
    damaged,
  };
}

type DecodedInstance =
  | Readonly<{ unread: PublicUnreadInstance }>
  | ReadingOfInstance & Readonly<{ tasks: readonly SystemWorkTask[]; unsupportedTasks: readonly PublicUnsupportedTask[] }>;

/** One open instance from its rows, one for each task or a single one. Throws where they contradict each other. */
function decodeInstance(
  rows: readonly [SnapshotReadRow, ...SnapshotReadRow[]],
  ordinal: number,
  nowEpochMs: number,
  observedAfterEpochMs: number,
): DecodedInstance {
  const [row] = rows;
  const current = decodePostgresqlRegistration(row);
  if (positive(row.current_population_ordinal, "current population ordinal") !== ordinal || current.observation === "closed") {
    throw new TypeError("snapshot registration contradicts its place");
  }
  const notReadYet = (): DecodedInstance =>
    ({ unread: { hostingInstance: current.instance, cause: UnreadCause.NotReadYet, sinceEpochMs: observedAfterEpochMs } });
  if (row.not_read_yet === true) {
    if (row.item_state !== null) throw new TypeError("a registration that is not read yet has an item");
    return notReadYet();
  }
  const expected = decodePostgresqlRegistration({
    process_instance_id: row.item_process_instance_id,
    public_instance_json: row.expected_public_instance_json,
    work_locator: row.expected_work_locator,
    observation: row.expected_observation,
  });
  const succeeded = row.item_state === "succeeded";
  if (!sameJson(expected.instance, current.instance) ||
      expected.locator !== current.locator ||
      // An answer given to the next generation changes what is known of an instance that is unread in this one.
      (succeeded ? expected.observation !== current.observation : expected.observation === "closed")) {
    throw new TypeError("snapshot registration identity drifted");
  }
  if (!succeeded) {
    if (row.task_json !== null) throw new TypeError("unread snapshot item holds a task");
    if (row.item_state === "pending" && row.unread_cause === null) return notReadYet();
    return { unread: decodeUnread(row, current.instance, nowEpochMs) };
  }
  if (row.item_observed_at === null) throw new TypeError("nonterminal snapshot item lacks a Product 1 observation");
  const readEpochMs = epochMs(row.item_observed_at, "snapshot item observation");
  if (readEpochMs > nowEpochMs) throw new TypeError("snapshot item timestamp is in the future");
  const tasks = rows.filter(({ task_json: json }) => json !== null).map((taskRow) => decodeSnapshotTask(taskRow, current));
  if (new Set(tasks.map(({ task }) => JSON.stringify(task.id))).size !== tasks.length) {
    throw new TypeError("snapshot task identity is duplicated");
  }
  return {
    hostingInstance: current.instance,
    readEpochMs,
    later: decodeLaterActions(row.later_actions),
    tasks,
    unsupportedTasks: decodeStoredUnsupportedTasks(row.unsupported_tasks_json).map((entry) => ({ hostingInstance: current.instance, entry })),
  };
}

/** Which instance the damaged rows are of, as far as its registration or the copy of it in the item still tells. */
function damagedInstance(row: SnapshotReadRow): PublicUnreadInstance["hostingInstance"] | null {
  for (const registration of [row, {
    process_instance_id: row.item_process_instance_id,
    public_instance_json: row.expected_public_instance_json,
    work_locator: row.expected_work_locator,
    observation: row.expected_observation,
  }]) {
    try {
      return decodePostgresqlRegistration(registration).instance;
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
    throw new TypeError("snapshot task disagrees with redundant columns");
  }
  const structuredTask = decodeStoredStructuredTask(row.structured_task_json, { registration, task });
  if ((structuredTask?.taskDefinition.worklistPriority ?? null) !== nullableNumber(row.worklist_priority)) {
    throw new TypeError("snapshot priority disagrees with structured task");
  }
  const claim = row.claim_generation === null
    ? unclaimed
    : decodePostgresqlClaim(row);
  return { registration, task, claim, structuredTask };
}

function decodeUnread(
  row: SnapshotReadRow,
  hostingInstance: PublicUnreadInstance["hostingInstance"],
  nowEpochMs: number,
): PublicUnreadInstance {
  const cause = decodeUnreadCause(row.unread_cause, "stored unread cause");
  const sinceEpochMs = epochMs(row.unread_since_at, "unread since");
  if (sinceEpochMs > nowEpochMs || row.unsupported_tasks_json !== "[]" ||
      (row.item_observed_at !== null && cause !== UnreadCause.Unreadable)) {
    throw new TypeError("unread snapshot item contradicts itself");
  }
  return { hostingInstance, cause, sinceEpochMs };
}

function safeCount(value: unknown, label: string): number {
  return requireNonnegativeSafeInteger(numeric(value), label);
}

function positive(value: unknown, label: string): number {
  return requirePositiveSafeInteger(numeric(value), label);
}

function nullableNumber(value: unknown): number | null {
  if (value === null) return null;
  return safeCount(value, "worklist priority");
}

function epochMs(value: unknown, label: string): number {
  if (!(value instanceof Date) || !Number.isSafeInteger(value.getTime())) {
    throw new TypeError(`${label} must be a PostgreSQL timestamp`);
  }
  return value.getTime();
}

type SnapshotReadRow = SnapshotTaskRow & Readonly<{
  now_epoch_ms: unknown;
  population_head: unknown;
  served_generation: unknown;
  target_population_head: unknown;
  completed_at: unknown;
  open_item_count: unknown;
  not_read_yet_count: unknown;
  registration_count: unknown;
  lost_records: unknown;
  audit_head: unknown;
  task_count: unknown;
  observed_after_at: unknown;
  last_reading_at: unknown;
  sound: unknown;
  told_population_ordinal: unknown;
  not_read_yet: unknown;
  item_population_ordinal: unknown;
  item_process_instance_id: unknown;
  expected_public_instance_json: unknown;
  expected_work_locator: unknown;
  expected_observation: unknown;
  item_state: unknown;
  item_observed_at: unknown;
  unsupported_tasks_json: unknown;
  unread_cause: unknown;
  unread_since_at: unknown;
  later_actions: unknown;
  process_instance_id: unknown;
  public_instance_json: unknown;
  work_locator: unknown;
  observation: unknown;
  current_population_ordinal: unknown;
}>;
