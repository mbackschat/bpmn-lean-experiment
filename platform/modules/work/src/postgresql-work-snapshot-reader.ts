import { decodeUnreadCause, UnreadCause } from "@bpmn-lean/platform-contracts";
import type { ListCeiling, ProjectionRead, PublicUnreadInstance, PublicUnsupportedTask } from "@bpmn-lean/platform-contracts";
import type {
  PostgresqlRow,
  PostgresqlRuntime,
} from "@bpmn-lean/platform-postgresql-runtime";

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
  maxAgeMs: number;
  maxProcesses: number;
  maxTasks: number;
}>;

/**
 * Reads and proves one complete Work generation from one PostgreSQL statement snapshot. A generation is complete when
 * every item is settled; one that settled as unread is delivered as missing and never as an instance without tasks.
 *
 * What is open, and so what is delivered and what both ceilings count, is decided by the registrations as this statement
 * sees them, not as the generation found them: an instance that ended since is neither delivered nor counted. The reverse
 * cannot happen, because closed is final, so an open registration whose item says closed is damage, and so is one without
 * an item that was there when the generation took its target. Every registration is counted and every open one looked up,
 * so none is left out unnoticed: one that came after the target is delivered as not read yet and counts toward the ceiling.
 */
export class PostgresqlWorkSnapshotReader {
  readonly #options: PostgresqlWorkSnapshotReaderOptions;

  constructor(options: PostgresqlWorkSnapshotReaderOptions) {
    requireMaximumAge(options.maxAgeMs);
    requirePositive(options.maxProcesses, "Work snapshot Process ceiling");
    requirePositive(options.maxTasks, "Work snapshot task ceiling");
    this.#options = options;
  }

  async read(): Promise<ProjectionRead<SystemWorkSnapshot>> {
    const result = await this.#options.runtime.query<SnapshotReadRow>({
      text: workSnapshotReadSql,
      values: [
        this.#options.maxAgeMs,
        this.#options.maxProcesses,
        this.#options.maxTasks,
      ],
    });
    try {
      return decodeRead(result.rows, this.#options);
    } catch (error: unknown) {
      throw error instanceof WorkSnapshotUnavailableError ? error : new WorkSnapshotUnavailableError(error);
    }
  }
}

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
      ON item.generation = control.completed_generation
    LEFT JOIN bpmn_platform.work_processes AS process
      ON process.process_instance_id = item.process_instance_id
    WHERE control.singleton = true
      AND process.observation IS DISTINCT FROM 'closed'
  ),
  not_read_yet AS MATERIALIZED (
    SELECT process.population_ordinal, process.process_instance_id
    FROM bpmn_platform.work_snapshot_control AS control
    JOIN bpmn_platform.work_snapshot_generations AS generation
      ON generation.generation = control.completed_generation
    JOIN bpmn_platform.work_processes AS process
      ON process.population_ordinal > generation.target_population_head
    WHERE control.singleton = true
      AND process.observation <> 'closed'
  ),
  context AS MATERIALIZED (
    SELECT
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
      (SELECT count(*) FROM bpmn_platform.work_snapshot_generation_items AS counted
        WHERE counted.generation = generation.generation) AS item_count,
      (SELECT count(*) FROM open_items) AS open_item_count,
      (SELECT count(*) FROM not_read_yet) AS not_read_yet_count,
      (SELECT count(*) FROM bpmn_platform.work_processes) AS registration_count,
      (SELECT count(*) FROM bpmn_platform.work_processes AS process
        WHERE process.observation IN ('active', 'indeterminate')) AS open_registration_count,
      (SELECT count(*) FROM bpmn_platform.work_processes AS process
        WHERE process.observation IN ('active', 'indeterminate')
          AND process.population_ordinal <= generation.target_population_head AND NOT EXISTS (
          SELECT 1 FROM bpmn_platform.work_snapshot_generation_items AS covering
          WHERE covering.generation = generation.generation
            AND covering.population_ordinal = process.population_ordinal
            AND covering.process_instance_id = process.process_instance_id
        )) AS uncovered_count,
      (SELECT count(*) FROM bpmn_platform.work_snapshot_generation_items AS counted
        WHERE counted.generation = generation.generation
          AND counted.expected_observation = 'closed'
          AND counted.unsupported_tasks_json <> '[]')
        + (SELECT count(*) FROM bpmn_platform.work_snapshot_tasks AS counted
          JOIN bpmn_platform.work_snapshot_generation_items AS emptied
            ON emptied.generation = counted.generation
              AND emptied.process_instance_id = counted.process_instance_id
          WHERE counted.generation = generation.generation
            AND emptied.expected_observation = 'closed') AS closed_content_count,
      (SELECT count(*) FROM bpmn_platform.work_snapshot_generation_items AS counted
        WHERE counted.generation = generation.generation
          AND counted.state IN ('succeeded', 'unread')) AS actual_settled_count,
      (SELECT count(*) FROM bpmn_platform.work_snapshot_tasks AS counted
        JOIN open_items ON open_items.process_instance_id = counted.process_instance_id
        WHERE counted.generation = generation.generation) AS task_count,
      (SELECT min(counted.observed_at)
        FROM bpmn_platform.work_snapshot_generation_items AS counted
        WHERE counted.generation = generation.generation
          AND counted.observed_at IS NOT NULL) AS actual_observed_after_at,
      (
        control.singleton = true
        AND control.completed_generation IS NOT NULL
        AND generation.state = 'completed'
        AND generation.completed_at <= clock.observed_now
        AND generation.target_population_head <= control.population_head
        AND generation.materialized_through = generation.target_population_head
        AND generation.succeeded_count = generation.target_population_head
        AND (SELECT count(*) FROM bpmn_platform.work_snapshot_generation_items AS counted
          WHERE counted.generation = generation.generation) + generation.closed_count = generation.target_population_head
        AND (SELECT count(*) FROM bpmn_platform.work_snapshot_generation_items AS counted
          WHERE counted.generation = generation.generation
            AND counted.state IN ('succeeded', 'unread')) + generation.closed_count = generation.target_population_head
        AND generation.observed_after_at IS NOT DISTINCT FROM (
          SELECT min(counted.observed_at)
          FROM bpmn_platform.work_snapshot_generation_items AS counted
          WHERE counted.generation = generation.generation
            AND counted.observed_at IS NOT NULL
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
        SELECT 1 FROM bpmn_platform.work_snapshot_generation_items AS answered
        WHERE answered.observed_at <= clock.observed_now
          AND clock.observed_now - answered.observed_at <= ($1::bigint * interval '1 millisecond')
      ) AS engine_answers
    FROM statement_clock AS clock
    LEFT JOIN bpmn_platform.work_snapshot_control AS control
      ON control.singleton = true
    LEFT JOIN bpmn_platform.work_snapshot_generations AS generation
      ON generation.generation = control.completed_generation
  ),
  judged AS MATERIALIZED (
    SELECT context.*, (context.sound AND context.open_item_count + context.not_read_yet_count <= $2 AND context.task_count <= $3) AS valid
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
    item.expected_public_instance_json,
    item.expected_work_locator,
    item.expected_observation,
    item.state AS item_state,
    item.observed_at AS item_observed_at,
    item.unsupported_tasks_json,
    item.unread_cause,
    item.unread_since_at,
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
  FROM judged
  LEFT JOIN told
    ON judged.valid
  LEFT JOIN bpmn_platform.work_snapshot_generation_items AS item
    ON item.generation = judged.completed_generation
      AND item.population_ordinal = told.population_ordinal
  LEFT JOIN bpmn_platform.work_processes AS process
    ON process.process_instance_id = told.process_instance_id
  LEFT JOIN bpmn_platform.work_snapshot_tasks AS task
    ON task.generation = judged.completed_generation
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

function decodeRead(
  rows: readonly SnapshotReadRow[],
  { maxAgeMs, maxProcesses, maxTasks }: PostgresqlWorkSnapshotReaderOptions,
): ProjectionRead<SystemWorkSnapshot> {
  const first = rows[0];
  // The statement itself found no complete, fresh generation. That is an ordinary state, not a failure to report.
  if (first === undefined) throw new WorkSnapshotUnavailableError();
  if (first.valid !== true) throw new WorkSnapshotUnavailableError(undefined, exceededCeiling(first, maxProcesses, maxTasks));
  const nowEpochMs = safeCount(first.now_epoch_ms, "statement clock");
  const populationHead = safeCount(first.population_head, "population head");
  const target = safeCount(first.target_population_head, "target population head");
  const completedGeneration = positive(first.completed_generation, "completed generation");
  // Instances already closed when the generation came to them have no item, only their number.
  const closedCount = safeCount(first.closed_count, "closed count");
  if (first.generation_state !== "completed" ||
      target > populationHead ||
      safeCount(first.materialized_through, "materialized through") !== target ||
      safeCount(first.succeeded_count, "succeeded count") !== target ||
      safeCount(first.item_count, "item count") + closedCount !== target ||
      safeCount(first.actual_settled_count, "actual settled count") + closedCount !== target ||
      safeCount(first.registration_count, "registration count") !== populationHead ||
      safeCount(first.uncovered_count, "uncovered count") !== 0) {
    throw new TypeError("snapshot generation is incomplete");
  }
  const taskCount = safeCount(first.task_count, "task count");
  if (taskCount > maxTasks) throw new TypeError("snapshot task ceiling exceeded");
  const observedAfterEpochMs = first.actual_observed_after_at !== null
    ? epochMs(first.actual_observed_after_at, "observed after")
    : target < populationHead ? epochMs(first.completed_at, "completed") : nowEpochMs;
  if (observedAfterEpochMs > nowEpochMs ||
      nowEpochMs - observedAfterEpochMs > maxAgeMs) {
    throw new TypeError("snapshot freshness expired");
  }

  if (safeCount(first.closed_content_count, "closed content count") !== 0) {
    throw new TypeError("snapshot holds content of a closed registration");
  }
  // A registration closed by now contributes no task and is not read: the read costs what is open, not what ever ran.
  const openItems = safeCount(first.open_item_count, "open item count");
  const notReadYet = safeCount(first.not_read_yet_count, "not read yet count");
  if (openItems + notReadYet === 0) {
    if (rows.length !== 1 || first.item_population_ordinal !== null || taskCount !== 0) {
      throw new TypeError("snapshot without open items contains retained rows");
    }
    return {
      value: { tasks: [], unsupportedTasks: [], unread: [] },
      freshness: { observedAfterEpochMs, maxAgeMs },
    };
  }

  const registrations = new Map<number, string>();
  const taskKeys = new Set<string>();
  const tasks: SystemWorkTask[] = [];
  const unsupportedTasks: PublicUnsupportedTask[] = [];
  const unread: PublicUnreadInstance[] = [];
  for (const row of rows) {
    if (row.not_read_yet === true) {
      const current = decodePostgresqlRegistration(row);
      const ordinal = positive(row.current_population_ordinal, "current population ordinal");
      if (row.item_state !== null || ordinal <= target || ordinal > populationHead || registrations.has(ordinal) || current.observation === "closed") {
        throw new TypeError("a registration that is not read yet contradicts the snapshot");
      }
      registrations.set(ordinal, JSON.stringify(current));
      unread.push({ hostingInstance: current.instance, cause: UnreadCause.NotReadYet, sinceEpochMs: observedAfterEpochMs });
      continue;
    }
    if (positive(row.completed_generation, "completed generation") !== completedGeneration ||
        (row.item_state !== "succeeded" && row.item_state !== "unread")) {
      throw new TypeError("snapshot row generation drifted");
    }
    const ordinal = positive(row.item_population_ordinal, "item population ordinal");
    const expected = decodePostgresqlRegistration({
      process_instance_id: row.item_process_instance_id,
      public_instance_json: row.expected_public_instance_json,
      work_locator: row.expected_work_locator,
      observation: row.expected_observation,
    });
    const current = decodePostgresqlRegistration(row);
    const currentOrdinal = positive(row.current_population_ordinal, "current population ordinal");
    if (currentOrdinal !== ordinal ||
        !sameJson(expected.instance, current.instance) ||
        expected.locator !== current.locator ||
        // An answer given to the next generation changes what is known of an instance that is unread in this one.
        (row.item_state === "unread" ? expected.observation === "closed" : expected.observation !== current.observation)) {
      throw new TypeError("snapshot registration identity drifted");
    }
    if (row.item_observed_at !== null &&
        epochMs(row.item_observed_at, "snapshot item observation") > nowEpochMs) {
      throw new TypeError("snapshot item timestamp is in the future");
    }
    if (row.item_state === "unread") {
      if (row.task_json !== null || registrations.has(ordinal)) throw new TypeError("unread snapshot item holds a task");
      registrations.set(ordinal, JSON.stringify(current));
      unread.push(decodeUnread(row, current.instance, nowEpochMs));
      continue;
    }
    if (row.item_observed_at === null) {
      throw new TypeError("nonterminal snapshot item lacks a Product 1 observation");
    }
    const registrationKey = JSON.stringify(current);
    const priorRegistration = registrations.get(ordinal);
    if (priorRegistration !== undefined && priorRegistration !== registrationKey) {
      throw new TypeError("snapshot registration changed within one statement");
    }
    if (priorRegistration === undefined) {
      for (const entry of decodeStoredUnsupportedTasks(row.unsupported_tasks_json)) {
        unsupportedTasks.push({ hostingInstance: current.instance, entry });
      }
    }
    registrations.set(ordinal, registrationKey);

    if (row.task_json === null) continue;
    const item = decodeSnapshotTask(row, current);
    const { task } = item;
    const key = JSON.stringify([
      current.instance.processInstanceId,
      task.id.processInstanceId,
      task.id.elementId,
      task.id.activation,
    ]);
    if (taskKeys.has(key)) throw new TypeError("snapshot task identity is duplicated");
    taskKeys.add(key);
    tasks.push(item);
  }
  if (registrations.size !== openItems + notReadYet || taskKeys.size !== taskCount) {
    throw new TypeError("snapshot row coverage is incomplete");
  }
  if (tasks.length + unsupportedTasks.length > maxTasks) {
    throw new WorkSnapshotUnavailableError(undefined, { counted: "entries", limit: maxTasks });
  }
  return {
    value: structuredClone({ tasks, unsupportedTasks, unread }),
    freshness: { observedAfterEpochMs, maxAgeMs },
  };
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
    ? { claimGeneration: 0, claim: null }
    : decodePostgresqlClaim(row);
  return { registration, task, claim, structuredTask };
}

/**
 * The ceiling that keeps the list back, `null` where something else may. Too many open instances do so whatever the
 * generation is like: it is often too old just because there are so many. But while the engine answers nobody, no one
 * learns how many have ended, so that is not told as the limit. Only a sound generation tells how many entries there are.
 */
function exceededCeiling(row: SnapshotReadRow, maxProcesses: number, maxTasks: number): ListCeiling | null {
  if (row.engine_answers === true && safeCount(row.open_registration_count, "open registration count") > maxProcesses) {
    return { counted: "openInstances", limit: maxProcesses };
  }
  return row.sound === true && safeCount(row.task_count, "task count") > maxTasks ? { counted: "entries", limit: maxTasks } : null;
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

function requirePositive(value: number, label: string): void {
  if (!Number.isSafeInteger(value) || value < 1) {
    throw new TypeError(`${label} must be a positive safe integer`);
  }
}

type SnapshotReadRow = SnapshotTaskRow & Readonly<{
  now_epoch_ms: unknown;
  population_head: unknown;
  completed_generation: unknown;
  target_population_head: unknown;
  materialized_through: unknown;
  succeeded_count: unknown;
  generation_state: unknown;
  completed_at: unknown;
  observed_after_at: unknown;
  closed_count: unknown;
  item_count: unknown;
  registration_count: unknown;
  open_registration_count: unknown;
  uncovered_count: unknown;
  open_item_count: unknown;
  not_read_yet_count: unknown;
  closed_content_count: unknown;
  actual_settled_count: unknown;
  task_count: unknown;
  actual_observed_after_at: unknown;
  valid: unknown;
  sound: unknown;
  engine_answers: unknown;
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
  process_instance_id: unknown;
  public_instance_json: unknown;
  work_locator: unknown;
  observation: unknown;
  current_population_ordinal: unknown;
}>;
