import type { PublicWorkTaskId } from "@bpmn-lean/platform-contracts";
import type { PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { requireMaximumAge } from "./postgresql-work-snapshot-generation.js";
import { decodeSnapshotTask } from "./postgresql-work-snapshot-reader.js";
import type { SnapshotTaskRow } from "./postgresql-work-snapshot-reader.js";
import { decodePostgresqlRegistration, encodePostgresqlWorkText } from "./postgresql-work-values.js";
import type { SystemWorkTask } from "./work-service.js";
import { WorkSnapshotUnavailableError } from "./work-service.js";

/**
 * Finds one task of the generation that the list tells by its own key, however old that generation is and however many
 * instances are open: whoever acts on the task asks the engine for it anyway, so the stored row only says whom to ask. Before
 * the first generation is complete the list tells the one being built, and whoever sees a task there can open it.
 *
 * A task's identity names the instance it runs in. That is the hosting one, the first column of the key, unless the
 * instance was called: a called instance has no registration, and only its stored task tells which one hosts it. The index
 * entries of the one generation are searched for it then, which costs less than an index of its own would cost each round.
 */
export class PostgresqlWorkTaskLookup {
  readonly #runtime: PostgresqlRuntime;
  readonly #maxAgeMs: number;

  constructor({ runtime, maxAgeMs }: Readonly<{ runtime: PostgresqlRuntime; maxAgeMs: number }>) {
    requireMaximumAge(maxAgeMs);
    this.#runtime = runtime;
    this.#maxAgeMs = maxAgeMs;
  }

  /** The stored task, `null` where there is none, which alone does not say that the engine has none. */
  async find(taskId: PublicWorkTaskId): Promise<SystemWorkTask | null> {
    const { rows } = await this.#runtime.query<SnapshotTaskRow>({ text: storedTaskSql, values: keyValues(taskId) });
    try {
      const [row, ...others] = rows;
      if (row === undefined) return null;
      if (others.length > 0) throw new TypeError("two instances host a task of one identity");
      return decodeSnapshotTask(row, decodePostgresqlRegistration(row));
    } catch (error: unknown) {
      throw new WorkSnapshotUnavailableError(error);
    }
  }

  /**
   * Whether the newest complete generation proves that no open instance has the task: it is within the permitted age, holds
   * a reading of every instance that is open now, none of them has it, and no registration is lost, except such as
   * somebody has dealt with. One statement, so that no newer generation can bring the task between the two questions. It
   * looks at every open instance, so only an absent task of an unregistered instance is worth it.
   */
  async isKnownAbsent(taskId: PublicWorkTaskId): Promise<boolean> {
    const { rows } = await this.#runtime.query({ text: knownAbsentSql, values: [...keyValues(taskId), this.#maxAgeMs] });
    return rows[0]?.known_absent === true;
  }
}

function keyValues({ processInstanceId, elementId, activation }: PublicWorkTaskId): readonly unknown[] {
  return [
    encodePostgresqlWorkText(processInstanceId, "task processInstanceId"),
    encodePostgresqlWorkText(elementId, "task elementId"),
    activation,
  ];
}

const storedTaskSql = `
  WITH matching AS MATERIALIZED (
    SELECT task.*
    FROM bpmn_platform.work_snapshot_control AS control
    JOIN bpmn_platform.work_snapshot_tasks AS task
      ON task.generation = COALESCE(control.completed_generation, control.building_generation)
        AND task.process_instance_id = $1
        AND task.task_process_instance_id = $1
        AND task.element_id = $2
        AND task.activation = $3
    WHERE control.singleton = true
    UNION ALL
    SELECT task.*
    FROM bpmn_platform.work_snapshot_control AS control
    JOIN bpmn_platform.work_snapshot_tasks AS task
      ON task.generation = COALESCE(control.completed_generation, control.building_generation)
        AND task.process_instance_id <> $1
        AND task.task_process_instance_id = $1
        AND task.element_id = $2
        AND task.activation = $3
    WHERE control.singleton = true
      AND NOT EXISTS (SELECT 1 FROM bpmn_platform.work_processes AS own WHERE own.process_instance_id = $1)
    LIMIT 2
  )
  SELECT
    process.process_instance_id,
    process.public_instance_json,
    process.work_locator,
    process.observation,
    matching.task_process_instance_id,
    matching.element_id,
    matching.activation,
    matching.task_json,
    matching.structured_task_json,
    matching.worklist_priority,
    claim.claim_generation,
    claim.actor_id
  FROM matching
  LEFT JOIN bpmn_platform.work_processes AS process
    ON process.process_instance_id = matching.process_instance_id
  LEFT JOIN bpmn_platform.work_claims AS claim
    ON claim.hosting_process_instance_id = matching.process_instance_id
      AND claim.task_process_instance_id = matching.task_process_instance_id
      AND claim.element_id = matching.element_id
      AND claim.activation = matching.activation
`;

const knownAbsentSql = `
  SELECT
    generation.state = 'completed'
    AND generation.completed_at <= clock.observed_now
    AND CASE
      WHEN generation.observed_after_at IS NOT NULL THEN
        generation.observed_after_at <= clock.observed_now
        AND clock.observed_now - generation.observed_after_at <= ($4::bigint * interval '1 millisecond')
      -- A generation that asked for nobody holds ended instances only, which stay ended; one that came since has no item.
      ELSE true
    END
    -- An instance whose registration is gone may have it.
    AND (SELECT work_records FROM bpmn_platform.lost_instance_records) = 0
    AND NOT EXISTS (
      SELECT 1
      FROM bpmn_platform.work_processes AS process
      LEFT JOIN bpmn_platform.work_snapshot_generation_items AS item
        ON item.generation = generation.generation
          AND item.process_instance_id = process.process_instance_id
      WHERE process.observation IN ('active', 'indeterminate')
        AND item.state IS DISTINCT FROM 'succeeded'
    )
    AND NOT EXISTS (
      SELECT 1
      FROM bpmn_platform.work_snapshot_tasks AS task
      WHERE task.generation = generation.generation
        AND task.task_process_instance_id = $1
        AND task.element_id = $2
        AND task.activation = $3
    ) AS known_absent
  FROM (SELECT clock_timestamp() AS observed_now) AS clock
  CROSS JOIN bpmn_platform.work_snapshot_control AS control
  JOIN bpmn_platform.work_snapshot_generations AS generation
    ON generation.generation = control.completed_generation
  WHERE control.singleton = true
`;
