import type { PublicWorkTaskId } from "@bpmn-lean/platform-contracts";
import type { PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { allReadSinceSql } from "@bpmn-lean/platform-recovery-runtime";

import { decodeSnapshotTask, requireMaximumAge } from "./postgresql-work-snapshot-reader.js";
import type { SnapshotTaskRow } from "./postgresql-work-snapshot-reader.js";
import { decodePostgresqlRegistration, encodePostgresqlWorkText } from "./postgresql-work-values.js";
import type { SystemWorkTask } from "./work-service.js";
import { WorkSnapshotUnavailableError } from "./work-service.js";

/**
 * Finds one stored task by its own key, however long ago its instance was read and however many instances are open: whoever acts on the
 * task asks the engine for it anyway, so the stored row only says whom to ask.
 *
 * A task's identity names the instance it runs in. That is the hosting one, the first column of the key, unless the
 * instance was called: a called instance has no registration, and only its stored task tells which one hosts it. The stored tasks
 * are searched for it then, which costs less than an index of its own would cost each reading.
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
   * Whether the stored readings prove that no open instance has the task: every instance that is open now was read within the permitted
   * age and since anything was done with it, none of them has it, and no registration is lost, except such as somebody has dealt with.
   * One statement, so that no newer reading can bring the task between the two questions. It looks at every open instance, so only
   * an absent task of an unregistered instance is worth it.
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
    FROM bpmn_platform.work_open_tasks AS task
    WHERE task.process_instance_id = $1 AND task.task_process_instance_id = $1 AND task.element_id = $2 AND task.activation = $3
    UNION ALL
    SELECT task.*
    FROM bpmn_platform.work_open_tasks AS task
    WHERE task.process_instance_id <> $1 AND task.task_process_instance_id = $1 AND task.element_id = $2 AND task.activation = $3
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
  SELECT (${allReadSinceSql({ registrations: "bpmn_platform.work_processes", parts: "bpmn_platform.work_instance_readings", maxAgeMs: "$4" })})
    -- An instance whose registration is gone may have it.
    AND (SELECT work_records FROM bpmn_platform.lost_instance_records) = 0
    AND NOT EXISTS (
      SELECT 1
      FROM bpmn_platform.work_open_tasks AS task
      WHERE task.task_process_instance_id = $1 AND task.element_id = $2 AND task.activation = $3
    ) AS known_absent
`;
