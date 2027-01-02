import { decodeUnsupportedEntries, decodeUnsupportedTask, isFormOfTask, UnreadCause } from "@bpmn-lean/platform-contracts";
import type { UnsupportedTask } from "@bpmn-lean/platform-contracts";
import type { PostgresqlRow, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import type { InstancePart, RecoveryCause } from "@bpmn-lean/platform-recovery-runtime";

import { readHumanTaskDefinition } from "./human-task-catalog-reader.js";
import type { BoundHumanTaskDefinitionV1, HumanTaskCatalogReader } from "./human-task-catalog-reader.js";
import { wasFinishedSince } from "./postgresql-finished-tasks.js";
import { decodePostgresqlRegistration, encodePostgresqlWorkText } from "./postgresql-work-values.js";
import type { WorkProcessRegistration } from "./work-contracts.js";
import { WorkRepositoryIntegrityError, WorkRepositoryStoredValueError } from "./work-contracts.js";
import { sameJson } from "./work-repository-values.js";
import type { OpenWorkTask } from "./work-service.js";
import { encodeStructuredTask, projectEngineOpenWorkTask } from "./work-task-projection.js";

/** What the engine tells of the open tasks of one instance (`ProcessReading.work` of the engine gateway). */
export type OpenWorkAnswer =
  | Readonly<{ status: "open"; openUserTasks: readonly unknown[]; unsupportedTasks: readonly unknown[] }>
  | Readonly<{ status: "unreadable"; cause: unknown }>
  | Readonly<{ status: "closed" | "unknown" | "unavailable" }>;

type OpenTask = Readonly<{ task: OpenWorkTask; structuredTask: BoundHumanTaskDefinitionV1 | null }>;

type PreparedTasks =
  | Readonly<{ kind: "open"; tasks: readonly OpenTask[]; unsupportedTasks: readonly UnsupportedTask[] }>
  | Readonly<{ kind: "closed" }>
  | Readonly<{ kind: "unread"; cause: typeof UnreadCause.Unknown | typeof UnreadCause.Unreadable }>;

export type PostgresqlOpenTasksOptions = Readonly<{ catalogs: HumanTaskCatalogReader; maxTasks: number }>;

/** The open tasks of an instance as one part of its reading: the answer is prepared outside the database and stored within the reading's transaction. */
export class PostgresqlOpenTasks {
  readonly #options: PostgresqlOpenTasksOptions;

  constructor(options: PostgresqlOpenTasksOptions) {
    if (!Number.isSafeInteger(options.maxTasks) || options.maxTasks < 1) throw new TypeError("the ceiling of open tasks must be a positive safe integer");
    this.#options = options;
  }

  /** The stored registration of the instance, `null` where there is none, or what is wrong with it. A database that fails throws. */
  async registered(session: Pick<PostgresqlSession, "query">, processInstanceId: string): Promise<WorkProcessRegistration | Readonly<{ damage: unknown }> | null> {
    const { rows: [row] } = await session.query({ text: "SELECT * FROM bpmn_platform.work_processes WHERE process_instance_id = $1 AND observation <> 'deleted'", values: [id(processInstanceId)] });
    if (row === undefined) return null;
    try {
      return decodePostgresqlRegistration(row);
    } catch (damage: unknown) {
      if (!(damage instanceof WorkRepositoryStoredValueError || damage instanceof WorkRepositoryIntegrityError)) throw damage;
      return { damage };
    }
  }

  /** The part of an instance that this module has no registration of. What an earlier reading stored of it goes, or it would pass for new once the registration is there. */
  unregistered(processInstanceId: string): InstancePart {
    return {
      cause: null, isWhole: true, lock: async () => true,
      store: async (session) => {
        await session.query({ text: "DELETE FROM bpmn_platform.work_instance_readings WHERE process_instance_id = $1", values: [id(processInstanceId)] });
      },
    };
  }

  /** `isKnownEnd` says that the instance is known to be over without the engine, which an engine that does not know it can not tell. */
  async prepare(registration: WorkProcessRegistration, answer: OpenWorkAnswer, isKnownEnd: boolean): Promise<InstancePart> {
    const { prepared, cause } = await this.#prepared(registration, answer, isKnownEnd);
    let hadPart = false;
    return {
      cause, isWhole: prepared.kind !== "unread" && cause === null,
      lock: async (session, actionHeads) => {
        const locked = await lockForReading(session, registration, prepared, actionHeads.work);
        hadPart = locked?.has_part === true;
        return locked !== null;
      },
      store: async (session, readAtEpochMs) => { await storeOpenTasks(session, registration, hadPart, prepared, readAtEpochMs); },
    };
  }

  async #prepared(
    { instance }: WorkProcessRegistration, answer: OpenWorkAnswer, isKnownEnd: boolean,
  ): Promise<Readonly<{ prepared: PreparedTasks; cause: RecoveryCause }>> {
    const unreadable = (error: unknown) => ({ prepared: { kind: "unread", cause: UnreadCause.Unreadable }, cause: { error } }) as const;
    switch (answer.status) {
      case "closed":
        return { prepared: { kind: "closed" }, cause: null };
      case "unknown":
        return { prepared: isKnownEnd ? { kind: "closed" } : { kind: "unread", cause: UnreadCause.Unknown }, cause: null };
      case "unreadable":
        return unreadable(answer.cause);
      case "unavailable":
        throw new TypeError("a reading without an answer has no open tasks");
      case "open":
        try {
          const unsupportedTasks = decodeUnsupportedEntries(answer.unsupportedTasks, "unsupportedTasks", decodeUnsupportedTask);
          if (answer.openUserTasks.length + unsupportedTasks.length > this.#options.maxTasks) {
            throw new RangeError("the instance has more open tasks than its ceiling allows");
          }
          const tasks: OpenTask[] = [];
          let withoutForm: RecoveryCause = null;
          for (const value of answer.openUserTasks) {
            const task = projectEngineOpenWorkTask(value, instance);
            if (tasks.some((other) => sameJson(other.task.id, task.id))) throw new TypeError("the engine names one open task twice");
            // A form that cannot be read now keeps no task out of the list, but the instance is read again for it.
            const structuredTask = await readHumanTaskDefinition(this.#options.catalogs, instance, task).catch((error: unknown) => {
              withoutForm ??= { error };
              return null;
            });
            if (structuredTask !== null && !isFormOfTask(task, instance.definition,
              { catalogIdentity: structuredTask.catalogIdentity, elementId: structuredTask.taskDefinition.elementId })) {
              throw new TypeError("the form is not that of the open task");
            }
            tasks.push({ task, structuredTask });
          }
          return { prepared: { kind: "open", tasks, unsupportedTasks }, cause: withoutForm };
        } catch (error: unknown) {
          return unreadable(error);
        }
    }
  }
}

/** The registration's row, or `null` where the answer may no longer be stored: one from before a commit that ended one of its tasks may not, so the instance is read again. */
async function lockForReading(session: PostgresqlSession, registration: WorkProcessRegistration, prepared: PreparedTasks, actionHead: number): Promise<PostgresqlRow | null> {
  const { processInstanceId } = registration.instance;
  const { rows: [row] } = await session.query({
    text: "SELECT * FROM bpmn_platform.work_processes WHERE process_instance_id = $1 AND observation <> 'deleted' FOR UPDATE",
    values: [id(processInstanceId)],
  });
  // It was deleted since, or its record is lost. The next attempt finds it without one.
  if (row === undefined) return null;
  if (!sameJson(decodePostgresqlRegistration(row), registration)) return null;
  return prepared.kind === "open" &&
    await wasFinishedSince(session, actionHead, prepared.tasks.map(({ task }) => ({ hostingProcessInstanceId: processInstanceId, taskId: task.id }))) ? null : row;
}

/** Replaces what was stored of the instance. Closed is final, and a part that could not be used leaves the registration as it was, but for the note that it has a part. */
async function storeOpenTasks(
  session: PostgresqlSession, { instance, observation }: WorkProcessRegistration, hadPart: boolean, prepared: PreparedTasks, readAtEpochMs: number,
): Promise<void> {
  const processInstanceId = id(instance.processInstanceId);
  const next = prepared.kind === "unread" ? observation : prepared.kind === "closed" ? "closed" : "active";
  if (next !== observation || (next !== "closed" && !hadPart)) {
    await session.query({ text: "UPDATE bpmn_platform.work_processes SET observation = $2, has_part = true WHERE process_instance_id = $1", values: [processInstanceId, next] });
  }
  if (prepared.kind === "closed") return;
  const { tasks, unsupportedTasks } = prepared.kind === "open" ? prepared : { tasks: [], unsupportedTasks: [] };
  await session.query({
    text: `
      INSERT INTO bpmn_platform.work_instance_readings AS stored (process_instance_id, unsupported_tasks_json, unread_cause, unread_since_epoch_ms)
      VALUES ($1, $2, $3::text, CASE WHEN $3::text IS NOT NULL THEN $4::bigint END)
      ON CONFLICT (process_instance_id) DO UPDATE
      SET unsupported_tasks_json = excluded.unsupported_tasks_json, unread_cause = excluded.unread_cause,
        unread_since_epoch_ms = CASE WHEN excluded.unread_cause IS NOT NULL THEN COALESCE(stored.unread_since_epoch_ms, excluded.unread_since_epoch_ms) END
    `,
    values: [processInstanceId, JSON.stringify(unsupportedTasks), prepared.kind === "unread" ? prepared.cause : null, readAtEpochMs],
  });
  await session.query({ text: "DELETE FROM bpmn_platform.work_open_tasks WHERE process_instance_id = $1", values: [processInstanceId] });
  if (tasks.length === 0) return;
  await session.query({
    text: `
      INSERT INTO bpmn_platform.work_open_tasks (
        process_instance_id, task_process_instance_id, element_id, activation, task_json, structured_task_json, worklist_priority
      ) SELECT $1, task.* FROM unnest($2::bytea[], $3::bytea[], $4::bigint[], $5::text[], $6::text[], $7::integer[]) AS task
    `,
    values: [
      processInstanceId, tasks.map(({ task }) => id(task.id.processInstanceId)), tasks.map(({ task }) => encodePostgresqlWorkText(task.id.elementId, "task elementId")),
      tasks.map(({ task }) => task.id.activation), tasks.map(({ task }) => JSON.stringify(task)), tasks.map(encodeStructuredTask),
      tasks.map(({ structuredTask }) => structuredTask?.taskDefinition.worklistPriority ?? null),
    ],
  });
}

function id(processInstanceId: string): Buffer {
  return encodePostgresqlWorkText(processInstanceId, "processInstanceId");
}
