import { decodeUnsupportedEntries, decodeUnsupportedTask, isFormOfTask, UnreadCause } from "@bpmn-lean/platform-contracts";
import type { UnsupportedTask } from "@bpmn-lean/platform-contracts";
import type { PostgresqlRow, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import type { InstancePart, RecoveryCause } from "@bpmn-lean/platform-recovery-runtime";

import { readStoredKeys } from "./instance-business-keys.js";
import type { BusinessKeyReader, CallersWithin } from "./instance-business-keys.js";
import { readHumanTaskDefinition } from "./human-task-catalog-reader.js";
import type { BoundHumanTaskDefinitionV1, HumanTaskCatalogReader } from "./human-task-catalog-reader.js";
import { withoutFinishedSince } from "./postgresql-finished-tasks.js";
import { decodePostgresqlRegistration, encodePostgresqlWorkText, numeric } from "./postgresql-work-values.js";
import { isSameOpenTaskRow, openTaskColumns, openTaskRows } from "./stored-open-task.js";
import type { OpenTaskRow } from "./stored-open-task.js";
import type { WorkProcessRegistration } from "./work-contracts.js";
import { WorkRepositoryIntegrityError, WorkRepositoryStoredValueError } from "./work-contracts.js";
import { requirePositiveSafeInteger } from "./work-repository-values.js";
import type { OpenWorkTask } from "./work-service.js";
import { projectEngineOpenWorkTask } from "./work-task-projection.js";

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

export type PostgresqlOpenTasksOptions = Readonly<{
  catalogs: HumanTaskCatalogReader;
  maxTasks: number;
  /** The business keys of instances as the transaction of the reading sees them, which has stored the instance's history before the tasks. */
  readBusinessKeys(session: Pick<PostgresqlSession, "query">, instances: Parameters<BusinessKeyReader["readBusinessKeys"]>[0]): ReturnType<BusinessKeyReader["readBusinessKeys"]>;
  callersWithin: CallersWithin;
}>;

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
      cause: null, isWhole: true, isLast: true, lock: async () => true,
      store: async (session) => {
        await session.query({ text: "DELETE FROM bpmn_platform.work_instance_readings WHERE process_instance_id = $1", values: [id(processInstanceId)] });
      },
    };
  }

  /** `isKnownEnd` says that the instance is known to be over without the engine, which an engine that does not know it can not tell. */
  async prepare(registration: WorkProcessRegistration, answer: OpenWorkAnswer, isKnownEnd: boolean): Promise<InstancePart> {
    const { prepared, cause } = await this.#prepared(registration, answer, isKnownEnd);
    let locked: LockedForReading | null | undefined;
    return {
      cause, isWhole: prepared.kind !== "unread" && cause === null, isLast: true,
      lock: async (session, actionHeads) => {
        locked = await lockForReading(session, registration, actionHeads.work);
        return true;
      },
      store: async (session, readAtEpochMs) => {
        if (locked === undefined) throw new TypeError("the tasks of an instance are stored under the lock of its registration");
        // It was deleted since, or its record is lost. The next attempt finds it without one.
        if (locked !== null) await this.#store(session, registration, locked, prepared, readAtEpochMs);
      },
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
          const named = new Set<string>();
          let withoutForm: RecoveryCause = null;
          for (const value of answer.openUserTasks) {
            const task = projectEngineOpenWorkTask(value, instance);
            const key = JSON.stringify(task.id);
            if (named.has(key)) throw new TypeError("the engine names one open task twice");
            named.add(key);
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

  /**
   * Brings what is stored of the instance to what was told. Closed is final, whoever noted it and whatever was told before that, and a part that could not be used leaves the registration as it was,
   * but for the note that it has a part. A task that was completed after the engine was asked is left out, and the instance stays due for it.
   */
  async #store(session: PostgresqlSession, registration: WorkProcessRegistration, locked: LockedForReading, prepared: PreparedTasks, readAtEpochMs: number): Promise<void> {
    const { instance } = registration;
    const processInstanceId = id(instance.processInstanceId);
    const { hadPart, observation, place, actionHead } = locked;
    const next = observation === "closed" || prepared.kind === "closed" ? "closed" : prepared.kind === "unread" ? observation : "active";
    if (next !== observation || (next !== "closed" && !hadPart)) {
      await session.query({ text: "UPDATE bpmn_platform.work_processes SET observation = $2, has_part = true WHERE process_instance_id = $1", values: [processInstanceId, next] });
    }
    if (prepared.kind === "closed" || next === "closed") {
      await session.query({ text: "DELETE FROM bpmn_platform.work_open_tasks WHERE process_instance_id = $1", values: [processInstanceId] });
      return;
    }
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
    const open = await withoutFinishedSince(session, actionHead, tasks, ({ task }) => ({ hostingProcessInstanceId: instance.processInstanceId, taskId: task.id }));
    await writeOpenTasks(session, processInstanceId, open.length === 0 ? [] : await this.#rowsOf(session, registration, place, open));
  }

  /** The rows of the open tasks with the keys and the claims as they stand now. No claim can pass meanwhile, since each takes the lock that is held here. */
  async #rowsOf(session: PostgresqlSession, registration: WorkProcessRegistration, place: number, tasks: readonly OpenTask[]): Promise<readonly OpenTaskRow[]> {
    const hostingProcessInstanceId = registration.instance.processInstanceId;
    const { rows: claims } = await session.query({
      text: `
        SELECT ${taskKeys}, claim_generation, actor_id FROM bpmn_platform.work_claims
        WHERE hosting_process_instance_id = $1 AND (${taskKeys}) IN (SELECT asked.* FROM ${unnestedKeys} AS asked)
      `,
      values: [
        id(hostingProcessInstanceId), tasks.map(({ task }) => id(task.id.processInstanceId)), tasks.map(({ task }) => encodePostgresqlWorkText(task.id.elementId, "task elementId")),
        tasks.map(({ task }) => task.id.activation),
      ],
    });
    const claimOf = new Map(claims.map((claim) => [keyOf(claim), claim]));
    const keys = await readStoredKeys(
      tasks.map(({ task }) => ({ hostingProcessInstanceId, processInstanceId: task.id.processInstanceId })),
      { readBusinessKeys: async (instances) => await this.#options.readBusinessKeys(session, instances) }, this.#options.callersWithin,
    );
    return openTaskRows(tasks.map((item, index) => ({ ...item, registration, keys: keys[index]!, claim: claimOf.get(taskKeyOf(item.task.id)) })), place);
  }
}

type LockedForReading = Readonly<{ observation: WorkProcessRegistration["observation"]; hadPart: boolean; place: number; actionHead: number }>;

/** Locks the registration and reads what can have changed of it since the engine was asked, `null` where there is none any more. */
async function lockForReading(session: PostgresqlSession, { instance }: WorkProcessRegistration, actionHead: number): Promise<LockedForReading | null> {
  const { processInstanceId } = instance;
  const { rows: [row] } = await session.query({
    text: "SELECT * FROM bpmn_platform.work_processes WHERE process_instance_id = $1 AND observation <> 'deleted' FOR UPDATE",
    values: [id(processInstanceId)],
  });
  if (row === undefined) return null;
  return {
    observation: decodePostgresqlRegistration(row).observation, hadPart: row.has_part === true, place: requirePositiveSafeInteger(numeric(row.population_ordinal), "population_ordinal"), actionHead,
  };
}

const taskKeyColumns = openTaskColumns.slice(0, 3);
const taskKeys = taskKeyColumns.map(([column]) => column).toString();
/** Keys of tasks as the parameters behind the first one, a list for each column. */
const unnestedKeys = `unnest(${taskKeyColumns.map(([, type], index) => `$${String(index + 2)}::${type}[]`).toString()})`;

/** An identity can have any character, so its bytes are written out. */
const keyOf = (row: Readonly<Record<string, unknown>>): string =>
  JSON.stringify(taskKeyColumns.map(([column]) => row[column] instanceof Uint8Array ? Buffer.from(row[column]).toString("hex") : String(row[column])));

const taskKeyOf = ({ processInstanceId, elementId, activation }: OpenWorkTask["id"]): string =>
  keyOf({ task_process_instance_id: Buffer.from(processInstanceId), element_id: Buffer.from(elementId), activation });

/** Writes those of `rows` that differ from what is stored in any column, and takes out what is open no more. An instance at rest has nothing written. */
async function writeOpenTasks(session: PostgresqlSession, processInstanceId: Buffer, rows: readonly OpenTaskRow[]): Promise<void> {
  const { rows: stored } = await session.query({
    text: `SELECT ${openTaskColumns.map(([column]) => column).toString()} FROM bpmn_platform.work_open_tasks WHERE process_instance_id = $1`, values: [processInstanceId],
  });
  const storedByKey = new Map(stored.map((row) => [keyOf(row), row]));
  const changed = rows.filter((row) => {
    const before = storedByKey.get(keyOf(row));
    if (before === undefined || !isSameOpenTaskRow(before, row)) return true;
    storedByKey.delete(keyOf(row));
    return false;
  });
  const over = [...storedByKey.values()];
  if (over.length > 0) {
    await session.query({
      text: `DELETE FROM bpmn_platform.work_open_tasks WHERE process_instance_id = $1 AND (${taskKeys}) IN (SELECT gone.* FROM ${unnestedKeys} AS gone)`,
      values: [processInstanceId, ...taskKeyColumns.map(([column]) => over.map((row) => row[column]))],
    });
  }
  if (changed.length === 0) return;
  await session.query({
    text: `
      INSERT INTO bpmn_platform.work_open_tasks (process_instance_id, ${openTaskColumns.map(([column]) => column).toString()})
      SELECT $1, task.* FROM unnest(${openTaskColumns.map(([, type], index) => `$${String(index + 2)}::${type}[]`).toString()}) AS task
    `,
    values: [processInstanceId, ...openTaskColumns.map(([column]) => changed.map((row) => row[column]))],
  });
}

function id(processInstanceId: string): Buffer {
  return encodePostgresqlWorkText(processInstanceId, "processInstanceId");
}
