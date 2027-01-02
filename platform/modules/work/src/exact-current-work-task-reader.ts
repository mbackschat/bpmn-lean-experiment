import type {
  HumanTaskCatalogBindingIdentityV1,
  PublicWorkTask,
  PublicWorkTaskId,
} from "@bpmn-lean/platform-contracts";
import type {
  ActorResolver,
  TaskAuthorizationPolicy,
} from "@bpmn-lean/platform-identity-policy";

import type {
  BoundHumanTaskDefinitionV1,
  HumanTaskCatalogReader,
} from "./human-task-catalog-reader.js";
import {
  readBoundHumanTaskDefinitionByIdentity,
  readHumanTaskDefinition,
  readListedHumanTaskDefinition,
} from "./human-task-catalog-reader.js";
import type {
  ActorVisibleSystemWorkTask,
  ExactCurrentActorVisibleWorkTask,
  SystemWorkTask,
  WorkTaskAccess,
  WorkTaskCandidate,
  WorkTaskCandidateReader,
  WorkTaskReader,
  WorkExactTaskDetailReader,
} from "./work-service.js";
import { formOrFailure, unreadableTasks, WorkSnapshotUnavailableError, WorkTaskNotKnownError } from "./work-service.js";
import { isSameTask, projectEngineOpenWorkTask, projectVisibleSystemWorkTask } from "./work-task-projection.js";

export type ExactCurrentWorkTaskGateway = Readonly<{
  readWorkDetail(request: Readonly<{
    locator: string;
    hostingProcessInstanceId: string;
    taskId: PublicWorkTaskId;
    inputVariableNames: readonly string[];
  }>): Promise<
    | Readonly<{
        status: "found";
        detail: Readonly<{
          task: PublicWorkTask["task"];
          inputVariables: readonly unknown[];
        }>;
      }>
    | Readonly<{ status: "unreadable"; cause: unknown }>
    | Readonly<{ status: "notFound" | "closed" | "unknown" | "unavailable" }>
  >;
}>;

export type ExactCurrentWorkTaskReaderOptions = Readonly<{
  candidates: WorkTaskCandidateReader;
  gateway: ExactCurrentWorkTaskGateway;
  actors: ActorResolver;
  authorization: TaskAuthorizationPolicy;
  catalogs: HumanTaskCatalogReader;
}>;

/** Rechecks one projected occurrence against Product 1 before actor policy or mutation. */
export class ExactCurrentWorkTaskReader
  implements WorkTaskAccess, WorkTaskReader, WorkExactTaskDetailReader {
  constructor(private readonly options: ExactCurrentWorkTaskReaderOptions) {}

  async findVisibleTask(
    taskId: PublicWorkTaskId,
  ): Promise<ActorVisibleSystemWorkTask | null> {
    const exact = await this.#visible(taskId, false);
    return exact === null ? null : withoutInputVariables(exact);
  }

  async findTask(taskId: PublicWorkTaskId): Promise<SystemWorkTask | null> {
    return (await this.#read(taskId, false))?.item ?? null;
  }

  async findVisibleTaskDetail(
    taskId: PublicWorkTaskId,
  ): Promise<ExactCurrentActorVisibleWorkTask | null> {
    return await this.#visible(taskId, true);
  }

  async readStructuredTask(
    identity: HumanTaskCatalogBindingIdentityV1,
    elementId: string,
  ): Promise<BoundHumanTaskDefinitionV1 | null> {
    return await formOrFailure(readBoundHumanTaskDefinitionByIdentity(this.options.catalogs, structuredClone(identity), elementId));
  }

  async readFormOf({ registration, task }: Pick<SystemWorkTask, "registration" | "task">): Promise<BoundHumanTaskDefinitionV1 | null> {
    return await formOrFailure(readHumanTaskDefinition(this.options.catalogs, registration.instance, task));
  }

  async #visible(taskId: PublicWorkTaskId, includeInputVariables: boolean): Promise<ExactCurrentActorVisibleWorkTask | null> {
    const read = await this.#read(taskId, includeInputVariables);
    const visible = read === null ? null : projectVisibleSystemWorkTask(read.item, this.options.actors, this.options.authorization);
    return read === null || visible === null ? null : { ...visible, inputVariables: read.inputVariables };
  }

  async #read(
    taskId: PublicWorkTaskId,
    includeInputVariables: boolean,
  ): Promise<Readonly<{ item: SystemWorkTask; inputVariables: readonly unknown[] }> | null> {
    const candidate = await this.options.candidates.findTaskCandidate(structuredClone(taskId));
    if (candidate === null) return null;
    const namesFor = (item: SystemWorkTask) => includeInputVariables ? inputVariableNamesFor(item) : [];
    let item = candidate.task === null ? null : includeInputVariables ? await this.#withItsForm(candidate) : candidate;
    const asked = item === null ? [] : namesFor(item);
    let detail = await this.#ask(candidate, taskId, asked);
    if (detail === null) return null;
    if (item === null || !isSameTask(detail.task, item.task)) {
      // Nothing was stored of the task, or it has changed since: the engine's own word stands for it.
      const task = this.#currentTask(candidate, detail.task);
      item = item !== null ? { ...item, task }
        : includeInputVariables ? await this.#withItsForm({ ...candidate, task, structuredTask: null })
        : { ...candidate, task, structuredTask: await readListedHumanTaskDefinition(this.options.catalogs, candidate.registration.instance, task) };
      const needed = namesFor(item);
      if (JSON.stringify(needed) !== JSON.stringify(asked)) {
        detail = await this.#ask(candidate, taskId, needed);
        if (detail === null) return null;
        if (!isSameTask(detail.task, item.task)) throw new WorkTaskNotKnownError();
      }
    }
    if (!includeInputVariables && detail.inputVariables.length !== 0) throw new WorkSnapshotUnavailableError();
    return { item, inputVariables: structuredClone(detail.inputVariables) };
  }

  /** The task as the engine has it now, `null` where it has none. */
  async #ask({ registration }: WorkTaskCandidate, taskId: PublicWorkTaskId, inputVariableNames: readonly string[]) {
    const result = await this.options.gateway.readWorkDetail({
      locator: registration.locator,
      hostingProcessInstanceId: registration.instance.processInstanceId,
      taskId: structuredClone(taskId),
      inputVariableNames,
    });
    switch (result.status) {
      case "notFound":
      case "closed":
        return null;
      case "unknown":
      case "unavailable":
        throw new WorkTaskNotKnownError();
      case "unreadable":
        throw unreadableTasks(registration, result.cause);
      case "found":
        return result.detail;
    }
  }

  #currentTask({ registration }: WorkTaskCandidate, current: PublicWorkTask["task"]): SystemWorkTask["task"] {
    try {
      return projectEngineOpenWorkTask(current, registration.instance);
    } catch (cause: unknown) {
      throw unreadableTasks(registration, cause);
    }
  }

  /** A stored task without a form may be one whose catalog could not be read for the list (`readListedHumanTaskDefinition`). */
  async #withItsForm(item: SystemWorkTask): Promise<SystemWorkTask> {
    return item.structuredTask !== null ? item : { ...item, structuredTask: await this.readFormOf(item) };
  }
}

function inputVariableNamesFor(candidate: SystemWorkTask): readonly string[] {
  if (candidate.structuredTask !== null) {
    return candidate.structuredTask.taskDefinition.form.fields
      .map(({ key }) => key)
      .toSorted(compareStrings);
  }
  const metadata = candidate.task.metadata;
  return metadata !== undefined && "form" in metadata
    ? [metadata.form.fields[0].key]
    : [];
}

function withoutInputVariables(
  exact: ExactCurrentActorVisibleWorkTask,
): ActorVisibleSystemWorkTask {
  const { inputVariables: _inputVariables, ...visible } = exact;
  return visible;
}

function compareStrings(left: string, right: string): number {
  const leftScalars = [...left];
  const rightScalars = [...right];
  for (let index = 0; index < Math.min(leftScalars.length, rightScalars.length); index += 1) {
    const difference = Number(leftScalars[index]?.codePointAt(0)) -
      Number(rightScalars[index]?.codePointAt(0));
    if (difference !== 0) return difference;
  }
  return leftScalars.length - rightScalars.length;
}
