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
  catalogIdentityFor,
  readBoundHumanTaskDefinitionByIdentity,
} from "./human-task-catalog-reader.js";
import type {
  ActorVisibleSystemWorkTask,
  ExactCurrentActorVisibleWorkTask,
  SystemWorkTask,
  WorkTaskAccess,
  WorkTaskCandidate,
  WorkTaskCandidateReader,
  WorkExactTaskDetailReader,
} from "./work-service.js";
import { unreadableTasks, WorkSnapshotUnavailableError, WorkTaskNotKnownError } from "./work-service.js";
import { projectEngineOpenWorkTask, projectVisibleSystemWorkTask } from "./work-task-projection.js";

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
  implements WorkTaskAccess, WorkExactTaskDetailReader {
  constructor(private readonly options: ExactCurrentWorkTaskReaderOptions) {}

  async findVisibleTask(
    taskId: PublicWorkTaskId,
  ): Promise<ActorVisibleSystemWorkTask | null> {
    const exact = await this.#read(taskId, false);
    return exact === null ? null : withoutInputVariables(exact);
  }

  async findVisibleTaskDetail(
    taskId: PublicWorkTaskId,
  ): Promise<ExactCurrentActorVisibleWorkTask | null> {
    return this.#read(taskId, true);
  }

  async readStructuredTask(
    identity: HumanTaskCatalogBindingIdentityV1,
    elementId: string,
  ): Promise<BoundHumanTaskDefinitionV1 | null> {
    return readBoundHumanTaskDefinitionByIdentity(
      this.options.catalogs,
      structuredClone(identity),
      elementId,
    );
  }

  async #read(
    taskId: PublicWorkTaskId,
    includeInputVariables: boolean,
  ): Promise<ExactCurrentActorVisibleWorkTask | null> {
    const candidate = await this.options.candidates.findTaskCandidate(structuredClone(taskId));
    if (candidate === null) return null;
    const namesFor = (item: SystemWorkTask) => includeInputVariables ? inputVariableNamesFor(item) : [];
    let item = candidate.task === null ? null : candidate;
    const asked = item === null ? [] : namesFor(item);
    let detail = await this.#ask(candidate, taskId, asked);
    if (detail === null) return null;
    if (item === null || !sameTask(detail.task, item.task)) {
      // Nothing was stored of the task, or it has changed since: the engine's own word stands for it.
      item = await this.#currentItem(candidate, detail.task);
      const needed = namesFor(item);
      if (JSON.stringify(needed) !== JSON.stringify(asked)) {
        detail = await this.#ask(candidate, taskId, needed);
        if (detail === null) return null;
        if (!sameTask(detail.task, item.task)) throw new WorkTaskNotKnownError();
      }
    }
    if (!includeInputVariables && detail.inputVariables.length !== 0) throw new WorkSnapshotUnavailableError();
    const visible = projectVisibleSystemWorkTask(item, this.options.actors, this.options.authorization);
    return visible === null ? null : { ...visible, inputVariables: structuredClone(detail.inputVariables) };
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

  async #currentItem(candidate: WorkTaskCandidate, current: PublicWorkTask["task"]): Promise<SystemWorkTask> {
    const { registration, claim } = candidate;
    let task: SystemWorkTask["task"];
    try {
      task = projectEngineOpenWorkTask(current, registration.instance);
    } catch (cause: unknown) {
      throw unreadableTasks(registration, cause);
    }
    const structuredTask = candidate.task === null
      ? await readBoundHumanTaskDefinitionByIdentity(this.options.catalogs, catalogIdentityFor(registration.instance), task.id.elementId)
      : candidate.structuredTask;
    return { registration, claim, task, structuredTask };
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

function sameTask(
  left: PublicWorkTask["task"],
  right: PublicWorkTask["task"],
): boolean {
  return JSON.stringify(left) === JSON.stringify(right);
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
