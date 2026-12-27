import {
  decodeUnsupportedEntries,
  decodeUnsupportedTask,
  DiagnosedFailure,
  FailureDiagnosis,
} from "@bpmn-lean/platform-contracts";
import type {
  HumanTaskCatalogBindingIdentityV1,
  PublicUnreadInstance,
  PublicUnsupportedTask,
  PublicWorkTask,
  PublicWorkTaskId,
  WorkTaskSnapshot,
} from "@bpmn-lean/platform-contracts";
import type {
  ActorResolver,
  OperationsAuthorizationPolicy,
  TaskAuthorizationPolicy,
} from "@bpmn-lean/platform-identity-policy";
import { OpenRegistrations } from "@bpmn-lean/platform-recovery-runtime";

import type {
  BoundHumanTaskDefinitionV1,
  HumanTaskCatalogReader,
} from "./human-task-catalog-reader.js";
import {
  readBoundHumanTaskDefinition,
  readBoundHumanTaskDefinitionByIdentity,
} from "./human-task-catalog-reader.js";
import type {
  WorkClaimSnapshot,
  WorkProcessRegistration,
  WorkTaskReference,
} from "./work-contracts.js";
import {
  projectEngineOpenWorkTask,
  projectVisibleSystemWorkTask,
  projectWorkTaskSnapshot,
} from "./work-task-projection.js";

/** `cause` is set only when a caught failure made the snapshot unavailable, which the HTTP boundary then reports. */
export class WorkSnapshotUnavailableError extends Error {
  constructor(cause?: unknown) {
    super("complete Work snapshot is unavailable", { cause });
    this.name = "WorkSnapshotUnavailableError";
  }
}

export type SystemWorkTask = Readonly<{
  registration: WorkProcessRegistration;
  task: PublicWorkTask["task"];
  claim: WorkClaimSnapshot;
  structuredTask: BoundHumanTaskDefinitionV1 | null;
}>;

/** Every open task before actor policy: the ones Work presents and the notices of the ones it cannot. */
export type SystemWorkSnapshot = Readonly<{
  tasks: readonly SystemWorkTask[];
  unsupportedTasks: readonly PublicUnsupportedTask[];
  /** The open instances whose tasks are missing here, because they could not be read. */
  unread: readonly PublicUnreadInstance[];
}>;

export type ActorVisibleSystemWorkTask = SystemWorkTask & Readonly<{
  publicTask: PublicWorkTask;
}>;

export type WorkVisibleTaskReader = Readonly<{
  findVisibleTask(taskId: PublicWorkTaskId): Promise<ActorVisibleSystemWorkTask | null>;
}>;

export type ExactCurrentActorVisibleWorkTask = ActorVisibleSystemWorkTask & Readonly<{
  inputVariables: readonly unknown[];
}>;

export type WorkExactTaskDetailReader = Readonly<{
  findVisibleTaskDetail(
    taskId: PublicWorkTaskId,
  ): Promise<ExactCurrentActorVisibleWorkTask | null>;
}>;

export type WorkTaskCandidateReader = Readonly<{
  findTaskCandidate(taskId: PublicWorkTaskId): Promise<SystemWorkTask | null>;
}>;

export type WorkStructuredTaskReader = Readonly<{
  readStructuredTask(
    identity: HumanTaskCatalogBindingIdentityV1,
    elementId: string,
  ): Promise<BoundHumanTaskDefinitionV1 | null>;
}>;

export type WorkTaskAccess = WorkVisibleTaskReader & WorkStructuredTaskReader;

type WorkRepositoryPort = Readonly<{
  listNonclosed(limit: number, after?: WorkProcessRegistration): Promise<ReadonlyArray<WorkProcessRegistration>>;
  recordObservation(
    processInstanceId: string,
    observation: "active" | "closed" | "indeterminate",
  ): Promise<void>;
  getClaim(task: WorkTaskReference): Promise<WorkClaimSnapshot>;
}>;

type WorkObservationGatewayPort = Readonly<{
  observeOpenWork(request: Readonly<{
    locator: string;
    hostingProcessInstanceId: string;
  }>): Promise<
    // Declared as unknown because the engine's published task is a superset the Work contract
    // narrows; typing it as the Work shape hid every engine field addition until the wire broke.
    | Readonly<{ status: "open"; openUserTasks: readonly unknown[]; unsupportedTasks: readonly unknown[] }>
    | Readonly<{ status: "unreadable"; cause: unknown }>
    | Readonly<{ status: "closed" | "unknown" | "unavailable" }>
  >;
}>;

type WorkServiceOptions = Readonly<{
  repository: WorkRepositoryPort;
  gateway: WorkObservationGatewayPort;
  actors: ActorResolver;
  authorization: TaskAuthorizationPolicy;
  operationsAuthorization: Pick<OperationsAuthorizationPolicy, "decide">;
  limits: Readonly<{ maxProcesses: number; maxTasks: number }>;
  catalogs: HumanTaskCatalogReader;
}>;

/** Freshly aggregates engine-owned task facts before applying actor policy. */
export class WorkService {
  readonly #options: WorkServiceOptions;
  readonly #open: OpenRegistrations<WorkProcessRegistration>;

  constructor(options: WorkServiceOptions) {
    requirePositive(options.limits.maxProcesses, "maxProcesses");
    requirePositive(options.limits.maxTasks, "maxTasks");
    this.#options = options;
    this.#open = new OpenRegistrations({
      limit: options.limits.maxProcesses,
      list: async (count, after) => await options.repository.listNonclosed(count, after),
      observe: async (registration) => await this.#observe(registration),
      recordClosed: async ({ instance }) => await options.repository.recordObservation(instance.processInstanceId, "closed"),
    });
  }

  async #observe(registration: WorkProcessRegistration) {
    return await this.#options.gateway.observeOpenWork({
      locator: registration.locator,
      hostingProcessInstanceId: registration.instance.processInstanceId,
    });
  }

  async observeSystemTasks(): Promise<SystemWorkSnapshot> {
    const read = await this.#open.read();
    if (!read.complete) {
      throw read.unread === undefined ? new WorkSnapshotUnavailableError() : unreadableTasks(read.unread.registration, read.unread.cause);
    }
    const tasks: SystemWorkTask[] = [];
    const unsupportedTasks: PublicUnsupportedTask[] = [];
    for (const registration of read.registrations) {
      const observation = await this.#observe(registration).catch((error: unknown) => {
        throw unreadableTasks(registration, error);
      });
      switch (observation.status) {
        case "closed":
          await this.#options.repository.recordObservation(
            registration.instance.processInstanceId,
            "closed",
          );
          break;
        case "unknown":
        case "unavailable":
          await this.#options.repository.recordObservation(
            registration.instance.processInstanceId,
            "indeterminate",
          );
          throw new WorkSnapshotUnavailableError();
        case "unreadable":
          throw unreadableTasks(registration, observation.cause);
        case "open":
          await this.#options.repository.recordObservation(
            registration.instance.processInstanceId,
            "active",
          );
          for (const entry of decodeUnsupportedTasks(observation.unsupportedTasks, registration)) {
            unsupportedTasks.push({ hostingInstance: structuredClone(registration.instance), entry });
          }
          for (const task of observation.openUserTasks) {
            if (tasks.length + unsupportedTasks.length >= this.#options.limits.maxTasks) {
              throw new WorkSnapshotUnavailableError();
            }
            const exactTask = projectOpenTask(task, registration);
            const reference = {
              hostingProcessInstanceId: registration.instance.processInstanceId,
              taskId: exactTask.id,
            };
            tasks.push({
              registration: structuredClone(registration),
              task: exactTask,
              claim: await this.#options.repository.getClaim(reference),
              structuredTask: await readBoundHumanTaskDefinition(
                this.#options.catalogs,
                registration.instance,
                exactTask.id.elementId,
              ),
            });
          }
          break;
      }
    }
    if (tasks.length + unsupportedTasks.length > this.#options.limits.maxTasks) throw new WorkSnapshotUnavailableError();
    return { tasks, unsupportedTasks, unread: [] };
  }

  async listTasks(): Promise<WorkTaskSnapshot> {
    return projectWorkTaskSnapshot(await this.observeSystemTasks(), this.#options);
  }

  async findVisibleTask(
    taskId: PublicWorkTaskId,
  ): Promise<ActorVisibleSystemWorkTask | null> {
    const matches = (await this.observeSystemTasks()).tasks.filter((item) =>
      sameTaskId(item.task.id, taskId)
    );
    if (matches.length > 1) throw new WorkSnapshotUnavailableError();
    return matches.length === 0
      ? null
      : projectVisibleSystemWorkTask(
          matches[0]!,
          this.#options.actors,
          this.#options.authorization,
        );
  }

  async readStructuredTask(
    identity: HumanTaskCatalogBindingIdentityV1,
    elementId: string,
  ): Promise<BoundHumanTaskDefinitionV1 | null> {
    return readBoundHumanTaskDefinitionByIdentity(
      this.#options.catalogs,
      identity,
      elementId,
    );
  }
}

function projectOpenTask(task: unknown, registration: WorkProcessRegistration): SystemWorkTask["task"] {
  try {
    return projectEngineOpenWorkTask(task, registration.instance);
  } catch (error: unknown) {
    throw unreadableTasks(registration, error);
  }
}

function decodeUnsupportedTasks(value: unknown, registration: WorkProcessRegistration) {
  try {
    return decodeUnsupportedEntries(value, "unsupportedTasks", decodeUnsupportedTask);
  } catch (error: unknown) {
    throw unreadableTasks(registration, error);
  }
}

/** Names the instance, because one instance fails the read of every other one's tasks. */
export function unreadableTasks(registration: Pick<WorkProcessRegistration, "instance">, cause: unknown): DiagnosedFailure {
  const { processInstanceId } = registration.instance;
  return new DiagnosedFailure(FailureDiagnosis.OpenTasksUnreadable, { processInstanceId, cause });
}

function sameTaskId(left: PublicWorkTaskId, right: PublicWorkTaskId): boolean {
  return left.processInstanceId === right.processInstanceId &&
    left.elementId === right.elementId &&
    left.activation === right.activation;
}

function requirePositive(value: number, label: string): void {
  if (!Number.isSafeInteger(value) || value <= 0) {
    throw new TypeError(`${label} must be a positive safe integer`);
  }
}
