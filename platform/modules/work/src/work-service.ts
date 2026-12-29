import {
  decodeUnsupportedEntries,
  decodeUnsupportedTask,
  DiagnosedFailure,
  FailureDiagnosis,
} from "@bpmn-lean/platform-contracts";
import type {
  HumanTaskCatalogBindingIdentityV1,
  ListCeiling,
  PublicUnreadInstance,
  PublicUnsupportedTask,
  PublicWorkTask,
  PublicWorkTaskId,
  UnsupportedTask,
  WorkTaskSnapshot,
} from "@bpmn-lean/platform-contracts";
import type {
  ActorResolver,
  OperationsAuthorizationPolicy,
  TaskAuthorizationPolicy,
} from "@bpmn-lean/platform-identity-policy";
import { answerOrSilence, OpenRegistrations } from "@bpmn-lean/platform-recovery-runtime";

import type {
  BoundHumanTaskDefinitionV1,
  HumanTaskCatalogReader,
} from "./human-task-catalog-reader.js";
import {
  readListedHumanTaskDefinition,
  readBoundHumanTaskDefinitionByIdentity,
} from "./human-task-catalog-reader.js";
import type {
  KnownInstanceEnds,
  WorkClaimSnapshot,
  WorkProcessRegistration,
  WorkTaskReference,
} from "./work-contracts.js";
import {
  projectEngineOpenWorkTask,
  projectVisibleSystemWorkTask,
  projectWorkTaskSnapshot,
} from "./work-task-projection.js";

/**
 * `cause` is set only when a caught failure was met, which the HTTP boundary then reports, and `ceiling` only when the list
 * holds too much, so that the engine's state is not why there is none.
 */
export class WorkSnapshotUnavailableError extends Error {
  constructor(cause?: unknown, readonly ceiling: ListCeiling | null = null) {
    super("complete Work snapshot is unavailable", { cause });
    this.name = "WorkSnapshotUnavailableError";
  }
}

/** One task was looked for, and nobody can tell now whether it is still open. */
export class WorkTaskNotKnownError extends WorkSnapshotUnavailableError {
  constructor(cause?: unknown) {
    super(cause);
    this.name = "WorkTaskNotKnownError";
  }
}

/** The task is open, and nobody can tell now what it asks for or what its completion does. */
export class WorkTaskNeedsNotKnownError extends WorkTaskNotKnownError {
  constructor(cause?: unknown) {
    super(cause);
    this.name = "WorkTaskNeedsNotKnownError";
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

/** Whom to ask for a task: what is stored of it, or only its own instance where nothing is. */
export type WorkTaskCandidate = SystemWorkTask | (Pick<SystemWorkTask, "registration" | "claim"> & Readonly<{ task: null }>);

export type WorkTaskCandidateReader = Readonly<{
  findTaskCandidate(taskId: PublicWorkTaskId): Promise<WorkTaskCandidate | null>;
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
  getProcessRegistration(processInstanceId: string): Promise<WorkProcessRegistration | null>;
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
  ends: KnownInstanceEnds;
  actors: ActorResolver;
  authorization: TaskAuthorizationPolicy;
  operationsAuthorization: Pick<OperationsAuthorizationPolicy, "decide">;
  limits: Readonly<{ maxProcesses: number; maxTasks: number }>;
  catalogs: HumanTaskCatalogReader;
  /** Whether the engine has instances that Product 2 has not taken up, so that no list and no registration tells of them. */
  hasUnrecordedInstances(): Promise<boolean>;
  /**
   * Told once when an instance begins to be missing from the list by a failure, because the list itself goes on. Gets a
   * `DiagnosedFailure` for an instance whose tasks cannot be read, and another error where `ends` failed.
   */
  reportUnread(failure: Error): void;
}>;

type WorkObservation =
  | Readonly<{ status: "open"; tasks: readonly SystemWorkTask["task"][]; unsupportedTasks: readonly UnsupportedTask[] }>
  | Exclude<Awaited<ReturnType<WorkObservationGatewayPort["observeOpenWork"]>>, { status: "open" }>;

/** Freshly aggregates engine-owned task facts before applying actor policy. */
export class WorkService {
  readonly #options: WorkServiceOptions;
  readonly #open: OpenRegistrations<WorkProcessRegistration, WorkObservation>;
  readonly #endFailures = new Set<string>();

  constructor(options: WorkServiceOptions) {
    requirePositive(options.limits.maxProcesses, "maxProcesses");
    requirePositive(options.limits.maxTasks, "maxTasks");
    this.#options = options;
    this.#open = new OpenRegistrations<WorkProcessRegistration, WorkObservation>({
      limit: options.limits.maxProcesses,
      key: ({ instance }) => instance.processInstanceId,
      list: async (count, after) => await options.repository.listNonclosed(count, after),
      observe: async (registration) => await this.#observe(registration),
      record: async ({ instance }, observation) => await options.repository.recordObservation(instance.processInstanceId, observation),
      reportFailure: (registration, cause) => options.reportUnread(unreadableTasks(registration, cause)),
    });
  }

  async #observe({ locator, instance }: WorkProcessRegistration): Promise<WorkObservation> {
    const observed = await this.#options.gateway.observeOpenWork({ locator, hostingProcessInstanceId: instance.processInstanceId });
    if (observed.status === "unknown") return { status: await this.#hasKnownEnd(instance.processInstanceId) ? "closed" : "unknown" };
    this.#endFailures.delete(instance.processInstanceId);
    if (observed.status !== "open") return observed;
    try {
      return {
        status: "open",
        tasks: observed.openUserTasks.map((task) => projectEngineOpenWorkTask(task, instance)),
        unsupportedTasks: decodeUnsupportedEntries(observed.unsupportedTasks, "unsupportedTasks", decodeUnsupportedTask),
      };
    } catch (cause) {
      return { status: "unreadable", cause };
    }
  }

  /** A failure leaves the instance unknown, as it was without the question, and is told once while it lasts. */
  async #hasKnownEnd(processInstanceId: string): Promise<boolean> {
    try {
      const known = await this.#options.ends.hasKnownEnd(processInstanceId);
      this.#endFailures.delete(processInstanceId);
      return known;
    } catch (error: unknown) {
      if (!this.#endFailures.has(processInstanceId)) {
        this.#options.reportUnread(new Error("nobody told whether the end of an instance the engine does not know is known", { cause: error }));
      }
      this.#endFailures.add(processInstanceId);
      return false;
    }
  }

  async observeSystemTasks(): Promise<SystemWorkSnapshot> {
    const read = await this.#open.read();
    if (!read.complete) {
      const failure = read.failure && unreadableTasks(read.failure.registration, read.failure.cause);
      if (read.exceededLimit === undefined) throw failure ?? new WorkSnapshotUnavailableError();
      throw new WorkSnapshotUnavailableError(failure, { counted: "openInstances", limit: read.exceededLimit });
    }
    const unsupportedTasks = read.readings.flatMap(({ registration: { instance }, observed }) =>
      observed.unsupportedTasks.map((entry) => ({ hostingInstance: structuredClone(instance), entry })));
    const openTasks = read.readings.flatMap(({ registration, observed }) => observed.tasks.map((task) => ({ registration, task })));
    const { maxTasks } = this.#options.limits;
    if (openTasks.length + unsupportedTasks.length > maxTasks) {
      throw new WorkSnapshotUnavailableError(undefined, { counted: "entries", limit: maxTasks });
    }
    const tasks: SystemWorkTask[] = [];
    for (const { registration, task } of openTasks) tasks.push(await this.#systemTask(registration, task));
    const unread = read.unread.map(({ registration, ...mark }) => ({ hostingInstance: structuredClone(registration.instance), ...mark }));
    return { tasks, unsupportedTasks, unread };
  }

  async #systemTask(registration: WorkProcessRegistration, task: SystemWorkTask["task"]): Promise<SystemWorkTask> {
    return {
      registration: structuredClone(registration),
      task,
      claim: await this.#options.repository.getClaim({
        hostingProcessInstanceId: registration.instance.processInstanceId,
        taskId: task.id,
      }),
      structuredTask: await readListedHumanTaskDefinition(this.#options.catalogs, registration.instance, task.id),
    };
  }

  async listTasks(): Promise<WorkTaskSnapshot> {
    return projectWorkTaskSnapshot(await this.observeSystemTasks(), this.#options);
  }

  /**
   * Asks only the task's own instance where that is registered, so neither the ceiling of the list nor another instance's
   * silence keeps anybody from the task. Nobody tells which instance hosts a called one, so for its task all are asked.
   */
  async findVisibleTask(taskId: PublicWorkTaskId): Promise<ActorVisibleSystemWorkTask | null> {
    const registration = await this.#options.repository.getProcessRegistration(taskId.processInstanceId);
    const item = registration === null ? await this.#findInList(taskId) : await this.#findIn(registration, taskId);
    return item === null ? null : projectVisibleSystemWorkTask(item, this.#options.actors, this.#options.authorization);
  }

  async #findIn(registration: WorkProcessRegistration, taskId: PublicWorkTaskId): Promise<SystemWorkTask | null> {
    if (registration.observation === "closed") return null;
    const observed = await answerOrSilence(async () => await this.#observe(registration)).catch((error: unknown) => {
      throw new WorkTaskNotKnownError(error);
    });
    switch (observed?.status) {
      case undefined:
      case "unknown":
      case "unavailable":
        throw new WorkTaskNotKnownError();
      case "unreadable":
        throw new WorkTaskNotKnownError(unreadableTasks(registration, observed.cause));
      case "closed":
        await this.#options.repository.recordObservation(registration.instance.processInstanceId, "closed");
        return null;
      case "open": {
        const task = observed.tasks.find(({ id }) => sameTaskId(id, taskId));
        return task === undefined ? null : await this.#systemTask(registration, task);
      }
    }
  }

  async #findInList(taskId: PublicWorkTaskId): Promise<SystemWorkTask | null> {
    const { tasks, unread } = await this.observeSystemTasks();
    const matches = tasks.filter((item) => sameTaskId(item.task.id, taskId));
    // The task may belong to an instance that is missing from the list, so its absence is not known.
    if (matches.length > 1 || (matches.length === 0 && (unread.length !== 0 || await this.#options.hasUnrecordedInstances()))) {
      throw new WorkTaskNotKnownError();
    }
    return matches[0] ?? null;
  }

  async readStructuredTask(
    identity: HumanTaskCatalogBindingIdentityV1,
    elementId: string,
  ): Promise<BoundHumanTaskDefinitionV1 | null> {
    return await formOrFailure(readBoundHumanTaskDefinitionByIdentity(this.#options.catalogs, identity, elementId));
  }
}

/** A catalog that cannot be read tells neither that a task has a form nor that it has none. */
export async function formOrFailure(reading: Promise<BoundHumanTaskDefinitionV1 | null>): Promise<BoundHumanTaskDefinitionV1 | null> {
  return await reading.catch((cause: unknown) => { throw new WorkTaskNeedsNotKnownError(cause); });
}

/** Names the instance, because the list goes on without it. */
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
