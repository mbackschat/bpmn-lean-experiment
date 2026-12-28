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
  UnsupportedTask,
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
import { askForKnownEnd, KnownEndSilenceError } from "./known-instance-end.js";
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

/** Well below the silence after which a list gives the engine up, so that a slow question is never taken for a silent engine. */
const knownEndLimitMs = 1_000;

/** A list above its ceiling asks one instance after another, and must not wait for each of them on a port that is silent. */
const restAfterSilenceMs = 30_000;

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
  ends: KnownInstanceEnds;
  actors: ActorResolver;
  authorization: TaskAuthorizationPolicy;
  operationsAuthorization: Pick<OperationsAuthorizationPolicy, "decide">;
  limits: Readonly<{ maxProcesses: number; maxTasks: number }>;
  catalogs: HumanTaskCatalogReader;
  /** Told once when an instance begins to be missing from the list by a failure, because the list itself goes on. */
  /** Gets a `DiagnosedFailure` for an instance whose tasks cannot be read, and another error where `ends` gave no answer. */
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
  #endsSilentSinceEpochMs: number | null = null;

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
    if (this.#endsSilentSinceEpochMs !== null && Date.now() < this.#endsSilentSinceEpochMs + restAfterSilenceMs) return false;
    try {
      const known = await askForKnownEnd(this.#options.ends, processInstanceId, knownEndLimitMs);
      this.#endsSilentSinceEpochMs = null;
      this.#endFailures.delete(processInstanceId);
      return known;
    } catch (error: unknown) {
      const silent = error instanceof KnownEndSilenceError;
      const told = silent ? this.#endsSilentSinceEpochMs !== null : this.#endFailures.has(processInstanceId);
      if (silent) this.#endsSilentSinceEpochMs = Date.now();
      else this.#endFailures.add(processInstanceId);
      if (!told) {
        this.#options.reportUnread(new Error("nobody told whether the end of an instance the engine does not know is known", { cause: error }));
      }
      return false;
    }
  }

  async observeSystemTasks(): Promise<SystemWorkSnapshot> {
    const read = await this.#open.read();
    if (!read.complete) {
      throw read.failure === undefined ? new WorkSnapshotUnavailableError() : unreadableTasks(read.failure.registration, read.failure.cause);
    }
    const unsupportedTasks = read.readings.flatMap(({ registration: { instance }, observed }) =>
      observed.unsupportedTasks.map((entry) => ({ hostingInstance: structuredClone(instance), entry })));
    const openTasks = read.readings.flatMap(({ registration, observed }) => observed.tasks.map((task) => ({ registration, task })));
    if (openTasks.length + unsupportedTasks.length > this.#options.limits.maxTasks) throw new WorkSnapshotUnavailableError();
    const tasks: SystemWorkTask[] = [];
    for (const { registration, task } of openTasks) {
      tasks.push({
        registration: structuredClone(registration),
        task,
        claim: await this.#options.repository.getClaim({
          hostingProcessInstanceId: registration.instance.processInstanceId,
          taskId: task.id,
        }),
        structuredTask: await readBoundHumanTaskDefinition(this.#options.catalogs, registration.instance, task.id.elementId),
      });
    }
    const unread = read.unread.map(({ registration, ...mark }) => ({ hostingInstance: structuredClone(registration.instance), ...mark }));
    return { tasks, unsupportedTasks, unread };
  }

  async listTasks(): Promise<WorkTaskSnapshot> {
    return projectWorkTaskSnapshot(await this.observeSystemTasks(), this.#options);
  }

  async findVisibleTask(
    taskId: PublicWorkTaskId,
  ): Promise<ActorVisibleSystemWorkTask | null> {
    const { tasks, unread } = await this.observeSystemTasks();
    const matches = tasks.filter((item) => sameTaskId(item.task.id, taskId));
    // The task may belong to an instance that is missing from the list, so its absence is not known.
    if (matches.length > 1 || (matches.length === 0 && unread.length !== 0)) throw new WorkSnapshotUnavailableError();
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
