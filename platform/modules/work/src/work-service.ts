import {
  decodeUnsupportedEntries,
  decodeUnsupportedTask,
  DiagnosedFailure,
  FailureDiagnosis,
  publicAgedReadings,
  UnreadCause,
} from "@bpmn-lean/platform-contracts";
import type {
  HumanTaskCatalogBindingIdentityV1,
  LaterActionMark,
  PublicAgedReadings,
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
import { answerOrSilence, localReadingMaxAgeMs, OpenRegistrations } from "@bpmn-lean/platform-recovery-runtime";

import type {
  BoundHumanTaskDefinitionV1,
  HumanTaskCatalogReader,
} from "./human-task-catalog-reader.js";
import {
  readListedHumanTaskDefinition,
  readBoundHumanTaskDefinitionByIdentity,
  readHumanTaskDefinition,
} from "./human-task-catalog-reader.js";
import { WorkTaskList } from "./task-order.js";
import type {
  KnownInstanceEnds,
  ListedWorkRegistration,
  WorkClaimSnapshot,
  WorkProcessRegistration,
  WorkTaskReference,
} from "./work-contracts.js";
import { leftOutTasks } from "./work-repository-values.js";
import {
  findWorkTasks,
  projectEngineOpenWorkTask,
  projectVisibleSystemWorkTask,
  requireClaimOverseer,
} from "./work-task-projection.js";
import type { WorkTaskPageSize, WorkTaskQuestion } from "./work-task-projection.js";

/** `cause` is set only when a caught failure was met, which the HTTP boundary then reports. */
export class WorkSnapshotUnavailableError extends Error {
  constructor(cause?: unknown) {
    super("the Work snapshot is unavailable", { cause });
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

/** A task that nobody could be asked for, or that none of the open instances read has, while not all of them could be read. */
export class WorkTaskNotFoundError extends WorkTaskNotKnownError {
  /** `isTooEarly` says that Temporal knows no such Process instance, and that this counts once the engine has been found for an hour. */
  constructor(readonly isTooEarly = false) {
    super();
    this.name = "WorkTaskNotFoundError";
  }
}

/** The engine has the task's Process instance, and Product 2 has not taken it up yet, so that nobody can say more of the task until then. */
export class WorkTaskNotRecordedYetError extends WorkTaskNotKnownError {
  constructor() {
    super();
    this.name = "WorkTaskNotRecordedYetError";
  }
}

/** What the contract tells of a task, and whom its model names for it, which nobody is told who may not know who holds the task. */
export type OpenWorkTask = PublicWorkTask["task"] & Readonly<{ namedPerson?: string }>;

export type SystemWorkTask = Readonly<{
  registration: WorkProcessRegistration;
  task: OpenWorkTask;
  /** What is stored of the claim. Who holds the task tells `holdingOf`, since one that names a person is held before anything is stored. */
  storedClaim: WorkClaimSnapshot;
  structuredTask: BoundHumanTaskDefinitionV1 | null;
}> & LaterActionMark;

/** A task of the whole image. `place` is the number of its instance in the order of registration, which stays the same for as long as it is open. */
export type ListedWorkTask = SystemWorkTask & Readonly<{ place: number }>;

/** Every open task before actor policy: the ones Work presents and the notices of the ones it cannot. */
export type SystemWorkSnapshot = Readonly<{
  tasks: readonly ListedWorkTask[];
  unsupportedTasks: readonly PublicUnsupportedTask[];
  /** The open instances whose tasks are missing here, because they could not be read. */
  unread: readonly PublicUnreadInstance[];
  /** One time for each unreadable instance whose registration is damaged, too, so that nobody can say which it is. */
  unnamedSinceEpochMs?: readonly number[];
  /** How many instances have no registration any more, so that nothing is known of them. Present exactly when there are any. */
  lostRecords?: number;
  /** Present exactly when an instance was read longer ago than the permitted age. */
  aged?: PublicAgedReadings;
  /** Since when each open instance that was read has been asked itself, present where the list follows the changes that the engine reports. */
  everyInstanceAskedSinceEpochMs?: number;
}>;

export type ActorVisibleSystemWorkTask = SystemWorkTask & Readonly<{
  publicTask: PublicWorkTask;
}>;

export type WorkVisibleTaskReader = Readonly<{
  findVisibleTask(taskId: PublicWorkTaskId): Promise<ActorVisibleSystemWorkTask | null>;
}>;

/** An open task, whoever may see it. Whoever asks decides first whether the actor may know of it. */
export type WorkTaskReader = Readonly<{
  findTask(taskId: PublicWorkTaskId): Promise<SystemWorkTask | null>;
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
export type WorkTaskCandidate = SystemWorkTask | (Pick<SystemWorkTask, "registration" | "storedClaim"> & Readonly<{ task: null }>);

export type WorkTaskCandidateReader = Readonly<{
  findTaskCandidate(taskId: PublicWorkTaskId): Promise<WorkTaskCandidate | null>;
}>;

export type WorkStructuredTaskReader = Readonly<{
  readStructuredTask(
    identity: HumanTaskCatalogBindingIdentityV1,
    elementId: string,
  ): Promise<BoundHumanTaskDefinitionV1 | null>;
  /** The form of an open task, read anew. */
  readFormOf(item: Pick<SystemWorkTask, "registration" | "task">): Promise<BoundHumanTaskDefinitionV1 | null>;
}>;

export type WorkTaskAccess = WorkVisibleTaskReader & WorkStructuredTaskReader;

type WorkRepositoryPort = Readonly<{
  listNonclosed(limit: number, after?: WorkProcessRegistration): Promise<ReadonlyArray<ListedWorkRegistration>>;
  /** The instances not closed whose own registration cannot be read, which `listNonclosed` passes over. */
  listUnreadable(): Promise<ReadonlyArray<Readonly<{ processInstanceId: string; cause: unknown }>>>;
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
  /** How many instances one look at the list asks the engine for, how many tasks a page shows, and up to how many tasks the list is counted. */
  limits: Readonly<{ maxProcesses: number }> & WorkTaskPageSize;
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

/** Aggregates engine-owned task facts, as new as the look at them where there are not too many, before applying actor policy. */
export class WorkService {
  readonly #options: WorkServiceOptions;
  readonly #open: OpenRegistrations<ListedWorkRegistration, WorkObservation>;
  readonly #endFailures = new Set<string>();
  /** Since when each open instance with a claim that cannot be read is known to have one. */
  #claimsUnreadSince: ReadonlyMap<string, number> = new Map();
  /** Since when each open instance whose own registration is damaged is known to be. */
  #damagedSince: ReadonlyMap<string, number> = new Map();

  constructor(options: WorkServiceOptions) {
    requirePositive(options.limits.maxProcesses, "maxProcesses");
    requirePositive(options.limits.shownTasks, "shownTasks");
    requirePositive(options.limits.countedTasks, "countedTasks");
    this.#options = options;
    this.#open = new OpenRegistrations<ListedWorkRegistration, WorkObservation>({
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
      throw read.failure === undefined ? new WorkSnapshotUnavailableError() : unreadableTasks(read.failure.registration, read.failure.cause);
    }
    const { tasks, claimsUnread } = await this.#claimedTasks(read.readings);
    const shown = read.readings.filter(({ registration: { instance } }) => !claimsUnread.has(instance.processInstanceId));
    const unsupportedTasks = shown.flatMap(({ registration: { instance }, observed }) =>
      observed.unsupportedTasks.map((entry) => ({ hostingInstance: structuredClone(instance), entry })));
    const unread = [...read.unread.map(({ registration, ...mark }) => ({ hostingInstance: structuredClone(registration.instance), ...mark })), ...claimsUnread.values()];
    const unnamedSinceEpochMs = await this.#unnamed();
    const times = shown.map(({ readEpochMs }) => readEpochMs);
    const aged = publicAgedReadings(times, {
      openInstances: times.length + unread.length + unnamedSinceEpochMs.length, lastReadingEpochMs: Math.max(0, ...times), nowEpochMs: Date.now(), maxAgeMs: localReadingMaxAgeMs,
    });
    return { tasks, unsupportedTasks, unread, ...(unnamedSinceEpochMs.length === 0 ? {} : { unnamedSinceEpochMs }), ...(aged === null ? {} : { aged }) };
  }

  /** The tasks with their claims, and each instance of which a claim cannot be read, without its tasks; it is reported when it begins to be one. */
  async #claimedTasks(readings: readonly Readonly<{ registration: ListedWorkRegistration; observed: Readonly<{ tasks: readonly SystemWorkTask["task"][] }> }>[]) {
    const before = this.#claimsUnreadSince;
    const tasks: ListedWorkTask[] = [];
    const claimsUnread = new Map<string, SystemWorkSnapshot["unread"][number]>();
    for (const { registration: { place, ...registration }, observed } of readings) {
      const { instance } = registration;
      try {
        const own: ListedWorkTask[] = [];
        for (const task of observed.tasks) own.push({ ...await this.#systemTask(registration, task), place });
        tasks.push(...own);
      } catch (error: unknown) {
        if (!(error instanceof DiagnosedFailure)) throw error;
        const since = before.get(instance.processInstanceId);
        claimsUnread.set(instance.processInstanceId, { hostingInstance: structuredClone(instance), cause: UnreadCause.Unreadable, sinceEpochMs: since ?? Date.now() });
        if (since === undefined) this.#options.reportUnread(error);
      }
    }
    this.#claimsUnreadSince = new Map([...claimsUnread].map(([id, { sinceEpochMs }]) => [id, sinceEpochMs]));
    return { tasks, claimsUnread };
  }

  /** One time for each open instance that nobody can name; each is reported when it begins to be one. */
  async #unnamed(): Promise<readonly number[]> {
    const before = this.#damagedSince;
    const damaged = await this.#options.repository.listUnreadable();
    const since = new Map(damaged.map(({ processInstanceId: id }) => [id, before.get(id) ?? Date.now()]));
    this.#damagedSince = since;
    for (const { processInstanceId, cause } of damaged) {
      if (!before.has(processInstanceId)) this.#options.reportUnread(leftOutTasks(processInstanceId, cause));
    }
    return [...since.values()];
  }

  async #systemTask(registration: WorkProcessRegistration, task: SystemWorkTask["task"]): Promise<SystemWorkTask> {
    return {
      registration: structuredClone(registration),
      task,
      storedClaim: await this.#options.repository.getClaim({
        hostingProcessInstanceId: registration.instance.processInstanceId,
        taskId: task.id,
      }),
      structuredTask: await readListedHumanTaskDefinition(this.#options.catalogs, registration.instance, task),
    };
  }

  /** One page of a list, with a search among all of its tasks that the actor may see. */
  async listTasks(question: WorkTaskQuestion = {}): Promise<WorkTaskSnapshot> {
    // Before anything is read for somebody who may not have it.
    if (question.list === WorkTaskList.Claimed) requireClaimOverseer(this.#options);
    return await findWorkTasks(await this.observeSystemTasks(), this.#options, this.#options.limits, question);
  }

  /**
   * Asks only the task's own instance where that is registered, so neither the number of instances nor another one's silence
   * keeps anybody from the task. Nobody tells which instance hosts a called one, so its task is looked for in all of them.
   */
  async findTask(taskId: PublicWorkTaskId): Promise<SystemWorkTask | null> {
    const registration = await this.#options.repository.getProcessRegistration(taskId.processInstanceId);
    return registration === null ? await this.#findInList(taskId) : await this.#findIn(registration, taskId);
  }

  async findVisibleTask(taskId: PublicWorkTaskId): Promise<ActorVisibleSystemWorkTask | null> {
    const item = await this.findTask(taskId);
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
    // Asked before the list, which then has an instance that is taken up between the two.
    const isAllRecorded = !await this.#options.hasUnrecordedInstances();
    let system = await this.observeSystemTasks();
    const matches = () => system.tasks.filter((item) => sameTaskId(item.task.id, taskId));
    // A look asks a part of many instances only, so it goes on while each one still brings some that nobody has read yet.
    for (let before = Infinity; matches().length === 0 && notReadYet(system) > 0 && notReadYet(system) < before;) {
      before = notReadYet(system);
      system = await this.observeSystemTasks();
    }
    const [found, ...others] = matches();
    if (others.length !== 0) throw new WorkTaskNotKnownError();
    // The reading may be an older one, so the instance itself is asked again.
    if (found !== undefined) return await this.#findIn(found.registration, taskId);
    // The task may belong to an instance that is missing from the list or was read before it, so its absence is not known.
    if (system.unread.length !== 0 || system.unnamedSinceEpochMs !== undefined || system.aged !== undefined || !isAllRecorded) throw new WorkTaskNotFoundError();
    return null;
  }

  async readStructuredTask(
    identity: HumanTaskCatalogBindingIdentityV1,
    elementId: string,
  ): Promise<BoundHumanTaskDefinitionV1 | null> {
    return await formOrFailure(readBoundHumanTaskDefinitionByIdentity(this.#options.catalogs, identity, elementId));
  }

  async readFormOf({ registration, task }: Pick<SystemWorkTask, "registration" | "task">): Promise<BoundHumanTaskDefinitionV1 | null> {
    return await formOrFailure(readHumanTaskDefinition(this.#options.catalogs, registration.instance, task));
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

function notReadYet({ unread }: SystemWorkSnapshot): number {
  return unread.filter(({ cause }) => cause === UnreadCause.NotReadYet).length;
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
