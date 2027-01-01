import type {
  ProjectionRead,
  PublicWorkTaskId,
  WorkTaskSnapshot,
} from "@bpmn-lean/platform-contracts";
import type { PostgresqlWorkRepository } from "./postgresql-work-repository.js";
import type { PostgresqlWorkSnapshotReader } from "./postgresql-work-snapshot-reader.js";
import type { PostgresqlWorkTaskLookup } from "./postgresql-work-task-lookup.js";
import type { EntrySearch } from "./instance-business-keys.js";
import type { WorkTaskCandidate } from "./work-service.js";
import { WorkTaskNotFoundError, WorkTaskNotRecordedYetError } from "./work-service.js";
import { findWorkTasks, requireClaimOverseer, WorkTaskList } from "./work-task-projection.js";
import type { WorkTaskPolicies } from "./work-task-projection.js";

export type PostgresqlWorkSnapshotServiceOptions = WorkTaskPolicies & Readonly<{
  /** How many tasks the list shows; the rest are counted. */
  shownTasks: number;
  reader: Pick<PostgresqlWorkSnapshotReader, "read">;
  lookup: Pick<PostgresqlWorkTaskLookup, "find">;
  registrations: Pick<PostgresqlWorkRepository, "getProcessRegistration" | "getClaim">;
  /** The instances through which one was called, if it is a called one, its caller first. */
  callersOf(processInstanceId: string): readonly string[];
  /** What the engine tells of an instance without a registration (`InstanceWithoutRecord` of the Operate module). */
  withoutRecord(processInstanceId: string): Promise<"none" | "running" | "unknown" | "tooEarly">;
}>;

/** Applies existing actor visibility and claimability to one complete shared image. */
export class PostgresqlWorkSnapshotService {
  readonly #options: PostgresqlWorkSnapshotServiceOptions;

  constructor(options: PostgresqlWorkSnapshotServiceOptions) {
    this.#options = options;
  }

  /** With `search` the tasks that it finds among all of the `list` that the actor may see. */
  async listTasks(search?: EntrySearch, list?: WorkTaskList): Promise<ProjectionRead<WorkTaskSnapshot>> {
    // Before anything is read for somebody who may not have it.
    if (list === WorkTaskList.Claimed) requireClaimOverseer(this.#options);
    const read = await this.#options.reader.read();
    return {
      value: await findWorkTasks(read.value, this.#options, this.#options.shownTasks, search, list),
      freshness: read.freshness === null ? null : { ...read.freshness },
    };
  }

  /**
   * Whom to ask for a task, however old the list is and however many instances are open. `null` says that it is gone, which only the
   * engine tells: its instance is over. A list may lack a task for as long as Temporal's list lacks its step, so one that is not stored
   * comes without itself, for the engine to tell; a called instance's identity names those that may host it.
   */
  async findTaskCandidate(taskId: PublicWorkTaskId): Promise<WorkTaskCandidate | null> {
    const { lookup, registrations } = this.#options;
    const stored = await lookup.find(taskId);
    if (stored !== null) return stored.registration.observation === "closed" ? null : stored;
    const { processInstanceId } = taskId;
    const mayHost = [processInstanceId, ...this.#options.callersOf(processInstanceId)];
    for (const hostingProcessInstanceId of mayHost) {
      const registration = await registrations.getProcessRegistration(hostingProcessInstanceId);
      if (registration === null) continue;
      if (registration.observation === "closed") return null;
      return { registration, task: null, storedClaim: await registrations.getClaim({ hostingProcessInstanceId, taskId }) };
    }
    // A called instance is part of the one that hosts it, which the engine knows by that one's identity alone.
    switch (await this.#options.withoutRecord(mayHost.at(-1)!)) {
      case "none": return null;
      case "running": throw new WorkTaskNotRecordedYetError();
      case "tooEarly": throw new WorkTaskNotFoundError(true);
      case "unknown": throw new WorkTaskNotFoundError();
    }
  }
}
