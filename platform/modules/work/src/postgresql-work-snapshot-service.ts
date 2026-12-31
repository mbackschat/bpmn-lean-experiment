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
import { WorkTaskNotFoundError } from "./work-service.js";
import { findWorkTasks } from "./work-task-projection.js";
import type { WorkTaskPolicies } from "./work-task-projection.js";

export type PostgresqlWorkSnapshotServiceOptions = WorkTaskPolicies & Readonly<{
  /** How many tasks the list shows; the rest are counted. */
  shownTasks: number;
  reader: Pick<PostgresqlWorkSnapshotReader, "read">;
  lookup: Pick<PostgresqlWorkTaskLookup, "find" | "isKnownAbsent">;
  registrations: Pick<PostgresqlWorkRepository, "getProcessRegistration" | "getClaim">;
  /** Whether the engine has instances that Product 2 has not taken up, so that no list and no registration tells of them. */
  hasUnrecordedInstances(): Promise<boolean>;
}>;

/** Applies existing actor visibility and claimability to one complete shared image. */
export class PostgresqlWorkSnapshotService {
  readonly #options: PostgresqlWorkSnapshotServiceOptions;

  constructor(options: PostgresqlWorkSnapshotServiceOptions) {
    this.#options = options;
  }

  /** With `search` the tasks that it finds among all that the actor may see. */
  async listTasks(search?: EntrySearch): Promise<ProjectionRead<WorkTaskSnapshot>> {
    const read = await this.#options.reader.read();
    return {
      value: await findWorkTasks(read.value, this.#options, this.#options.shownTasks, search),
      freshness: read.freshness === null ? null : { ...read.freshness },
    };
  }

  /**
   * Whom to ask for a task, however old the list is and however many instances are open. `null` says that it is gone, and
   * only where that is certain: its instance is over, or a list within the permitted age read every open instance and found
   * it in none. The pages link a called instance's task from the list alone, so whoever follows a link had it from a reading
   * that is no newer than that one. A task that is only not stored yet, or stored no more, comes without itself, for the engine to tell.
   */
  async findTaskCandidate(taskId: PublicWorkTaskId): Promise<WorkTaskCandidate | null> {
    const { lookup, registrations } = this.#options;
    const stored = await lookup.find(taskId);
    if (stored !== null) return stored.registration.observation === "closed" ? null : stored;
    const { processInstanceId } = taskId;
    const registration = await registrations.getProcessRegistration(processInstanceId);
    if (registration !== null) {
      if (registration.observation === "closed") return null;
      return { registration, task: null, claim: await registrations.getClaim({ hostingProcessInstanceId: processInstanceId, taskId }) };
    }
    // An instance called by another, or one that Product 2 has not taken up: nobody tells whom to ask.
    if (await this.#options.hasUnrecordedInstances() || !await lookup.isKnownAbsent(taskId)) throw new WorkTaskNotFoundError();
    return null;
  }
}
