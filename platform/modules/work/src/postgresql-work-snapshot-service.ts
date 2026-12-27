import type {
  ProjectionRead,
  PublicWorkTaskId,
  WorkTaskSnapshot,
} from "@bpmn-lean/platform-contracts";
import type { PostgresqlWorkSnapshotReader } from "./postgresql-work-snapshot-reader.js";
import type { SystemWorkTask } from "./work-service.js";
import { WorkSnapshotUnavailableError } from "./work-service.js";
import { projectWorkTaskSnapshot } from "./work-task-projection.js";
import type { WorkTaskPolicies } from "./work-task-projection.js";

export type PostgresqlWorkSnapshotServiceOptions = WorkTaskPolicies & Readonly<{
  reader: Pick<PostgresqlWorkSnapshotReader, "read">;
}>;

/** Applies existing actor visibility and claimability to one complete shared image. */
export class PostgresqlWorkSnapshotService {
  readonly #options: PostgresqlWorkSnapshotServiceOptions;

  constructor(options: PostgresqlWorkSnapshotServiceOptions) {
    this.#options = options;
  }

  async listTasks(): Promise<ProjectionRead<WorkTaskSnapshot>> {
    const read = await this.#options.reader.read();
    return {
      value: projectWorkTaskSnapshot(read.value, this.#options),
      freshness: read.freshness === null ? null : { ...read.freshness },
    };
  }

  async findTaskCandidate(
    taskId: PublicWorkTaskId,
  ): Promise<SystemWorkTask | null> {
    const matches = (await this.#options.reader.read()).value.tasks.filter(({ task }) =>
      sameTaskId(task.id, taskId)
    );
    if (matches.length > 1) throw new WorkSnapshotUnavailableError();
    return matches.length === 0 ? null : structuredClone(matches[0]!);
  }
}

function sameTaskId(left: PublicWorkTaskId, right: PublicWorkTaskId): boolean {
  return left.processInstanceId === right.processInstanceId &&
    left.elementId === right.elementId &&
    left.activation === right.activation;
}
