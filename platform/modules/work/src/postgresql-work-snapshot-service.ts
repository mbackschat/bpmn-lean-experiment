import type { ProjectionRead, WorkTaskSnapshot } from "@bpmn-lean/platform-contracts";
import type { PostgresqlWorkSnapshotReader } from "./postgresql-work-snapshot-reader.js";
import { WorkTaskList } from "./task-order.js";
import { findWorkTasks, requireClaimOverseer } from "./work-task-projection.js";
import type { WorkTaskPageSize, WorkTaskPolicies, WorkTaskQuestion } from "./work-task-projection.js";

export type PostgresqlWorkSnapshotServiceOptions = WorkTaskPolicies & WorkTaskPageSize & Readonly<{
  reader: Pick<PostgresqlWorkSnapshotReader, "read">;
}>;

/** Applies existing actor visibility and claimability to one complete shared image. */
export class PostgresqlWorkSnapshotService {
  readonly #options: PostgresqlWorkSnapshotServiceOptions;

  constructor(options: PostgresqlWorkSnapshotServiceOptions) {
    this.#options = options;
  }

  /** One page of a list, with a search among all of its tasks that the actor may see. */
  async listTasks(question: WorkTaskQuestion = {}): Promise<ProjectionRead<WorkTaskSnapshot>> {
    // Before anything is read for somebody who may not have it.
    if (question.list === WorkTaskList.Claimed) requireClaimOverseer(this.#options);
    const read = await this.#options.reader.read();
    return {
      value: await findWorkTasks(read.value, this.#options, this.#options, question),
      freshness: read.freshness === null ? null : { ...read.freshness },
    };
  }
}
