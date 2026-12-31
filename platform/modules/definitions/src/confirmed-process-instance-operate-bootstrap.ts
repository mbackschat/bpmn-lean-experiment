import { ConfirmedProcessInstanceIntegrityError } from "./confirmed-process-instance-contracts.js";
import type {
  ConfirmedProcessInstanceOperateSubscriber,
  ConfirmedProcessInstanceRecord,
  ConfirmedProcessInstanceRepository,
} from "./confirmed-process-instance-contracts.js";
import { operatePublication } from "./confirmed-process-instance-values.js";

export type ConfirmedProcessInstanceOperateBootstrapDependencies = Readonly<{
  repository: ConfirmedProcessInstanceRepository;
  operate: ConfirmedProcessInstanceOperateSubscriber;
}>;

/**
 * Replays every retained confirmed publication to Operate sequentially without
 * repository writes. The first delivery failure rejects; a rerun restarts from
 * the full enumeration and therefore requires an insert-or-compare subscriber.
 * A row that cannot be read is reported and passed over. When it also waits for a
 * delivery, the recovery of the open rows reports it once more, since the two
 * passes share no state.
 */
export class ConfirmedProcessInstanceOperateBootstrap {
  readonly #repository: ConfirmedProcessInstanceRepository;
  readonly #operate: ConfirmedProcessInstanceOperateSubscriber;

  constructor(
    dependencies: ConfirmedProcessInstanceOperateBootstrapDependencies,
  ) {
    this.#repository = dependencies.repository;
    this.#operate = dependencies.operate;
  }

  async bootstrap({ reportFailure }: Readonly<{ reportFailure: (error: unknown) => void }>): Promise<void> {
    for (const processInstanceId of await this.#repository.listConfirmed(reportFailure)) {
      let record: ConfirmedProcessInstanceRecord;
      try {
        record = await this.#requireListed(processInstanceId);
      } catch (error: unknown) {
        reportFailure(error);
        continue;
      }
      await this.#operate.recordConfirmedProcessInstance(operatePublication(record));
    }
  }

  async #requireListed(processInstanceId: string): Promise<ConfirmedProcessInstanceRecord> {
    const record = await this.#repository.get(processInstanceId);
    if (record === null) throw new ConfirmedProcessInstanceIntegrityError(processInstanceId, "the listed row is not stored under its identity");
    return record;
  }
}
