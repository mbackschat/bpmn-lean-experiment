import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";

import { ConfirmedProcessInstanceIntegrityError, ConfirmedProcessInstanceStoredValueError } from "./confirmed-process-instance-contracts.js";
import type {
  ConfirmedProcessInstanceOperatePublication,
  ConfirmedProcessInstanceRepository,
} from "./confirmed-process-instance-contracts.js";
import { operatePublication } from "./confirmed-process-instance-values.js";

/** A store with a record of its own for each instance. */
export interface ConfirmedProcessInstanceStore {
  /**
   * Compares its record with the confirmed start and tells what is wrong with a damaged one, which it shows nobody as right from
   * then on. Only damage is told: every other failure, such as a file that another program has locked, rejects.
   */
  replayConfirmed(publication: ConfirmedProcessInstanceOperatePublication): Promise<Readonly<{ damage: unknown }> | null>;
}

export type ConfirmedProcessInstanceOperateBootstrapDependencies = Readonly<{
  repository: ConfirmedProcessInstanceRepository;
  stores: readonly ConfirmedProcessInstanceStore[];
}>;

/**
 * Replays every retained confirmed publication to the stores sequentially without
 * repository writes. An instance whose row here or in a store is damaged is reported
 * once and passed over: one damaged row must not keep the server and all other
 * instances from the start. Any other failure ends the replay with its own cause.
 * When a row also waits for a delivery, the recovery of the open rows reports it
 * once more, since the two passes share no state.
 */
export class ConfirmedProcessInstanceOperateBootstrap {
  readonly #repository: ConfirmedProcessInstanceRepository;
  readonly #stores: readonly ConfirmedProcessInstanceStore[];

  constructor(
    dependencies: ConfirmedProcessInstanceOperateBootstrapDependencies,
  ) {
    this.#repository = dependencies.repository;
    this.#stores = dependencies.stores;
  }

  async bootstrap({ reportFailure }: Readonly<{ reportFailure: (error: unknown) => void }>): Promise<void> {
    for (const processInstanceId of await this.#repository.listConfirmed(reportFailure)) {
      let publication: ConfirmedProcessInstanceOperatePublication;
      try {
        publication = await this.#requireListed(processInstanceId);
      } catch (error: unknown) {
        if (!(error instanceof ConfirmedProcessInstanceIntegrityError || error instanceof ConfirmedProcessInstanceStoredValueError)) throw error;
        reportFailure(error);
        continue;
      }
      const damaged: unknown[] = [];
      for (const store of this.#stores) {
        const found = await store.replayConfirmed(publication);
        if (found !== null) damaged.push(found.damage);
      }
      const [cause] = damaged;
      if (damaged.length > 0) reportFailure(new DiagnosedFailure(FailureDiagnosis.InstanceRecordDamaged, { processInstanceId, cause }));
    }
  }

  async #requireListed(processInstanceId: string): Promise<ConfirmedProcessInstanceOperatePublication> {
    const record = await this.#repository.get(processInstanceId);
    if (record === null) throw new ConfirmedProcessInstanceIntegrityError(processInstanceId, "the listed row is not stored under its identity");
    try {
      return operatePublication(record);
    } catch (error: unknown) {
      throw new ConfirmedProcessInstanceStoredValueError(error);
    }
  }
}
