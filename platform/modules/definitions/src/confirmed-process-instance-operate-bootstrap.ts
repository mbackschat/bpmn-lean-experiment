import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";

import { ConfirmedProcessInstanceIntegrityError, ConfirmedProcessInstanceStoredValueError } from "./confirmed-process-instance-contracts.js";
import type {
  ConfirmedProcessInstanceOperatePublication,
  ConfirmedProcessInstancePublication,
  ConfirmedProcessInstanceRepository,
} from "./confirmed-process-instance-contracts.js";
import { operatePublication, samePublication } from "./confirmed-process-instance-values.js";

/** What is wrong with a record, and what it says instead of the confirmed start where it can be read. */
export type ConfirmedProcessInstanceDamage = Readonly<{ damage: unknown; held?: ConfirmedProcessInstancePublication }>;

/** A store with a record of its own for each instance. */
export interface ConfirmedProcessInstanceStore {
  /**
   * Compares its record with the confirmed start. Only damage is told: every other failure, such as a file that another program has
   * locked, rejects.
   */
  replayConfirmed(publication: ConfirmedProcessInstanceOperatePublication): Promise<ConfirmedProcessInstanceDamage | null>;
  /** Shows nobody the record of this instance as right from now on, though it can be read. */
  refuse(processInstanceId: string, damage: unknown): void;
}

export type ConfirmedProcessInstanceOperateBootstrapDependencies = Readonly<{
  repository: ConfirmedProcessInstanceRepository;
  stores: readonly ConfirmedProcessInstanceStore[];
}>;

/**
 * Replays every retained confirmed publication to the stores sequentially without
 * repository writes. An instance whose row here or in a store is damaged is reported
 * once and passed over: one damaged row must not keep the server and all other
 * instances from the start. A record that contradicts the start is refused, unless
 * the records of all stores say the same: then the start is the damaged one, and the
 * instance stays usable. Any other failure ends the replay with its own cause.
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
      const damaged: (ConfirmedProcessInstanceDamage & Readonly<{ store: ConfirmedProcessInstanceStore }>)[] = [];
      for (const store of this.#stores) {
        const found = await store.replayConfirmed(publication);
        if (found !== null) damaged.push({ ...found, store });
      }
      const [first] = damaged;
      if (first === undefined) continue;
      const agreed = first.held;
      const isStartAlone = agreed !== undefined && this.#stores.length > 1 && damaged.length === this.#stores.length
        && damaged.every(({ held }) => held !== undefined && samePublication(held, agreed));
      if (!isStartAlone) for (const { store, held, damage } of damaged) if (held !== undefined) store.refuse(processInstanceId, damage);
      const diagnosis = isStartAlone ? FailureDiagnosis.InstanceStartDamaged : FailureDiagnosis.InstanceRecordDamaged;
      reportFailure(new DiagnosedFailure(diagnosis, { processInstanceId, cause: first.damage }));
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
