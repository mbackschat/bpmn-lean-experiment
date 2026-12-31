import { DiagnosedFailure, FailureDiagnosis, UndecodableValueError } from "@bpmn-lean/platform-contracts";

import { ConfirmedProcessInstanceIntegrityError, ConfirmedProcessInstanceStoredValueError } from "./confirmed-process-instance-contracts.js";
import type {
  ConfirmedProcessInstanceOperatePublication,
  ConfirmedProcessInstancePublication,
  ConfirmedProcessInstanceRepository,
} from "./confirmed-process-instance-contracts.js";
import { operatePublication, samePublication } from "./confirmed-process-instance-values.js";

/**
 * What is wrong with a record, and what it says instead of the confirmed start where it can be read. With `mayBeSound` the record was not
 * compared, because the program made a mistake, and nobody knows of any damage.
 */
export type ConfirmedProcessInstanceDamage = Readonly<{ damage: unknown; held?: ConfirmedProcessInstancePublication; mayBeSound?: boolean }>;

type DefinitionVersion = ConfirmedProcessInstancePublication["instance"]["definition"];

/** A store with a record of its own for each instance. */
export interface ConfirmedProcessInstanceStore {
  /**
   * Compares its record with the confirmed start and tells why it is not known to be the same. A failure of the store itself, such as a
   * file that another program has locked, rejects.
   */
  replayConfirmed(publication: ConfirmedProcessInstanceOperatePublication): Promise<ConfirmedProcessInstanceDamage | null>;
  /** What its record says, or `null` where it has none that can be read. A failure of the store itself rejects. */
  recorded(processInstanceId: string): Promise<ConfirmedProcessInstancePublication | null>;
  /**
   * Shows nobody the record of this instance as right from now on, though it may be readable. `versions` are those that the start and the
   * records name: the instance may belong to each of them.
   */
  refuse(processInstanceId: string, damage: unknown, versions: readonly DefinitionVersion[]): void;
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
 * instance stays usable. A record that could not be compared because of a mistake in the
 * program is reported as such and refused until a later start compares it. Where the start
 * itself cannot be read, the records are compared with each other, and all are refused if
 * they differ. A failure of a store itself ends the replay with its own cause.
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
        reportFailure(unreadableStart(processInstanceId, error));
        await this.#compareWithoutStart(processInstanceId, reportFailure);
        continue;
      }
      const damaged: (ConfirmedProcessInstanceDamage & Readonly<{ store: ConfirmedProcessInstanceStore }>)[] = [];
      for (const store of this.#stores) {
        const found = await store.replayConfirmed(publication);
        if (found?.mayBeSound === true) {
          store.refuse(processInstanceId, found.damage, [publication.instance.definition]);
          reportFailure(new DiagnosedFailure(FailureDiagnosis.RecordNotUnderstood, { processInstanceId, cause: found.damage }));
        } else if (found !== null) damaged.push({ ...found, store });
      }
      const [first] = damaged;
      if (first === undefined) continue;
      const agreed = first.held;
      const isStartAlone = agreed !== undefined && this.#stores.length > 1 && damaged.length === this.#stores.length
        && damaged.every(({ held }) => held !== undefined && samePublication(held, agreed));
      const versions = [publication, ...damaged.flatMap(({ held }) => held ?? [])].map(({ instance }) => instance.definition);
      if (!isStartAlone) for (const { store, held, damage } of damaged) if (held !== undefined) store.refuse(processInstanceId, damage, versions);
      const diagnosis = isStartAlone ? FailureDiagnosis.InstanceStartDamaged : FailureDiagnosis.InstanceRecordDamaged;
      reportFailure(new DiagnosedFailure(diagnosis, { processInstanceId, cause: first.damage }));
    }
  }

  async #compareWithoutStart(processInstanceId: string, reportFailure: (error: unknown) => void): Promise<void> {
    const readable: Readonly<{ store: ConfirmedProcessInstanceStore; held: ConfirmedProcessInstancePublication }>[] = [];
    for (const store of this.#stores) {
      const held = await store.recorded(processInstanceId);
      if (held !== null) readable.push({ store, held });
    }
    const [first] = readable;
    if (first === undefined || readable.every(({ held }) => samePublication(held, first.held))) return;
    const cause = new UndecodableValueError("the records of an instance contradict each other, and its confirmed start cannot be read");
    for (const { store } of readable) store.refuse(processInstanceId, cause, readable.map(({ held }) => held.instance.definition));
    reportFailure(new DiagnosedFailure(FailureDiagnosis.InstanceRecordDamaged, { processInstanceId, cause }));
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

/** Tells damage in the row of a start from a mistake that the program makes at it. */
function unreadableStart(processInstanceId: string, error: ConfirmedProcessInstanceIntegrityError | ConfirmedProcessInstanceStoredValueError): DiagnosedFailure {
  const { cause } = error;
  const isDamage = error instanceof ConfirmedProcessInstanceIntegrityError || cause instanceof UndecodableValueError || cause instanceof SyntaxError;
  return isDamage
    ? new DiagnosedFailure(FailureDiagnosis.InstanceStartDamaged, { processInstanceId, cause: error })
    : new DiagnosedFailure(FailureDiagnosis.RecordNotUnderstood, { processInstanceId, cause });
}
