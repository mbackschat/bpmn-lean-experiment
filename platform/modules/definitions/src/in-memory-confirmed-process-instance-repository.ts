import {
  ConfirmedProcessInstanceIntegrityError,
  ConfirmedProcessInstanceState,
} from "./confirmed-process-instance-contracts.js";
import type {
  ConfirmedProcessInstancePublication,
  ConfirmedProcessInstanceRecord,
  ConfirmedProcessInstanceRepository,
  ConfirmedProcessInstanceReservationResult,
  ConfirmedProcessInstanceSubscriber,
  ConfirmedProcessInstanceStart,
  DirectProcessInstanceIntent,
  DirectProcessInstanceReservation,
  InstanceStarter,
} from "./confirmed-process-instance-contracts.js";
import {
  requireAllowedTransition,
  requireDirectEvidence,
  sameConfirmedRecord,
  sameIntent,
  samePublication,
  sameStart,
  sameStartCommandBytes,
  snapshotConfirmedPublication,
  snapshotDirectIntent,
  snapshotStartCommandBytes,
  snapshotRecord,
  starterMember,
  takenOver,
} from "./confirmed-process-instance-values.js";

/** Focused-test repository with the same closed transitions as the SQLite owner. */
export class InMemoryConfirmedProcessInstanceRepository
  implements ConfirmedProcessInstanceRepository {
  readonly #records = new Map<string, ConfirmedProcessInstanceRecord>();

  async confirm(
    publication: ConfirmedProcessInstancePublication,
    intent: DirectProcessInstanceIntent | null = null,
    starter?: InstanceStarter,
  ): Promise<ConfirmedProcessInstanceReservationResult> {
    return this.#insert(
      publication,
      intent === null ? null : snapshotDirectIntent(intent),
      null,
      ConfirmedProcessInstanceState.Confirmed,
      starter,
    );
  }

  async reserveDirect(
    reservation: DirectProcessInstanceReservation,
  ): Promise<ConfirmedProcessInstanceReservationResult> {
    return this.#insert(
      reservation,
      snapshotDirectIntent(reservation.intent),
      snapshotStartCommandBytes(reservation.startCommandBytes),
      ConfirmedProcessInstanceState.Reserved,
      reservation.starter,
    );
  }

  async get(
    processInstanceId: string,
  ): Promise<ConfirmedProcessInstanceRecord | null> {
    const record = this.#records.get(processInstanceId);
    return record === undefined ? null : snapshotRecord(record);
  }

  async listForReconciliation(): Promise<ReadonlyArray<string>> {
    return [...this.#records.values()]
      .filter((record) =>
        record.state === ConfirmedProcessInstanceState.Reserved ||
        record.state === ConfirmedProcessInstanceState.Starting ||
        record.state === ConfirmedProcessInstanceState.Indeterminate ||
        (record.state === ConfirmedProcessInstanceState.Confirmed &&
          (record.operatePending || record.workPending))
      )
      .sort((left, right) => {
        const leftId = left.instance.processInstanceId;
        const rightId = right.instance.processInstanceId;
        return leftId < rightId ? -1 : leftId > rightId ? 1 : 0;
      })
      .map(({ instance }) => instance.processInstanceId);
  }

  async listConfirmed(): Promise<ReadonlyArray<string>> {
    return [...this.#records.values()]
      .filter((record) => record.state === ConfirmedProcessInstanceState.Confirmed)
      .sort((left, right) => {
        const leftId = left.instance.processInstanceId;
        const rightId = right.instance.processInstanceId;
        return leftId < rightId ? -1 : leftId > rightId ? 1 : 0;
      })
      .map(({ instance }) => instance.processInstanceId);
  }

  async compareAndSetState(
    judged: ConfirmedProcessInstanceRecord,
    next: ConfirmedProcessInstanceState,
  ): Promise<ConfirmedProcessInstanceRecord | null> {
    requireAllowedTransition(judged.state, next);
    const { processInstanceId } = judged.instance;
    const existing = this.#records.get(processInstanceId);
    if (existing === undefined || !sameConfirmedRecord(existing, judged)) {
      return null;
    }
    const updated = {
      ...existing,
      state: next,
      ...(next === ConfirmedProcessInstanceState.Confirmed
        ? { operatePending: true, workPending: true }
        : {}),
    };
    this.#records.set(processInstanceId, updated);
    return snapshotRecord(updated);
  }

  async takeOver(
    judged: ConfirmedProcessInstanceRecord,
    held: ConfirmedProcessInstanceStart,
  ): Promise<ConfirmedProcessInstanceRecord | null> {
    const taking = takenOver(judged, held);
    const { processInstanceId } = judged.instance;
    const existing = this.#records.get(processInstanceId);
    if (existing === undefined || !sameConfirmedRecord(existing, judged)) return null;
    this.#records.set(processInstanceId, taking);
    return snapshotRecord(taking);
  }

  async acknowledge(
    delivered: ConfirmedProcessInstanceRecord,
    subscriber: ConfirmedProcessInstanceSubscriber,
  ): Promise<ConfirmedProcessInstanceRecord | null> {
    const { processInstanceId } = delivered.instance;
    const existing = this.#records.get(processInstanceId);
    if (
      existing === undefined ||
      existing.state !== ConfirmedProcessInstanceState.Confirmed ||
      !sameStart(existing, delivered)
    ) {
      return null;
    }
    const updated = {
      ...existing,
      ...(subscriber === "operate"
        ? { operatePending: false }
        : { workPending: false }),
    };
    this.#records.set(processInstanceId, updated);
    return snapshotRecord(updated);
  }

  #insert(
    publication: ConfirmedProcessInstancePublication,
    intent: ConfirmedProcessInstanceRecord["intent"],
    startCommandBytes: ConfirmedProcessInstanceRecord["startCommandBytes"],
    state: ConfirmedProcessInstanceState,
    starter: InstanceStarter | undefined,
  ): ConfirmedProcessInstanceReservationResult {
    const exact = snapshotConfirmedPublication(publication);
    requireDirectEvidence(intent, startCommandBytes, state);
    const existing = this.#records.get(exact.instance.processInstanceId);
    if (existing !== undefined) {
      if (
        !samePublication(existing, exact) ||
        !sameIntent(existing.intent, intent) ||
        !sameStartCommandBytes(existing.startCommandBytes, startCommandBytes)
      ) {
        throw new ConfirmedProcessInstanceIntegrityError(
          exact.instance.processInstanceId,
        );
      }
      return { inserted: false, record: snapshotRecord(existing) };
    }
    const record = {
      ...exact,
      intent,
      startCommandBytes,
      state,
      operatePending: state === ConfirmedProcessInstanceState.Confirmed,
      workPending: state === ConfirmedProcessInstanceState.Confirmed,
      ...starterMember(starter),
    };
    this.#records.set(exact.instance.processInstanceId, record);
    return { inserted: true, record: snapshotRecord(record) };
  }
}
