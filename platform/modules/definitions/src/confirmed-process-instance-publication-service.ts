import { setTimeout as wait } from "node:timers/promises";

import { DiagnosedFailure, FailureDiagnosis, InstanceDeletedError } from "@bpmn-lean/platform-contracts";
import type { PublicProcessInstanceIdentity } from "@bpmn-lean/platform-contracts";
import { guardedFailureReport, recoverAtStart } from "@bpmn-lean/platform-recovery-runtime";
import type { FailureReport, StartRecoveryOptions } from "@bpmn-lean/platform-recovery-runtime";

import {
  ConfirmedProcessInstanceIntegrityError,
  ConfirmedProcessInstanceRefusedError,
  ConfirmedProcessInstanceState,
} from "./confirmed-process-instance-contracts.js";
import type {
  ConfirmedProcessInstanceOperateSubscriber,
  ConfirmedProcessInstancePublication,
  ConfirmedProcessInstanceRecord,
  ConfirmedProcessInstanceRepository,
  ConfirmedProcessInstanceWorkSubscriber,
  DirectProcessInstanceHost,
  DirectProcessInstanceIntent,
  DirectProcessInstanceReadiness,
  DirectProcessInstanceReservation,
  InstanceStarter,
} from "./confirmed-process-instance-contracts.js";
import { isOtherPerson, isStarterLost, operatePublication, requireNotDeleted, sameIntent, sameStart, starterMember, wasConfirmed } from "./confirmed-process-instance-values.js";
import type { UnsentStarts } from "./unsent-starts.js";

export type ConfirmedProcessInstancePublicationDependencies = Readonly<{
  repository: ConfirmedProcessInstanceRepository;
  operate: ConfirmedProcessInstanceOperateSubscriber;
  work: ConfirmedProcessInstanceWorkSubscriber;
  /** Told why the host failed a start whose row then says only how far it came. */
  reportFailure: FailureReport;
  /** Told of each direct start that stays stored and unsent, or may, where nothing else finds it by its row. */
  unsent?: Pick<UnsentStarts, "add">;
  /** How long a request waits for the start that another one, or recovery, is sending: by default, five seconds. */
  waitForSenderMs?: number;
}>;

/** Owns durable confirmation and independent delivery to Operate and Work. */
export class ConfirmedProcessInstancePublicationService {
  readonly #repository: ConfirmedProcessInstanceRepository;
  readonly #operate: ConfirmedProcessInstanceOperateSubscriber;
  readonly #work: ConfirmedProcessInstanceWorkSubscriber;
  readonly #reportFailure: FailureReport;
  readonly #unsent: Pick<UnsentStarts, "add"> | undefined;
  readonly #waitForSenderMs: number;

  constructor(dependencies: ConfirmedProcessInstancePublicationDependencies) {
    this.#repository = dependencies.repository;
    this.#operate = dependencies.operate;
    this.#work = dependencies.work;
    this.#reportFailure = guardedFailureReport(dependencies.reportFailure);
    this.#unsent = dependencies.unsent;
    this.#waitForSenderMs = dependencies.waitForSenderMs ?? 5_000;
  }

  /**
   * Stores and delivers an instance that another start than a direct one began, with its `starter`, `undefined` where that is not known. Its `businessKey` is not kept with the confirmation, so
   * a delivery that fails here and is made later goes without it, and Operate then has the key from the instance's steps.
   */
  async publishConfirmed(
    publication: ConfirmedProcessInstancePublication,
    starter: InstanceStarter | undefined,
    businessKey?: string,
  ): Promise<PublicProcessInstanceIdentity> {
    const { record } = await this.#repository.confirm(
      snapshotPublication(publication),
      null,
      starter,
    );
    return await this.#deliver(record, businessKey);
  }

  /**
   * Dispatches only from a freshly won reserved-to-starting transition; a lost one is left to its winner, whose outcome is
   * waited for. A winner that stores none in that time may be gone, so the engine is asked then, and nothing is sent. A host that cannot make the start ready leaves the row `reserved`, since nothing was sent.
   */
  async startDirect(
    reservation: DirectProcessInstanceReservation,
    host: DirectProcessInstanceHost,
  ): Promise<ConfirmedProcessInstanceRecord> {
    const started = await this.#startDirect(reservation, host).catch((error: unknown) => {
      this.#keepUnsent(reservation.instance.processInstanceId, error);
      throw error;
    });
    if (!("unready" in started)) return started;
    this.#reportFailure(started.unready);
    return started.record;
  }

  /** Lets the start be tried again if `error` left its row `reserved`, as a locked database does; the errors that end a row or find its instance deleted do not. */
  #keepUnsent(processInstanceId: string, error: unknown): void {
    if (error instanceof ConfirmedProcessInstanceIntegrityError || error instanceof ConfirmedProcessInstanceRefusedError || error instanceof InstanceDeletedError) return;
    this.#unsent?.add(processInstanceId);
  }

  /** The row after the start, or as it stays `reserved`, with why the host could not make the start ready. */
  async #startDirect(
    reservation: DirectProcessInstanceReservation,
    host: DirectProcessInstanceHost,
  ): Promise<ConfirmedProcessInstanceRecord | Readonly<{ record: ConfirmedProcessInstanceRecord; unready: unknown }>> {
    const snapshot = snapshotDirectReservation(reservation);
    let record = requireNotDeleted((await this.#repository.reserveDirect(snapshot)).record);
    if (isOtherPerson(record.starter, snapshot.starter)) {
      throw new ConfirmedProcessInstanceIntegrityError(record.instance.processInstanceId, "another person reserved the same start first");
    }
    let dispatch: Extract<DirectProcessInstanceReadiness, { status: "ready" }> | null = null;
    if (record.state === ConfirmedProcessInstanceState.Reserved) {
      let readiness: DirectProcessInstanceReadiness | null = null;
      let unready: unknown = new DiagnosedFailure(FailureDiagnosis.EngineStartUndecided);
      try {
        readiness = await host.ready(snapshot);
      } catch (error: unknown) {
        unready = error;
      }
      if (readiness === null || readiness.status === "undecided") {
        // Another request or recovery may have sent the start while this one asked.
        record = await this.#requireStart(record);
        if (record.state === ConfirmedProcessInstanceState.Reserved) {
          this.#unsent?.add(record.instance.processInstanceId);
          return { record, unready };
        }
      } else {
        const next = await this.#repository.compareAndSetState(
          record,
          readiness.status === "ready"
            ? ConfirmedProcessInstanceState.Starting
            : ConfirmedProcessInstanceState.IntegrityFailure,
        );
        if (next === null) {
          record = await this.#requireStart(record);
        } else if (readiness.status === "ready") {
          record = next;
          dispatch = readiness;
        } else {
          throw new ConfirmedProcessInstanceIntegrityError(
            record.instance.processInstanceId,
            `the reserved start is ${readiness.status}: ${readiness.evidence}`,
          );
        }
      }
    }

    if (dispatch !== null) {
      try {
        const result = await dispatch.start();
        switch (result.status) {
          case "started":
            record = isStarterLost(result) ? await this.#confirmFound(record) : await this.#transitionToConfirmed(record);
            break;
          case "addressTaken":
            record = await this.#convergeDefinitiveState(record, ConfirmedProcessInstanceState.AddressTaken);
            break;
          case "rejected":
          case "integrityFailure":
            await this.#transitionToIntegrity(record);
            if (result.refusal !== undefined) throw new ConfirmedProcessInstanceRefusedError(record.instance.processInstanceId, result.refusal);
            throw new ConfirmedProcessInstanceIntegrityError(
              record.instance.processInstanceId,
              `the prepared start answered ${result.status}: ${result.evidence}`,
            );
          default:
            return assertNever(result);
        }
      } catch (error: unknown) {
        if (error instanceof ConfirmedProcessInstanceIntegrityError || error instanceof ConfirmedProcessInstanceRefusedError) {
          throw error;
        }
        this.#reportFailure(error);
        record = await this.#describeOnly(record, snapshot, host);
      }
    } else {
      // A `starting` row belongs to the dispatcher that won it: a description answers `missing` while that start is in flight,
      // which must not demote the owner's row. What the engine tells for good the owner would store as well.
      record = await this.#awaitSender(record);
      const isStarting = record.state === ConfirmedProcessInstanceState.Starting;
      if (isStarting || record.state === ConfirmedProcessInstanceState.Indeterminate) {
        record = await this.#describeOnly(record, snapshot, host, isStarting);
      }
    }

    switch (record.state) {
      case ConfirmedProcessInstanceState.Confirmed:
        await this.#deliver(record);
        return await this.#requireStart(record);
      case ConfirmedProcessInstanceState.IntegrityFailure:
        // Another request of the same start ended the row, and this one is told the same.
        await this.#describeOnly(record, snapshot, host, true);
        throw new ConfirmedProcessInstanceIntegrityError(
          record.instance.processInstanceId,
          "the durable direct start is already integrityFailure",
        );
      case ConfirmedProcessInstanceState.AddressTaken:
        throw addressTaken(record);
      case ConfirmedProcessInstanceState.Deleted:
      case ConfirmedProcessInstanceState.Reserved:
      case ConfirmedProcessInstanceState.Starting:
      case ConfirmedProcessInstanceState.Indeterminate:
        return requireNotDeleted(record);
      default:
        return assertNever(record.state);
    }
  }

  /**
   * Makes the instance of `publication`, which the engine holds and this platform has no record of, a confirmed one and delivers it.
   * `intent` is what its chain retained of a direct start, `null` for another. A failed start at its address gives way to it, and an
   * open one is left alone, since its own way decides whose the address is. Says whether the instance has its record now. Who started
   * it is not known, unless nobody asked for it (`startedByNobody`), as where a Timer began it, or the failed start was this one.
   */
  async takeUp(publication: ConfirmedProcessInstancePublication, intent: DirectProcessInstanceIntent | null, startedByNobody: boolean): Promise<boolean> {
    const starter: InstanceStarter | undefined = startedByNobody ? { person: null } : undefined;
    const exact = snapshotPublication(publication);
    const { processInstanceId } = exact.instance;
    const held = await this.#repository.get(processInstanceId);
    if (held === null) {
      let record: ConfirmedProcessInstanceRecord;
      try {
        ({ record } = await this.#repository.confirm(exact, intent, starter));
      } catch (error: unknown) {
        // Another request stored its start there meanwhile.
        const stored = await this.#repository.get(processInstanceId);
        if (error instanceof ConfirmedProcessInstanceIntegrityError && stored !== null) return wasConfirmed(stored.state);
        throw error;
      }
      await this.#deliver(record);
    } else if (held.state === ConfirmedProcessInstanceState.IntegrityFailure || held.state === ConfirmedProcessInstanceState.AddressTaken) {
      const taken = await this.#repository.takeOver(held, { ...exact, intent, startCommandBytes: null, ...starterMember(starterOf(held, intent) ?? starter) });
      if (taken === null) return false;
      await this.#deliver(taken);
    } else if (wasConfirmed(held.state)) {
      await this.#deliverPending(held);
    } else {
      return false;
    }
    return true;
  }

  /**
   * Puts the start `held`, which the engine confirmed at the address of `judged`, in the place of that one, and delivers it; `null`
   * when the row is no longer `judged`. Whoever asks for `held` now proves only that it is the same start, and not that it was theirs,
   * so they become its starter only where the start itself holds their name (`provesStarter`).
   */
  async takeOver(
    judged: ConfirmedProcessInstanceRecord,
    held: DirectProcessInstanceReservation,
    provesStarter = false,
  ): Promise<ConfirmedProcessInstanceRecord | null> {
    const { instance, locator, intent, startCommandBytes, starter } = snapshotDirectReservation(held);
    const taken = await this.#repository.takeOver(judged, { instance, locator, intent, startCommandBytes, ...starterMember(provesStarter ? starter : starterOf(judged, intent)) });
    if (taken !== null) await this.#deliver(taken);
    return taken;
  }

  /** Ends a failed start as one whose address another start holds, unless its row moved meanwhile. */
  async endAsAddressTaken(judged: ConfirmedProcessInstanceRecord): Promise<void> {
    await this.#repository.compareAndSetState(judged, ConfirmedProcessInstanceState.AddressTaken);
  }

  /** Re-reads and delivers one exact confirmed registration when still pending. */
  async reconcileDelivery(processInstanceId: string): Promise<void> {
    await this.#deliverPending(await this.#repository.get(processInstanceId));
  }

  async #deliverPending(current: ConfirmedProcessInstanceRecord | null): Promise<void> {
    if (
      current?.state === ConfirmedProcessInstanceState.Confirmed &&
      (current.operatePending || current.workPending)
    ) {
      await this.#deliver(current);
    }
  }

  /** The start or publication stored under `processInstanceId`, whatever its state; one of a deleted instance throws `InstanceDeletedError`. */
  async find(processInstanceId: string): Promise<ConfirmedProcessInstanceRecord | null> {
    return requireNotDeleted(await this.#repository.get(processInstanceId));
  }

  /** Reports only an exact durable confirmation, never host-derived evidence. One of a deleted instance stays. */
  async isConfirmed(processInstanceId: string): Promise<boolean> {
    const record = await this.#repository.get(processInstanceId);
    return record !== null && wasConfirmed(record.state);
  }

  /**
   * Recovers every open row of a local platform once, at its start. The direct starts come first, within a bounded wait: a
   * reserved one is dispatched once and an already dispatched one only described. One that cannot be recovered is
   * reported and stays as it is stored. Then each confirmed row is delivered to the subscribers that still miss it, and a
   * subscriber that refuses it fails the start. A row that cannot be read is reported once and holds up no other.
   */
  async reconcileAll(host: DirectProcessInstanceHost, options: StartRecoveryOptions): Promise<void> {
    const processInstanceIds = await this.#repository.listForReconciliation(options.reportFailure);
    const reported = new Set<string>();
    await recoverAtStart(processInstanceIds, async (processInstanceId) => {
      try {
        await this.reconcileDirectProcessInstance(processInstanceId, host);
      } catch (error: unknown) {
        reported.add(processInstanceId);
        this.#keepUnsent(processInstanceId, error);
        throw error;
      }
    }, options);
    for (const processInstanceId of processInstanceIds) {
      let current: ConfirmedProcessInstanceRecord | null;
      try {
        current = await this.#repository.get(processInstanceId);
        if (current === null) throw new ConfirmedProcessInstanceIntegrityError(processInstanceId, "the listed row is not stored under its identity");
      } catch (error: unknown) {
        if (!reported.has(processInstanceId)) options.reportFailure(error);
        continue;
      }
      await this.#deliverPending(current);
    }
  }

  /**
   * Re-reads one durable direct start before dispatch or describe-only recovery. A reserved one that cannot be sent now
   * stays `reserved` and throws why.
   */
  async reconcileDirectProcessInstance(
    processInstanceId: string,
    host: DirectProcessInstanceHost,
  ): Promise<void> {
    const initial = await this.#repository.get(processInstanceId);
    if (
      initial === null ||
      (
        initial.state !== ConfirmedProcessInstanceState.Reserved &&
        initial.state !== ConfirmedProcessInstanceState.Starting &&
        initial.state !== ConfirmedProcessInstanceState.Indeterminate
      )
    ) {
      return;
    }
    await this.#reconcileOpen(initial, host);
  }

  /**
   * Sends the direct start of `processInstanceId` if it is still `reserved`, and throws why it cannot. A row in any other state is
   * left as it is: another request of the same server may be sending it, and a description would find nothing of it yet.
   */
  async sendReserved(processInstanceId: string, host: DirectProcessInstanceHost): Promise<void> {
    const held = await this.#repository.get(processInstanceId);
    if (held?.state === ConfirmedProcessInstanceState.Reserved) await this.#reconcileOpen(held, host);
  }

  async #reconcileOpen(initial: ConfirmedProcessInstanceRecord, host: DirectProcessInstanceHost): Promise<void> {
    if (initial.intent === null || initial.startCommandBytes === null) {
      await this.#transitionToIntegrity(initial);
      throw new ConfirmedProcessInstanceIntegrityError(
        initial.instance.processInstanceId,
        "the durable direct start lacks its retained intent or command",
      );
    }
    const reservation = {
      instance: structuredClone(initial.instance),
      locator: initial.locator,
      intent: { ...initial.intent },
      startCommandBytes: Uint8Array.from(initial.startCommandBytes),
      ...starterMember(initial.starter),
    };
    if (initial.state === ConfirmedProcessInstanceState.Reserved) {
      const started = await this.#startDirect(reservation, host);
      if ("unready" in started) throw started.unready;
      return;
    }
    const reconciled = await this.#describeOnly(initial, reservation, host);
    if (reconciled.state === ConfirmedProcessInstanceState.Confirmed) {
      await this.#deliver(reconciled);
    }
  }

  /**
   * The row once whoever sends its start has stored the outcome, or as it still is when the wait ends. Recovery lists a row from its
   * reservation on, so on a busy database it may send the start before the request that reserved it does.
   */
  async #awaitSender(judged: ConfirmedProcessInstanceRecord): Promise<ConfirmedProcessInstanceRecord> {
    const endsAt = performance.now() + this.#waitForSenderMs;
    let record = judged;
    for (let pauseMs = 50; record.state === ConfirmedProcessInstanceState.Starting && performance.now() < endsAt; pauseMs = Math.min(2 * pauseMs, 500)) {
      await wait(pauseMs);
      record = await this.#requireStart(record);
    }
    return record;
  }

  /** Tells why nobody knows yet what became of the start of `processInstanceId`, where nothing else was told of it. */
  reportUndecided(processInstanceId: string): void {
    this.#reportFailure(new DiagnosedFailure(FailureDiagnosis.DirectStartUndecided, { processInstanceId }));
  }

  /** `ownedElsewhere` says that another dispatcher may still send the start, so that an open answer changes nothing. */
  async #describeOnly(
    record: ConfirmedProcessInstanceRecord,
    reservation: DirectProcessInstanceReservation,
    host: DirectProcessInstanceHost,
    ownedElsewhere = false,
  ): Promise<ConfirmedProcessInstanceRecord> {
    let description;
    try {
      description = await host.describe(reservation);
    } catch (error: unknown) {
      this.#reportFailure(error);
      description = { status: "unavailable" as const };
    }
    switch (description.status) {
      case "matching":
        return await this.#transitionToConfirmed(record);
      case "pending":
      case "failing":
      case "missing":
      case "unavailable":
        if (ownedElsewhere) return await this.#requireStart(record);
        if (record.state === ConfirmedProcessInstanceState.Starting) {
          return (await this.#repository.compareAndSetState(
            record,
            ConfirmedProcessInstanceState.Indeterminate,
          )) ?? await this.#requireStart(record);
        }
        return record;
      case "notCommitted":
        await this.#transitionToIntegrity(record);
        throw new ConfirmedProcessInstanceRefusedError(record.instance.processInstanceId, description.refusal ?? null);
      case "divergent":
        await this.#convergeDefinitiveState(record, ConfirmedProcessInstanceState.AddressTaken);
        throw addressTaken(record);
      default:
        return assertNever(description.status);
    }
  }

  async #transitionToConfirmed(
    record: ConfirmedProcessInstanceRecord,
  ): Promise<ConfirmedProcessInstanceRecord> {
    return await this.#convergeDefinitiveState(
      record,
      ConfirmedProcessInstanceState.Confirmed,
    );
  }

  /**
   * Confirms a sent start that the engine held already, as after a loss of the row that belonged to it, where whoever sent it again is not
   * known to have begun it (`isStarterLost`), so the row names no starter any more. A reader may move it from `starting` on meanwhile.
   */
  async #confirmFound(sent: ConfirmedProcessInstanceRecord): Promise<ConfirmedProcessInstanceRecord> {
    let current = sent;
    while (current.state === ConfirmedProcessInstanceState.Starting || current.state === ConfirmedProcessInstanceState.Indeterminate) {
      const { starter: _sender, ...start } = current;
      const confirmed = await this.#repository.takeOver(current, start);
      if (confirmed !== null) return confirmed;
      current = await this.#requireStart(current);
    }
    return await this.#transitionToConfirmed(current);
  }

  async #transitionToIntegrity(
    record: ConfirmedProcessInstanceRecord,
  ): Promise<void> {
    await this.#convergeDefinitiveState(
      record,
      ConfirmedProcessInstanceState.IntegrityFailure,
    );
  }

  /**
   * Preserves a definitive exact host result when recovery changes `starting` to
   * `indeterminate` while the original host call is still in flight. The only
   * permitted retry is across those transient states; an opposite definitive
   * state remains an integrity conflict and is never overwritten.
   */
  async #convergeDefinitiveState(
    initial: ConfirmedProcessInstanceRecord,
    target:
      | typeof ConfirmedProcessInstanceState.Confirmed
      | typeof ConfirmedProcessInstanceState.IntegrityFailure
      | typeof ConfirmedProcessInstanceState.AddressTaken,
  ): Promise<ConfirmedProcessInstanceRecord> {
    let current = initial;
    for (;;) {
      if (current.state === target) return current;
      switch (current.state) {
        case ConfirmedProcessInstanceState.Starting:
        case ConfirmedProcessInstanceState.Indeterminate: {
          const updated = await this.#repository.compareAndSetState(
            current,
            target,
          );
          current = updated ?? await this.#requireStart(current);
          break;
        }
        case ConfirmedProcessInstanceState.Reserved:
        case ConfirmedProcessInstanceState.Confirmed:
        case ConfirmedProcessInstanceState.IntegrityFailure:
        case ConfirmedProcessInstanceState.AddressTaken:
        case ConfirmedProcessInstanceState.Deleted:
          throw new ConfirmedProcessInstanceIntegrityError(
            current.instance.processInstanceId,
            `the outcome ${target} meets the durable state ${current.state}`,
          );
        default:
          return assertNever(current.state);
      }
    }
  }

  async #deliver(
    initial: ConfirmedProcessInstanceRecord,
    businessKey?: string,
  ): Promise<PublicProcessInstanceIdentity> {
    let record = initial;
    // Its lists had it before it ended, and take nothing back of a deleted one.
    if (record.state === ConfirmedProcessInstanceState.Deleted) return structuredClone(record.instance);
    if (record.state !== ConfirmedProcessInstanceState.Confirmed) {
      throw new ConfirmedProcessInstanceIntegrityError(
        record.instance.processInstanceId,
        `delivery found the durable state ${record.state}`,
      );
    }
    if (record.operatePending) {
      await this.#operate.recordConfirmedProcessInstance({ ...operatePublication(record), ...(businessKey === undefined ? {} : { businessKey }) });
      record = (await this.#repository.acknowledge(
        record,
        "operate",
      )) ?? await this.#requireStart(record);
    }
    if (record.workPending) {
      await this.#work.recordConfirmedProcessInstance({
        instance: structuredClone(record.instance),
        locator: record.locator,
      });
      if (await this.#repository.acknowledge(record, "work") === null) {
        await this.#requireStart(record);
      }
    }
    return structuredClone(record.instance);
  }

  /** The row as it is stored now, which must still hold the start `judged` holds: no finding about that one says anything of another. */
  async #requireStart(
    judged: ConfirmedProcessInstanceRecord,
  ): Promise<ConfirmedProcessInstanceRecord> {
    const { processInstanceId } = judged.instance;
    const record = await this.#repository.get(processInstanceId);
    if (record === null || !sameStart(record, judged)) {
      throw new ConfirmedProcessInstanceIntegrityError(
        processInstanceId,
        record === null ? "the durable record is missing" : "the durable record holds another start than the one judged",
      );
    }
    return record;
  }
}

/** The starter that a start found in the engine has by the row at its address: that one's, where both are the same start, and otherwise none that is known. */
function starterOf(held: ConfirmedProcessInstanceRecord, intent: DirectProcessInstanceIntent | null): InstanceStarter | undefined {
  return held.intent !== null && sameIntent(held.intent, intent) ? held.starter : undefined;
}

function addressTaken({ instance }: ConfirmedProcessInstanceRecord): ConfirmedProcessInstanceIntegrityError {
  return new ConfirmedProcessInstanceIntegrityError(instance.processInstanceId, "the engine holds another start at its address");
}

function snapshotPublication(
  publication: ConfirmedProcessInstancePublication,
): ConfirmedProcessInstancePublication {
  return structuredClone(publication);
}

function snapshotDirectReservation(
  reservation: DirectProcessInstanceReservation,
): DirectProcessInstanceReservation {
  return structuredClone(reservation);
}

function assertNever(value: never): never {
  throw new TypeError(`Unsupported confirmed publication variant: ${String(value)}`);
}
