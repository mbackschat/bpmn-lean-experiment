import { isDeepStrictEqual } from "node:util";

import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import type { InPersonsTime } from "@bpmn-lean/platform-contracts";
import { askForPerson, isUnanswered } from "@bpmn-lean/platform-engine-gateway";
import { guardedFailureReport, recoverAtStart } from "@bpmn-lean/platform-recovery-runtime";
import type { FailureReport, StartRecoveryOptions } from "@bpmn-lean/platform-recovery-runtime";

import { countingDamaged } from "./damaged-entries.js";
import { readRetainedDefinitionArtifacts, readRetainedDefinitionSource } from "./definition-artifacts.js";
import type { RetainedDefinitionArtifacts } from "./definition-artifacts.js";
import { DefinitionArtifactIntegrityError, KeptBackStart, StartKeptBackError } from "./contracts.js";
import type {
  DefinitionMetadata,
  DefinitionReference,
  DefinitionScheduledTimerStart,
} from "./contracts.js";
import {
  cloneDefinitionStartCapabilities,
  equalDefinitionStartCapabilities,
} from "./definition-capabilities.js";
import {
  cloneDefinitionMetadata,
  equalDefinitionSource,
  equalSourceOverlayIdentity,
} from "./definition-values.js";
import {
  cloneDefinitionReference,
  cloneScheduleReference,
  isTerminalSchedule,
  projectDefinitionSchedule,
  projectDefinitionScheduleNotInForce,
  projectUnknownDefinitionSchedule,
  requireCanonicalDueAt,
  requireDefinitionReference,
  requireSameScheduleIntent,
  requireScheduleIdentity,
  requireScheduleReference,
} from "./definition-schedule-values.js";
import {
  DefinitionScheduleConflict,
  DefinitionScheduleConflictError,
  DefinitionScheduleHostPhase,
  DefinitionScheduleIntegrityError,
  DefinitionScheduleNotFoundError,
  DefinitionScheduleNotInForceError,
  DefinitionScheduleState,
  DefinitionScheduleUnansweredError,
  DefinitionScheduleValidationError,
  definitionScheduleIdTaken,
  definitionScheduleUnconfirmed,
  definitionScheduleUnserved,
} from "./definition-schedule-contracts.js";
import { ConfirmedProcessInstanceIntegrityError } from "./confirmed-process-instance-contracts.js";
import { toPublicDefinition } from "./definition-public-values.js";
import { unlessKeptBack } from "./engine-population-words.js";
import type {
  DefinitionSchedule,
  DefinitionScheduleHost,
  DefinitionScheduleHostRequest,
  DefinitionScheduleHostResult,
  DefinitionScheduleOccurrences,
  DefinitionScheduleRecord,
  DefinitionScheduleReference,
  DefinitionScheduleServiceDependencies,
  NewDefinitionScheduleRecord,
  PutDefinitionSchedule,
  PutDefinitionScheduleResult,
} from "./definition-schedule-contracts.js";

type LoadedDefinition = RetainedDefinitionArtifacts & Readonly<{ definition: DefinitionMetadata }>;

/** The row's instant has passed, and the engine cannot tell any more whether it fired. */
class OutcomeUnknownError extends DiagnosedFailure {
  readonly record: DefinitionScheduleRecord;

  constructor(record: DefinitionScheduleRecord, diagnosis: FailureDiagnosis) {
    super(diagnosis, { processInstanceId: record.identity.processInstanceId });
    this.name = "DefinitionScheduleOutcomeUnknownError";
    this.record = record;
  }
}

/** Another request took the row away while this one worked on it. */
class ScheduleRemovedError extends DefinitionScheduleConflictError {
  constructor({ scheduleId }: DefinitionScheduleReference) {
    super("the schedule was taken away meanwhile", DefinitionScheduleConflict.Removed, scheduleId);
    this.name = "DefinitionScheduleRemovedError";
  }
}

/** That the person's time was over before the engine told what is stored, which the work goes on with. */
const late = Symbol("late");

/** Coordinates durable definition schedules without exposing host identities. */
export class DefinitionScheduleService {
  readonly #dependencies: DefinitionScheduleServiceDependencies;
  readonly #reportFailure: FailureReport;
  readonly #inPersonsTime: InPersonsTime;
  /** The failures with which a call of the engine ended, as against those of what is stored: whether it only gave no answer for now. */
  readonly #callFailures = new WeakMap<Error, boolean>();

  constructor(dependencies: DefinitionScheduleServiceDependencies) {
    this.#dependencies = { ...dependencies, host: notingFailures(dependencies.host, this.#callFailures) };
    this.#reportFailure = guardedFailureReport(dependencies.reportFailure);
    this.#inPersonsTime = dependencies.inPersonsTime;
  }

  /** What the engine answers before anything is stored. Once the person is told that it did not, the request goes no further, so nothing is planned later. */
  async #asked<Answer>(question: () => Promise<Answer>): Promise<Answer> {
    try {
      return await askForPerson(this.#inPersonsTime, question);
    } catch (error: unknown) {
      if (error instanceof DiagnosedFailure && error.diagnosis === FailureDiagnosis.EngineQuestionUnanswered) throw new DefinitionScheduleUnansweredError(null);
      throw error instanceof Error && this.#callFailures.get(error) === true ? new DefinitionScheduleUnansweredError(null, { cause: error }) : error;
    }
  }

  /**
   * What `work` brings the stored row to, for as long as the person waits; it goes on after that, since what is stored stays wanted. Where a call
   * of the engine gave no answer or failed otherwise, `tell` says what a row tells that has its outcome by now, and any other one is thrown as
   * stored without an outcome, whatever the failure: it can still start or cancel an instance. Others may have cancelled it or taken it away
   * meanwhile, so it is told as it is stored then.
   */
  async #inTime<Told>(stored: DefinitionScheduleRecord, work: () => Promise<Told>, tell: (record: DefinitionScheduleRecord) => Told): Promise<Told> {
    let isLate = false;
    let cause: Error | undefined;
    const told = await this.#inPersonsTime<Told | typeof late>(async () => {
      try {
        return await work();
      } catch (error: unknown) {
        if (isLate && !(error instanceof DefinitionScheduleConflictError || error instanceof DefinitionScheduleNotInForceError)) this.#reportFailure(error);
        if (!(error instanceof Error && this.#callFailures.has(error))) throw error;
        cause = error;
        return late;
      }
    }, () => {
      isLate = true;
      return late;
    });
    if (told !== late) return told;
    const current = await this.#dependencies.schedules.get(stored.reference);
    const isTakenAway = current?.dueAt !== stored.dueAt;
    if (!isTakenAway && !isTerminalSchedule(current.state)) throw new DefinitionScheduleUnansweredError(current, cause === undefined ? {} : { cause });
    if (cause !== undefined) this.#reportFailure(cause);
    if (isTakenAway) throw new ScheduleRemovedError(stored.reference);
    return tell(current);
  }

  /**
   * Binds the schedule identity to one occurrence of the version's Timer start, named by its due instant, which must
   * be in the future and one the engine lists; the instance it starts takes the engine's identity.
   */
  async put(request: PutDefinitionSchedule): Promise<PutDefinitionScheduleResult> {
    const reference = cloneScheduleReference(request);
    requireScheduleReference(reference);
    const dueAt = requireCanonicalDueAt(request.dueAt);
    const previous = await this.#dependencies.schedules.get(reference);
    if (previous !== null && previous.dueAt !== dueAt) {
      throw new DefinitionScheduleConflictError(
        "schedule identity is already bound to another occurrence",
        DefinitionScheduleConflict.IdUsed,
        reference.scheduleId,
      );
    }
    if (previous === null && Date.parse(dueAt) <= this.#dependencies.now()) {
      throw new DefinitionScheduleValidationError("dueAt must be in the future");
    }

    const loaded = await this.#loadDefinition(reference);
    if (previous !== null) {
      // A reserved row keeps the occurrence it was made for, whatever the engine compiles the document to now.
      requireSameScheduleIntent(previous, loaded.definition, previous.timerStart, dueAt);
      return { created: false, schedule: await this.#toldInTime(previous, loaded.bytes) };
    }
    const timerStart = await this.#validateDefinition(loaded);
    const current = await this.#dependencies.schedules.get(reference);
    if (current !== null) {
      requireSameScheduleIntent(current, loaded.definition, timerStart, dueAt);
    } else if (Date.parse(dueAt) <= this.#dependencies.now()) {
      throw new DefinitionScheduleValidationError(
        "dueAt must still be in the future after definition validation",
      );
    }
    const reservation = current === null
      ? await this.#reserveOrFind(reference, loaded, timerStart, dueAt)
      : { inserted: false, record: current };
    requireSameScheduleIntent(reservation.record, loaded.definition, timerStart, dueAt);
    const schedule = await this.#toldInTime(reservation.record, loaded.bytes);
    return { created: reservation.inserted && schedule.status !== DefinitionScheduleState.Cancelled, schedule };
  }

  /**
   * The engine's occurrences of the version's Timer start due at or after `from` (now when `null`), at most `limit`
   * of them; the version must publish exactly one Timer start.
   */
  async occurrences(
    reference: DefinitionReference,
    from: string | null,
    limit: number,
  ): Promise<DefinitionScheduleOccurrences> {
    const selected = cloneDefinitionReference(reference);
    requireDefinitionReference(selected);
    const first = from === null ? new Date(this.#dependencies.now()).toISOString() : requireCanonicalDueAt(from);
    const loaded = await this.#loadDefinition(selected);
    const timerStart = await this.#validateDefinition(loaded);
    const occurrences = await this.#occurrences(loaded, timerStart, first, limit);
    return {
      definition: cloneDefinitionMetadata(loaded.definition),
      timerStart: { ...timerStart },
      occurrences: occurrences.map((occurrence) => ({ dueAt: occurrence.dueAt })),
    };
  }

  async get(
    reference: DefinitionScheduleReference,
  ): Promise<DefinitionSchedule | null> {
    const selected = cloneScheduleReference(reference);
    requireScheduleReference(selected);
    const record = await this.#dependencies.schedules.get(selected);
    return record === null ? null : await this.#read(record);
  }

  /** What a reading tells of the row, `null` once another request took it away. That the engine does not have it as stored is an answer here, so that it hides no other row. */
  async #read(record: DefinitionScheduleRecord): Promise<DefinitionSchedule | null> {
    try {
      return await unlessRemoved(this.#toldInTime(record));
    } catch (error: unknown) {
      // Who only reads gave no wish that could be told as stored, so a failure that no waiting ends is told as that.
      if (error instanceof DefinitionScheduleUnansweredError && error.cause instanceof Error && this.#callFailures.get(error.cause) === false) throw error.cause;
      if (!(error instanceof DefinitionScheduleNotInForceError)) throw error;
      return projectDefinitionScheduleNotInForce(error);
    }
  }

  async #toldInTime(record: DefinitionScheduleRecord, knownBytes?: Uint8Array): Promise<DefinitionSchedule> {
    return await this.#inTime(record, () => this.#told(record, knownBytes), projectDefinitionSchedule);
  }

  /** Reconciles the row and tells it as it is then, also when nobody can tell its outcome any more. */
  async #told(record: DefinitionScheduleRecord, knownBytes?: Uint8Array): Promise<DefinitionSchedule> {
    try {
      return projectDefinitionSchedule(await this.#settled(record, knownBytes));
    } catch (error: unknown) {
      if (!(error instanceof OutcomeUnknownError || error instanceof DefinitionScheduleNotInForceError)) throw error;
      this.#reportFailure(error);
      if (error instanceof DefinitionScheduleNotInForceError) throw error;
      return projectUnknownDefinitionSchedule(error.record);
    }
  }

  /** The planned starts of a version, and of how many the record cannot be read. */
  async list(reference: DefinitionReference): Promise<Readonly<{ schedules: ReadonlyArray<DefinitionSchedule>; unnamed: number }>> {
    const selected = cloneDefinitionReference(reference);
    requireDefinitionReference(selected);
    const { readable, unnamed } = await countingDamaged(this.#reportFailure, async (passOver) => await this.#dependencies.schedules.listForDefinition(selected, passOver));
    const schedules: DefinitionSchedule[] = [];
    for (const record of readable) {
      const schedule = await this.#read(record);
      if (schedule !== null) schedules.push(schedule);
    }
    return { schedules, unnamed };
  }

  /**
   * Cancels a schedule that has not fired. One whose outcome nobody can tell any more is taken away instead, and told as
   * exactly that: it may have started an instance, so it is not `cancelled`.
   */
  async delete(
    reference: DefinitionScheduleReference,
  ): Promise<DefinitionSchedule | null> {
    const selected = cloneScheduleReference(reference);
    requireScheduleReference(selected);
    const requested = await this.#dependencies.schedules.requestCancellation(selected);
    return requested === null ? null : await unlessRemoved(this.#inTime(requested, () => this.#settleCancellation(requested), cancellationTold));
  }

  /**
   * Brings the cancellation that `requested` stores to its end; `null` when its schedule was taken away meanwhile. Another
   * one may stand under its identity by then, which nobody asked to cancel: it has a later instant, since the engine lists
   * none that has passed.
   */
  async #settleCancellation(requested: DefinitionScheduleRecord): Promise<DefinitionSchedule | null> {
    let record: DefinitionScheduleRecord | null;
    try {
      record = await unlessRemoved(this.#settled(requested));
    } catch (error: unknown) {
      if (!(error instanceof OutcomeUnknownError || error instanceof DefinitionScheduleNotInForceError)) throw error;
      this.#reportFailure(error);
      if (error instanceof DefinitionScheduleNotInForceError) throw error;
      if (await this.#takeAway(error.record)) return projectUnknownDefinitionSchedule(error.record);
      const current = await this.#dependencies.schedules.get(requested.reference);
      return current?.dueAt === requested.dueAt ? await this.#settleCancellation(current) : null;
    }
    return record?.dueAt === requested.dueAt ? cancellationTold(record) : null;
  }

  /** Takes away a row of unknown outcome with the Schedule its cancellation may have created; `false` when the row is another by now. */
  async #takeAway(record: DefinitionScheduleRecord): Promise<boolean> {
    if (!await this.#dependencies.host.delete(await this.#hostInput(record))) {
      throw new DefinitionScheduleConflictError(
        "the stopped Schedule must still refuse a create that may be under way",
        DefinitionScheduleConflict.NotRemovableYet,
        record.reference.scheduleId,
      );
    }
    return await this.#dependencies.schedules.remove(record);
  }

  /**
   * Recovers every open Schedule of a local platform once, at its start, within a bounded wait. A row that cannot be
   * recovered is reported and stays as it is stored, and the platform starts.
   */
  async reconcileAll(options: StartRecoveryOptions): Promise<void> {
    await recoverAtStart(
      await this.#dependencies.schedules.listForReconciliation(options.reportFailure),
      (reference) => this.reconcileSchedule(reference),
      options,
    );
  }

  /** Re-reads one exact Schedule identity before performing any host work. */
  async reconcileSchedule(reference: DefinitionScheduleReference): Promise<void> {
    const selected = cloneScheduleReference(reference);
    requireScheduleReference(selected);
    const current = await this.#dependencies.schedules.get(selected);
    if (
      current !== null &&
      !(
        current.state === DefinitionScheduleState.Started &&
        current.cleanupComplete &&
        await this.#dependencies.confirmedInstances.isConfirmed(
          current.identity.processInstanceId,
        )
      )
    ) {
      await unlessRemoved(this.#settled(current));
    }
  }

  /**
   * Reconciles the row. What does not fit together concerns this row alone, whose caller may have others to tell. One that has its outcome
   * keeps it, whatever keeps the engine from being cleaned up after it.
   */
  async #settled(record: DefinitionScheduleRecord, knownBytes?: Uint8Array): Promise<DefinitionScheduleRecord> {
    try {
      return await this.#reconcile(record, knownBytes);
    } catch (error: unknown) {
      if (!(error instanceof DefinitionScheduleIntegrityError || error instanceof DefinitionArtifactIntegrityError || error instanceof ConfirmedProcessInstanceIntegrityError)) throw error;
      if (!isTerminalSchedule(record.state)) throw new DefinitionScheduleNotInForceError(record, definitionScheduleUnconfirmed, { cause: error });
      this.#reportFailure(error);
      return record;
    }
  }

  /** The reserved schedule, or the one another request stored while the engine, having no population to ask, answered this one nothing. */
  async #reserveOrFind(
    reference: DefinitionScheduleReference,
    loaded: LoadedDefinition,
    timerStart: DefinitionScheduledTimerStart,
    dueAt: string,
  ) {
    try {
      return await this.#reserve(reference, loaded, timerStart, dueAt);
    } catch (error: unknown) {
      const record = error instanceof StartKeptBackError ? await this.#dependencies.schedules.get(reference) : null;
      if (record === null) throw error;
      return { inserted: false, record };
    }
  }

  /** Reserves the schedule under the engine's identity of the instance the occurrence `dueAt` starts. */
  async #reserve(
    reference: DefinitionScheduleReference,
    loaded: LoadedDefinition,
    timerStart: DefinitionScheduledTimerStart,
    dueAt: string,
  ) {
    const [occurrence] = await unlessKeptBack(KeptBackStart.Unknown, this.#occurrences(loaded, timerStart, dueAt, 1));
    if (occurrence?.dueAt !== dueAt) {
      throw new DefinitionScheduleValidationError(
        "dueAt is no occurrence of the definition's Timer Start (timer-occurrence-unknown)",
      );
    }
    const processInstanceId = occurrence.processInstanceId;
    const hostScheduleId = this.#dependencies.identities.hostScheduleId(reference);
    requireScheduleIdentity(processInstanceId, "processInstanceId");
    requireScheduleIdentity(hostScheduleId, "hostScheduleId");
    const record: NewDefinitionScheduleRecord = {
      reference,
      definition: cloneDefinitionMetadata(loaded.definition),
      timerStart: { ...timerStart },
      dueAt,
      identity: { processInstanceId, hostScheduleId },
    };
    return await this.#dependencies.schedules.reserve(record);
  }

  async #occurrences(
    loaded: LoadedDefinition,
    timerStart: DefinitionScheduledTimerStart,
    from: string,
    limit: number,
  ): Promise<ReadonlyArray<Readonly<{ dueAt: string; processInstanceId: string }>>> {
    const result = await this.#asked(() => this.#dependencies.host.occurrences({
      bytes: Uint8Array.from(loaded.bytes),
      sourceOverlay: loaded.sourceOverlay,
      resources: loaded.resources,
      definition: cloneDefinitionMetadata(loaded.definition),
      timerStart: { ...timerStart },
      from,
      limit,
    }));
    switch (result.kind) {
      case "listed":
        return result.occurrences;
      case "refused":
        throw new DefinitionScheduleValidationError(
          `the engine refused the definition version's Timer Start (${result.code})`,
        );
      case "integrityFailure":
        throw new DefinitionScheduleIntegrityError(result.evidence);
      default:
        return assertNever(result);
    }
  }

  async #loadDefinition(reference: DefinitionReference): Promise<LoadedDefinition> {
    const stored = await this.#dependencies.definitions.get(reference);
    if (stored === null) {
      throw new DefinitionScheduleNotFoundError(reference);
    }
    const definition = cloneDefinitionMetadata(stored);
    if (
      definition.processId !== reference.processId ||
      definition.version !== reference.version
    ) {
      throw new DefinitionScheduleIntegrityError(
        "definition repository did not preserve the exact version binding",
      );
    }
    const retained = await readRetainedDefinitionArtifacts(this.#dependencies.artifacts, this.#dependencies.definitions, definition);
    return { definition, ...retained };
  }

  async #validateDefinition(
    loaded: LoadedDefinition,
  ): Promise<DefinitionScheduledTimerStart> {
    const result = await this.#asked(() => this.#dependencies.host.validateDefinition({
      bytes: Uint8Array.from(loaded.bytes),
      sourceOverlay: loaded.sourceOverlay,
      resources: loaded.resources,
      sourceId: loaded.definition.source.id,
      expectedSha256: loaded.definition.source.sha256,
      semanticProfile: loaded.definition.semanticProfile,
      expectedProcessId: loaded.definition.processId,
    }));
    if (result.status === "rejected") {
      throw new DefinitionScheduleIntegrityError(result.evidence);
    }
    const compiledCapabilities = cloneDefinitionStartCapabilities(
      result.startCapabilities,
    );
    if (
      !equalDefinitionSource(result.source, loaded.definition.source) ||
      !equalSourceOverlayIdentity(result.sourceOverlay, loaded.definition.sourceOverlay) ||
      result.processId !== loaded.definition.processId ||
      result.semanticProfile !== loaded.definition.semanticProfile ||
      !equalDefinitionStartCapabilities(
        compiledCapabilities,
        loaded.definition.startCapabilities,
      )
    ) {
      throw new DefinitionScheduleIntegrityError(
        "compiled definition does not match its exact stored metadata",
      );
    }
    if (compiledCapabilities.timerStarts.length !== 1) {
      throw new DefinitionScheduleValidationError(
        "definition must publish exactly one Timer Start capability",
      );
    }
    const timerStart = compiledCapabilities.timerStarts[0];
    if (timerStart === undefined) {
      throw new DefinitionScheduleIntegrityError("Timer Start capability disappeared");
    }
    return { startEventId: timerStart.startEventId, durationMs: timerStart.durationMs };
  }

  async #reconcile(
    record: DefinitionScheduleRecord,
    knownBytes?: Uint8Array,
  ): Promise<DefinitionScheduleRecord> {
    const reconciled = await this.#reconcileLifecycle(record, knownBytes);
    if (reconciled.state === DefinitionScheduleState.Started) {
      if (reconciled.processLocator === null) {
        throw new DefinitionScheduleIntegrityError(
          "started Schedule has no opaque Process locator",
        );
      }
      await this.#dependencies.confirmedInstances.publishConfirmed({
        instance: {
          processInstanceId: reconciled.identity.processInstanceId,
          definition: toPublicDefinition(reconciled.definition),
        },
        locator: reconciled.processLocator,
      }, { person: null });
    }
    return reconciled;
  }

  async #reconcileLifecycle(
    record: DefinitionScheduleRecord,
    knownBytes?: Uint8Array,
  ): Promise<DefinitionScheduleRecord> {
    switch (record.state) {
      case DefinitionScheduleState.Creating: {
        const dispatched = await this.#dependencies.schedules.compareAndSet(
          record,
          { state: DefinitionScheduleState.CreatingHost },
        );
        if (dispatched !== null) {
          return await this.#reconcileLifecycle(dispatched, knownBytes);
        }
        return await this.#reconcileCurrent(record.reference);
      }
      case DefinitionScheduleState.CreatingHost:
        return await this.#reconcileCreatingHost(record, knownBytes);
      case DefinitionScheduleState.Scheduled:
        return await this.#reconcileScheduled(record, knownBytes);
      case DefinitionScheduleState.Cancelling:
        return await this.#reconcileCancelling(record, knownBytes);
      case DefinitionScheduleState.Started:
      case DefinitionScheduleState.Refused:
      case DefinitionScheduleState.Missed:
      case DefinitionScheduleState.Cancelled:
        return await this.#cleanup(record, knownBytes);
      default:
        return assertNever(record.state);
    }
  }

  async #reconcileCreatingHost(
    record: DefinitionScheduleRecord,
    knownBytes?: Uint8Array,
  ): Promise<DefinitionScheduleRecord> {
    const input = await this.#hostInput(record, knownBytes);
    return await this.#judge(record, this.#dependencies.host.createOrCompare(input), input, false);
  }

  async #reconcileScheduled(
    record: DefinitionScheduleRecord,
    knownBytes?: Uint8Array,
  ): Promise<DefinitionScheduleRecord> {
    const input = await this.#hostInput(record, knownBytes);
    return await this.#judge(record, this.#dependencies.host.inspect(input), input, false);
  }

  async #reconcileCancelling(
    record: DefinitionScheduleRecord,
    knownBytes?: Uint8Array,
  ): Promise<DefinitionScheduleRecord> {
    const input = await this.#hostInput(record, knownBytes);
    switch (record.cancellationOrigin) {
      case DefinitionScheduleState.CreatingHost:
        return await this.#judge(record, this.#dependencies.host.hold(input), input, true);
      case DefinitionScheduleState.Scheduled:
        return await this.#judge(record, this.#dependencies.host.pause(input), input, true);
      case null:
        throw new DefinitionScheduleIntegrityError(
          "cancelling schedule has no legal cancellation origin",
        );
      default:
        return assertNever(record.cancellationOrigin);
    }
  }

  /**
   * Applies a host answer to the row it was asked for. A row that is another by now is reconciled anew: its lifecycle only
   * goes forward, and what the host answered for the earlier one, such as an unexpected pause, says nothing against it.
   * One that has its outcome, or is gone, was perhaps cleaned up before this call created a Schedule, answered or not,
   * whether that is recorded yet or not; nobody else would remove it, and Temporal keeps a paused one for good, so it is
   * deleted here.
   */
  async #judge(
    record: DefinitionScheduleRecord,
    call: Promise<DefinitionScheduleHostResult>,
    input: DefinitionScheduleHostRequest,
    paused: boolean,
  ): Promise<DefinitionScheduleRecord> {
    const [answer] = await Promise.allSettled([call]);
    let current: DefinitionScheduleRecord | null;
    try {
      current = await this.#dependencies.schedules.get(record.reference);
      if (current === null || isTerminalSchedule(current.state)) await this.#dependencies.host.delete(input);
    } catch (error: unknown) {
      if (answer.status === "rejected") this.#reportFailure(answer.reason);
      throw error;
    }
    if (answer.status === "rejected") throw answer.reason;
    if (current === null) throw new ScheduleRemovedError(record.reference);
    return isDeepStrictEqual(current, record)
      ? await this.#applyHostResult(current, answer.value, input, paused)
      : await this.#reconcileLifecycle(current, input.bytes);
  }

  async #applyHostResult(
    record: DefinitionScheduleRecord,
    result: DefinitionScheduleHostResult,
    input: DefinitionScheduleHostRequest,
    paused: boolean,
  ): Promise<DefinitionScheduleRecord> {
    switch (result.phase) {
      case DefinitionScheduleHostPhase.OutcomeUnknown:
        // Temporal forgets a Schedule only after its instant, so one missing before that was lost otherwise.
        if (Date.parse(record.dueAt) > this.#dependencies.now()) throw new DefinitionScheduleIntegrityError(result.evidence);
        // Two places, since the operator log takes failures from one place for the same and holds the later ones back.
        throw result.firingFailed
          ? new OutcomeUnknownError(record, FailureDiagnosis.PlannedStartFailed)
          : new OutcomeUnknownError(record, FailureDiagnosis.PlannedStartForgotten);
      case DefinitionScheduleHostPhase.IdTaken:
        throw new DefinitionScheduleNotInForceError(record, definitionScheduleIdTaken);
      case DefinitionScheduleHostPhase.Unserved:
        throw new DefinitionScheduleNotInForceError(record, definitionScheduleUnserved);
      case DefinitionScheduleHostPhase.IntegrityFailure:
        throw new DefinitionScheduleIntegrityError(result.evidence);
      case DefinitionScheduleHostPhase.Pending:
        if (result.paused !== paused) {
          throw new DefinitionScheduleIntegrityError(
            paused
              ? "pause-confirmed host result did not remain paused"
              : "ordinary host result was unexpectedly paused",
          );
        }
        if (paused) {
          return await this.#transitionTerminal(
            record,
            DefinitionScheduleState.Cancelled,
            input,
          );
        }
        if (record.state === DefinitionScheduleState.CreatingHost) {
          const scheduled = await this.#dependencies.schedules.compareAndSet(
            record,
            { state: DefinitionScheduleState.Scheduled },
          );
          return scheduled ?? await this.#reconcileCurrent(record.reference);
        }
        if (record.state === DefinitionScheduleState.Scheduled) {
          return record;
        }
        throw new DefinitionScheduleIntegrityError(
          `pending host result is invalid from ${record.state}`,
        );
      case DefinitionScheduleHostPhase.Firing:
        if (result.paused !== paused) {
          throw new DefinitionScheduleIntegrityError(
            "firing host result did not keep the expected paused state",
          );
        }
        // The action won any cancellation; the row keeps its state until the engine answers the firing.
        if (record.state === DefinitionScheduleState.CreatingHost) {
          const scheduled = await this.#dependencies.schedules.compareAndSet(
            record,
            { state: DefinitionScheduleState.Scheduled },
          );
          return scheduled ?? await this.#reconcileCurrent(record.reference);
        }
        if (
          record.state === DefinitionScheduleState.Scheduled ||
          record.state === DefinitionScheduleState.Cancelling
        ) {
          return record;
        }
        throw new DefinitionScheduleIntegrityError(
          `firing host result is invalid from ${record.state}`,
        );
      case DefinitionScheduleHostPhase.Started:
        requireScheduleIdentity(result.processLocator, "processLocator");
        if (result.processInstanceId !== record.identity.processInstanceId) {
          throw new DefinitionScheduleIntegrityError(
            "the engine started another instance identity than the occurrence names",
          );
        }
        return await this.#transitionTerminal(
          record,
          DefinitionScheduleState.Started,
          input,
          { processLocator: result.processLocator },
        );
      case DefinitionScheduleHostPhase.Refused:
        requireScheduleIdentity(result.code, "refusal code");
        return await this.#transitionTerminal(
          record,
          DefinitionScheduleState.Refused,
          input,
          { refusalCode: result.code },
        );
      case DefinitionScheduleHostPhase.Missed:
        return await this.#transitionTerminal(
          record,
          DefinitionScheduleState.Missed,
          input,
        );
      default:
        return assertNever(result);
    }
  }

  async #transitionTerminal(
    record: DefinitionScheduleRecord,
    state: typeof DefinitionScheduleState.Started |
      typeof DefinitionScheduleState.Refused |
      typeof DefinitionScheduleState.Missed |
      typeof DefinitionScheduleState.Cancelled,
    input: DefinitionScheduleHostRequest,
    outcome: Readonly<{ processLocator?: string; refusalCode?: string }> = {},
  ): Promise<DefinitionScheduleRecord> {
    if (
      record.state !== DefinitionScheduleState.CreatingHost &&
      record.state !== DefinitionScheduleState.Scheduled &&
      record.state !== DefinitionScheduleState.Cancelling
    ) {
      if (record.state === state) {
        return await this.#cleanup(record, input.bytes);
      }
      throw new DefinitionScheduleIntegrityError(
        `cannot persist ${state} from ${record.state}`,
      );
    }
    const terminal = await this.#dependencies.schedules.compareAndSet(
      record,
      { state, processLocator: outcome.processLocator ?? null, refusalCode: outcome.refusalCode ?? null },
    );
    if (terminal === null) {
      return await this.#reconcileCurrent(record.reference);
    }
    return await this.#cleanup(terminal, input.bytes);
  }

  async #cleanup(
    record: DefinitionScheduleRecord,
    knownBytes?: Uint8Array,
  ): Promise<DefinitionScheduleRecord> {
    if (record.cleanupComplete || !isTerminalSchedule(record.state)) {
      return record;
    }
    const input = await this.#hostInput(record, knownBytes);
    if (!await this.#dependencies.host.delete(input)) return record;
    return (await this.#dependencies.schedules.compareAndSet(
      record,
      { state: record.state, cleanupComplete: true },
    )) ?? await this.#reconcileCurrent(record.reference);
  }

  async #hostInput(
    record: DefinitionScheduleRecord,
    knownBytes?: Uint8Array,
  ): Promise<DefinitionScheduleHostRequest> {
    const retained = knownBytes === undefined || record.definition.sourceOverlay !== null
      ? await readRetainedDefinitionSource(this.#dependencies.artifacts, record.definition)
      : { bytes: Uint8Array.from(knownBytes), sourceOverlay: null };
    return {
      ...retained,
      definition: cloneDefinitionMetadata(record.definition),
      timerStart: { ...record.timerStart },
      dueAt: record.dueAt,
      processInstanceId: record.identity.processInstanceId,
      hostScheduleId: record.identity.hostScheduleId,
    };
  }

  async #reconcileCurrent(
    reference: DefinitionScheduleReference,
  ): Promise<DefinitionScheduleRecord> {
    return await this.#reconcileLifecycle(await this.#requireCurrent(reference));
  }

  async #requireCurrent(
    reference: DefinitionScheduleReference,
  ): Promise<DefinitionScheduleRecord> {
    const current = await this.#dependencies.schedules.get(reference);
    if (current === null) throw new ScheduleRemovedError(reference);
    return current;
  }
}

/** What whoever cancelled the row is told of it once it is reconciled. */
function cancellationTold(record: DefinitionScheduleRecord): DefinitionSchedule {
  switch (record.state) {
    case DefinitionScheduleState.Cancelled:
      return projectDefinitionSchedule(record);
    case DefinitionScheduleState.Started:
    case DefinitionScheduleState.Refused:
    case DefinitionScheduleState.Missed:
      throw new DefinitionScheduleConflictError(
        `schedule action already reached ${record.state}`,
        DefinitionScheduleConflict.PastCancelling,
        record.reference.scheduleId,
      );
    case DefinitionScheduleState.Cancelling:
      // Only a firing the engine has not answered yet leaves cancellation undecided; the action won the race.
      throw new DefinitionScheduleConflictError("schedule action already fired", DefinitionScheduleConflict.PastCancelling, record.reference.scheduleId);
    default:
      throw new DefinitionScheduleIntegrityError(
        `cancellation reconciliation stopped in ${record.state}`,
      );
  }
}

/** `host`, which notes the failure of each call in `failures`, as `true` where the engine gave no answer for now. Waiting ends no fault of the program and no refusal. */
function notingFailures(host: DefinitionScheduleHost, failures: WeakMap<Error, boolean>): DefinitionScheduleHost {
  const noting = <Asked, Answer>(call: (asked: Asked) => Promise<Answer>) => async (asked: Asked): Promise<Answer> => {
    try {
      return await call(asked);
    } catch (error: unknown) {
      if (error instanceof Error) failures.set(error, isUnanswered(error));
      throw error;
    }
  };
  return {
    validateDefinition: noting((asked) => host.validateDefinition(asked)),
    occurrences: noting((asked) => host.occurrences(asked)),
    createOrCompare: noting((asked) => host.createOrCompare(asked)),
    inspect: noting((asked) => host.inspect(asked)),
    pause: noting((asked) => host.pause(asked)),
    hold: noting((asked) => host.hold(asked)),
    delete: noting((asked) => host.delete(asked)),
  };
}

/** What `answer` tells, or `null` when another request took its schedule away meanwhile. */
async function unlessRemoved<Answer>(answer: Promise<Answer>): Promise<Answer | null> {
  try {
    return await answer;
  } catch (error: unknown) {
    if (error instanceof ScheduleRemovedError) return null;
    throw error;
  }
}

function assertNever(value: never): never {
  throw new TypeError(`Unsupported definition schedule variant: ${String(value)}`);
}
