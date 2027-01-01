import type {
  DefinitionMetadata,
  DefinitionReference,
  DefinitionScheduledTimerStart,
} from "./contracts.js";
import {
  UndecodableValueError,
  decodeCanonicalUtcInstant,
} from "@bpmn-lean/platform-contracts";
import {
  cloneDefinitionMetadata,
  equalDefinitionMetadata,
} from "./definition-values.js";
import {
  DefinitionScheduleConflict,
  DefinitionScheduleConflictError,
  DefinitionScheduleIntegrityError,
  DefinitionScheduleState,
  DefinitionScheduleValidationError,
  definitionScheduleOutcomeUnknown,
} from "./definition-schedule-contracts.js";
import type {
  DefinitionSchedule,
  DefinitionScheduleBase,
  DefinitionScheduleNotInForceError,
  DefinitionScheduleRecord,
  DefinitionScheduleReference,
} from "./definition-schedule-contracts.js";

/** Whether the row has its outcome, so that nothing but the removal of its host Schedule is left to do. */
export function isTerminalSchedule(state: DefinitionScheduleState): boolean {
  return state === DefinitionScheduleState.Started ||
    state === DefinitionScheduleState.Refused ||
    state === DefinitionScheduleState.Missed ||
    state === DefinitionScheduleState.Cancelled;
}

/** Only a row that somebody asked to cancel may be taken away; every other keeps its schedule's intent or outcome. */
export function requireRemovableSchedule(record: DefinitionScheduleRecord): void {
  if (record.state !== DefinitionScheduleState.Cancelling) {
    throw new DefinitionScheduleIntegrityError(`a schedule in ${record.state} cannot be taken away`);
  }
}

export function requireSameScheduleIntent(
  record: DefinitionScheduleRecord,
  definition: DefinitionMetadata,
  timerStart: DefinitionScheduledTimerStart,
  dueAt: string,
): void {
  if (
    record.dueAt !== dueAt ||
    record.timerStart.startEventId !== timerStart.startEventId ||
    record.timerStart.durationMs !== timerStart.durationMs ||
    !equalDefinitionMetadata(record.definition, definition)
  ) {
    throw new DefinitionScheduleConflictError(
      "schedule identity is already bound to another immutable request",
      DefinitionScheduleConflict.IdUsed,
      record.reference.scheduleId,
    );
  }
}

/** The refusal of a date that `holder` has already, named only where it is of the same version, whose list has it. */
export function dateHeld(
  requested: DefinitionScheduleReference,
  holder: DefinitionScheduleReference,
  state: unknown,
): DefinitionScheduleConflictError {
  const isListed = holder.processId === requested.processId && holder.version === requested.version;
  return new DefinitionScheduleConflictError(
    "the occurrence's process instance already belongs to another schedule",
    state === DefinitionScheduleState.Cancelling ? DefinitionScheduleConflict.DateNotFreed : DefinitionScheduleConflict.DateHeld,
    isListed ? holder.scheduleId : null,
  );
}

export function requireCanonicalDueAt(value: string): string {
  try {
    return decodeCanonicalUtcInstant(value, "dueAt");
  } catch {
    throw new DefinitionScheduleValidationError("dueAt must be a canonical UTC instant");
  }
}

export function storedDueAt(value: string): string {
  try {
    return requireCanonicalDueAt(value);
  } catch (error: unknown) {
    throw new UndecodableValueError("a stored planned start has invalid due_at", { cause: error });
  }
}

export function projectDefinitionSchedule(
  record: DefinitionScheduleRecord,
): DefinitionSchedule {
  const base = scheduleBase(record);
  switch (record.state) {
    case DefinitionScheduleState.Scheduled:
    case DefinitionScheduleState.Missed:
    case DefinitionScheduleState.Cancelled:
      return { ...base, status: record.state, instance: null };
    case DefinitionScheduleState.Refused:
      if (record.refusalCode === null) {
        throw new DefinitionScheduleIntegrityError("refused schedule has no engine refusal code");
      }
      return { ...base, status: record.state, instance: null, refusal: record.refusalCode };
    case DefinitionScheduleState.Started:
      return {
        ...base,
        status: record.state,
        instance: {
          processInstanceId: record.identity.processInstanceId,
          definition: cloneDefinitionMetadata(record.definition),
        },
      };
    case DefinitionScheduleState.Cancelling:
      // Reconciliation leaves a row cancelling only when the action won and its firing awaits the engine's verdict; the
      // DELETE that lost answered a conflict, which changes nothing public, so the row reads as it did before.
      return { ...base, status: DefinitionScheduleState.Scheduled, instance: null };
    case DefinitionScheduleState.Creating:
    case DefinitionScheduleState.CreatingHost:
      throw new DefinitionScheduleIntegrityError(
        `internal schedule state ${record.state} escaped reconciliation`,
      );
    default:
      return assertNever(record.state);
  }
}

/** What the platform tells of a row whose outcome nobody can tell any more, whether its cancellation was asked for or not. */
export function projectUnknownDefinitionSchedule(record: DefinitionScheduleRecord): DefinitionSchedule {
  return { ...scheduleBase(record), status: definitionScheduleOutcomeUnknown, instance: null };
}

/** What a reading tells of a row whose Schedule the engine does not have as the row says. */
export function projectDefinitionScheduleNotInForce({ record, status }: DefinitionScheduleNotInForceError): DefinitionSchedule {
  return { ...scheduleBase(record), status, instance: null, cancelling: record.state === DefinitionScheduleState.Cancelling };
}

function scheduleBase(record: DefinitionScheduleRecord): DefinitionScheduleBase {
  return {
    scheduleId: record.reference.scheduleId,
    definition: cloneDefinitionMetadata(record.definition),
    timerStart: { ...record.timerStart },
    dueAt: record.dueAt,
  };
}

/** The row a store returned for `reference`; one stored under another identity may not be followed, moved or answered from. */
export function requireOwnSchedule(
  reference: DefinitionScheduleReference,
  record: DefinitionScheduleRecord,
): DefinitionScheduleRecord {
  if (
    record.reference.processId !== reference.processId ||
    record.reference.version !== reference.version ||
    record.reference.scheduleId !== reference.scheduleId
  ) {
    throw new DefinitionScheduleIntegrityError("the store answered with another schedule's row");
  }
  return record;
}

export function requireScheduleReference(
  reference: DefinitionScheduleReference,
): void {
  requireDefinitionReference(reference);
  requireScheduleIdentity(reference.scheduleId, "scheduleId");
}

export function requireDefinitionReference(reference: DefinitionReference): void {
  requireScheduleIdentity(reference.processId, "processId");
  if (!Number.isSafeInteger(reference.version) || reference.version <= 0) {
    throw new DefinitionScheduleValidationError("version must be a positive safe integer");
  }
}

export function requireScheduleIdentity(value: string, name: string): void {
  if (typeof value !== "string" || value.length === 0 || !value.isWellFormed()) {
    throw new DefinitionScheduleValidationError(
      `${name} must be nonempty well-formed Unicode`,
    );
  }
}

export function cloneScheduleReference(
  reference: DefinitionScheduleReference,
): DefinitionScheduleReference {
  return {
    processId: reference.processId,
    version: reference.version,
    scheduleId: reference.scheduleId,
  };
}

export function cloneDefinitionReference(
  reference: DefinitionReference,
): DefinitionReference {
  return { processId: reference.processId, version: reference.version };
}

function assertNever(value: never): never {
  throw new TypeError(`Unsupported definition schedule variant: ${String(value)}`);
}
