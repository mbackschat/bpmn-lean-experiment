import { LegacyPublicApiErrorCodes, PublicApiErrorCode } from "./definitions.js";
import type {
  DeployedDefinitionVersion,
  PublicTimerStartCapability,
} from "./definitions.js";
import type { EngineRefusalReason } from "./engine-refusals.js";
import type { PublicProcessInstanceIdentity } from "./process-instances.js";

/**
 * The error codes of the schedule routes: `forbidden` (403) where somebody outside the operations group plans a start or cancels one, while
 * everybody signed in reads them; `operatorNeeded` (503) where this request stored nothing, because the engine cannot be asked
 * before an operator acts; `scheduleIdTaken` (409) where the schedule is stored and the engine has not got it, because another
 * installation on the same engine, or an earlier one of its own, planned one with the same ID, process and version number;
 * `scheduleNotInForce` (409) where the schedule or its cancellation is stored for any other reason without standing in the engine as
 * stored; `engineUnanswered` (503) where the engine did not answer in time and this request stored nothing and stores nothing later;
 * `startUndecided` (503) where it did not and the schedule or its cancellation is stored, so that the same request again tells how it
 * stands and does nothing twice. A reading tells such a schedule as `idTaken`, `unserved` or `unconfirmed` instead.
 */
export const DefinitionScheduleApiErrorCodes = [
  ...LegacyPublicApiErrorCodes, PublicApiErrorCode.Forbidden, PublicApiErrorCode.OperatorNeeded, PublicApiErrorCode.ScheduleIdTaken, PublicApiErrorCode.ScheduleNotInForce,
  PublicApiErrorCode.EngineUnanswered, PublicApiErrorCode.StartUndecided,
] as const;

export type DefinitionScheduleApiErrorCode = typeof DefinitionScheduleApiErrorCodes[number];

/** Public terminal and pending states of one immutable definition schedule. */
export const DefinitionScheduleStatus = {
  Scheduled: "scheduled",
  Started: "started",
  /** The occurrence fired and the engine started nothing, such as after a later version superseded this one. */
  Refused: "refused",
  Missed: "missed",
  Cancelled: "cancelled",
  /** The due instant has passed, and nothing the engine still holds tells whether an instance was started. */
  OutcomeUnknown: "outcomeUnknown",
  /** It is stored, and the engine has another installation's schedule under its ID. */
  IdTaken: "idTaken",
  /** It is stored, and the engine has not got it, because this installation's engine lacks something that the version needs. */
  Unserved: "unserved",
  /** What is stored of it and what the engine has do not fit together, so nobody can say whether it starts an instance. */
  Unconfirmed: "unconfirmed",
} as const;

export type DefinitionScheduleStatus =
  typeof DefinitionScheduleStatus[keyof typeof DefinitionScheduleStatus];

/**
 * Closed request for one immutable definition schedule: the occurrence of the version's Timer start it fires, named by
 * its canonical UTC due instant, one the occurrences route lists.
 */
export type PutDefinitionScheduleRequest = Readonly<{
  dueAt: string;
}>;

/** Facts shared by every public definition-schedule lifecycle state. */
export type DefinitionScheduleBase = Readonly<{
  scheduleId: string;
  definition: DeployedDefinitionVersion;
  timerStart: PublicTimerStartCapability;
  dueAt: string;
}>;

export type DefinitionSchedule =
  | (DefinitionScheduleBase & Readonly<{
      status: typeof DefinitionScheduleStatus.Scheduled;
      instance: null;
    }>)
  | (DefinitionScheduleBase & Readonly<{
      status: typeof DefinitionScheduleStatus.Started;
      instance: PublicProcessInstanceIdentity;
    }>)
  | (DefinitionScheduleBase & Readonly<{
      status: typeof DefinitionScheduleStatus.Refused;
      instance: null;
      /** The engine's refusal code, such as `timer-start-superseded`. */
      refusal: string;
      /** Why, where the platform has words for the code. */
      refusalReason?: EngineRefusalReason;
    }>)
  | (DefinitionScheduleBase & Readonly<{
      status: typeof DefinitionScheduleStatus.Missed;
      instance: null;
    }>)
  | (DefinitionScheduleBase & Readonly<{
      status: typeof DefinitionScheduleStatus.Cancelled;
      instance: null;
    }>)
  | (DefinitionScheduleBase & Readonly<{
      status: typeof DefinitionScheduleStatus.OutcomeUnknown;
      instance: null;
    }>)
  | (DefinitionScheduleBase & Readonly<{
      status: typeof DefinitionScheduleStatus.IdTaken | typeof DefinitionScheduleStatus.Unserved | typeof DefinitionScheduleStatus.Unconfirmed;
      instance: null;
      /** Whether its cancellation is stored, which ends it once the engine can take it. */
      cancelling: boolean;
    }>);

/** Stable schedule-ID-ordered schedules for one exact definition version. */
export type DefinitionScheduleListResponse = Readonly<{
  definition: DeployedDefinitionVersion;
  schedules: readonly DefinitionSchedule[];
  /** How many schedules are missing because their record is damaged; absent without any. */
  unnamed?: number;
}>;

/** One occurrence of a version's Timer start a schedule can fire. */
export type DefinitionScheduleOccurrence = Readonly<{
  dueAt: string;
}>;

/** The engine's occurrences of one exact version's Timer start, due at or after the requested instant, in due order. */
export type DefinitionScheduleOccurrenceListResponse = Readonly<{
  definition: DeployedDefinitionVersion;
  timerStart: PublicTimerStartCapability;
  occurrences: readonly DefinitionScheduleOccurrence[];
}>;

/** The most occurrences one listing returns, and the number listed when the request names none. */
export const definitionScheduleOccurrenceLimit = { maximum: 100, default: 10 } as const;

/** The exact public 409 body selected for an immutable schedule conflict. */
export type DefinitionScheduleConflictErrorResponse = Readonly<{
  error: Readonly<{
    code: "conflict";
    message: string;
  }>;
}>;
