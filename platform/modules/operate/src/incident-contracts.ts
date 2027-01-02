import type {
  HeldStep,
  IncidentActionRequest,
  IncidentActionResult,
  IncidentAuditEvent,
  IncidentAuditEventSeed,
  IncidentAuditOutcome,
  PublicCancelIncidentProcessInteraction,
  PublicCancelInstanceInteraction,
  PublicEffectIncident,
  PublicEffectIncidentId,
  PublicEffectOccurrenceId,
  PublicHeldStepId,
  PublicIncidentSnapshot,
  PublicProcessInstanceIdentity,
  PublicReleaseHeldStepInteraction,
  PublicRetryIncidentInteraction,
  UnsupportedIncident,
  UntakenStepsReading,
  InstanceWaitingSteps,
  StepNoticeFailure,
} from "@bpmn-lean/platform-contracts";
import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";

export type {
  IncidentActionRequest,
  IncidentActionResult,
  IncidentAuditEvent,
  IncidentAuditEventSeed,
  IncidentAuditOutcome,
};

export type ConfirmedProcessOperationsPublication = Readonly<{
  instance: PublicProcessInstanceIdentity;
  locator: string;
}>;

export type OperateProcessObservation = "active" | "closed" | "indeterminate";

/** `businessKey` is what the platform's own start named the instance; the engine's record of its beginning tells it of any other. */
export type ConfirmedProcessStart = ConfirmedProcessOperationsPublication & Readonly<{ businessKey?: string }>;

export type OperateProcessRegistration = ConfirmedProcessOperationsPublication & Readonly<{
  ordinal: number;
  observation: OperateProcessObservation;
}>;

export type IncidentEffectOccurrenceId = PublicEffectOccurrenceId;
export type IncidentId = PublicEffectIncidentId;
export type EffectIncident = PublicEffectIncident;
export type RetryIncidentInteraction = PublicRetryIncidentInteraction;
export type CancelIncidentProcessInteraction = PublicCancelIncidentProcessInteraction;
export type CancelInstanceInteraction = PublicCancelInstanceInteraction;
export type ReleaseHeldStepInteraction = PublicReleaseHeldStepInteraction;

export type IncidentPublishedOperations = Readonly<{
  incident: EffectIncident;
  interactions:
    | readonly [RetryIncidentInteraction]
    | readonly [RetryIncidentInteraction, CancelIncidentProcessInteraction];
}>;

export type IncidentSnapshot = PublicIncidentSnapshot;

export type IncidentObservationResult =
  | Readonly<{
      status: "observed";
      incidents: readonly IncidentPublishedOperations[];
      unsupportedIncidents: readonly UnsupportedIncident[];
      heldSteps: readonly HeldStep[];
      untakenSteps: UntakenStepsReading;
      /** Absent where no due step waits for another of the instance to finish. */
      waitingSteps?: InstanceWaitingSteps;
      /** Why the untaken or the waiting steps are not known, which costs nothing else of the instance. */
      stepsFailure?: StepNoticeFailure;
    }>
  | Readonly<{ status: "unreadable"; cause: unknown }>
  | Readonly<{ status: "closed" | "unknown" | "unavailable" }>;

export interface IncidentOperationsGateway {
  observeIncidents(request: Readonly<{
    locator: string;
    hostingProcessInstanceId: string;
  }>): Promise<unknown>;
  /** Sends nothing any more from `sendBeforeEpochMs` on: somebody else may have settled the action by then. */
  submitIncidentOperation(request: IncidentOperationSubmission, sendBeforeEpochMs: number): Promise<unknown>;
  /** Allows a held step one more attempt, under the same limit. */
  releaseHeldStep(request: HeldStepRelease, sendBeforeEpochMs: number): Promise<unknown>;
  /** Ends the hosting instance with everything in it, under the same limit. */
  cancelInstance(request: InstanceCancellation, sendBeforeEpochMs: number): Promise<unknown>;
}

export type InstanceCancellation = Readonly<{ locator: string; hostingProcessInstanceId: string; commandId: string }>;

export type HeldStepRelease = Readonly<{
  locator: string;
  hostingProcessInstanceId: string;
  commandId: string;
  heldStepId: PublicHeldStepId;
}>;

export type IncidentOperationStimulus =
  | Readonly<{
      kind: "retryIncident";
      commandId: string;
      incidentId: IncidentId;
    }>
  | Readonly<{
      kind: "cancelIncidentProcess";
      commandId: string;
      processInstanceId: string;
      incidentId: IncidentId;
    }>;

export type IncidentOperationSubmission = Readonly<{
  locator: string;
  hostingProcessInstanceId: string;
  stimulus: IncidentOperationStimulus;
}>;

export type IncidentActionState =
  | "reserved"
  | "submitting"
  | "committed"
  | "rejected"
  | "indeterminate"
  | "outcomeUnknown";

type ActionBindingOf<Subject> = Readonly<{
  actionId: string;
  actorId: string;
  hostingInstance: PublicProcessInstanceIdentity;
  locator: string;
}> & Readonly<Subject>;

/**
 * The incident of an action, in the form in which both databases hold it. `arguments` is always empty and says nothing of the
 * step, which can have had input values: an action keeps none, nor how many there were, nor that the step is a Script. A stored action is read in this exact
 * form only, so whoever changes it has to rewrite the stored ones, or their repeats and their recovery fail.
 */
export type BoundIncident = Omit<EffectIncident, "calledProcess" | "effect" | "script"> & Readonly<{
  effect: Pick<EffectIncident["effect"], "id" | "descriptor"> & Readonly<{ arguments: readonly [] }>;
}>;

export type BoundIncidentAction = ActionBindingOf<{
  incident: BoundIncident;
  interaction: RetryIncidentInteraction | CancelIncidentProcessInteraction;
}>;
export type BoundHeldStepRelease = ActionBindingOf<{ interaction: ReleaseHeldStepInteraction }>;
/** Its interaction names the hosting instance, never one that it called: the engine ends no called instance alone. */
export type BoundInstanceCancellation = ActionBindingOf<{ interaction: CancelInstanceInteraction }>;
export type IncidentActionBinding = BoundIncidentAction | BoundHeldStepRelease | BoundInstanceCancellation;

export type StoredIncidentAction = Readonly<{
  binding: IncidentActionBinding;
  state: IncidentActionState;
  result: IncidentActionResult | null;
}>;

export interface IncidentAuditEventFactory {
  create(seed: IncidentAuditEventSeed): IncidentAuditEvent;
}

export type IncidentAuditOutboxItem = Readonly<{
  ordinal: number;
  event: IncidentAuditEvent;
}>;

export type IncidentActionReservationResult =
  | Readonly<{ kind: "reserved" | "retained"; action: StoredIncidentAction }>
  | Readonly<{ kind: "forbidden" | "conflict" }>
  /** These cancellations of the instance have no final result yet (`waitsForCancel`), so nothing was stored. */
  | Readonly<{ kind: "cancelUnderway"; cancellations: readonly string[] }>;

/** An action acquired from `reserved` was never sent before; `indeterminate` and `submitting` leave that open. */
export type IncidentActionSubmissionResult =
  | Readonly<{ kind: "acquired"; from: "reserved" | "indeterminate"; action: StoredIncidentAction }>
  | Readonly<{ kind: "retained"; action: StoredIncidentAction }>
  | Readonly<{ kind: "conflict" }>;

export type IncidentActionOutcomeResult =
  | Readonly<{ kind: "recorded" | "retained"; action: StoredIncidentAction }>
  | Readonly<{ kind: "conflict" }>;

export interface IncidentActionRepository {
  get(actionId: string): Promise<StoredIncidentAction | null>;
  reserve(
    binding: IncidentActionBinding,
    audit: IncidentAuditEvent,
  ): Promise<IncidentActionReservationResult>;
  beginSubmission(
    actionId: string,
    binding: IncidentActionBinding,
  ): Promise<IncidentActionSubmissionResult>;
  recordOutcome(
    binding: IncidentActionBinding,
    result: IncidentActionResult,
    audit: IncidentAuditEvent,
  ): Promise<IncidentActionOutcomeResult>;
  /**
   * The actions a start-up recovery decides, by identity alone, so that one that does not decode is found and reported by
   * itself; an identity that itself cannot be read goes to `reportUnreadable`.
   */
  listReconciliableActionIds(reportUnreadable: (error: unknown) => void): Promise<ReadonlyArray<string>>;
  listUndeliveredAuditEvents(limit?: number): Promise<ReadonlyArray<IncidentAuditOutboxItem>>;
  acknowledgeAuditEvent(eventId: string): Promise<void>;
}

/** Applies lease-fenced incident-action transitions through the caller's transaction. */
export interface IncidentActionRecoveryRepository {
  /** Whether this call moved the action from `expected` to `submitting`; another may have done it since. */
  applyRecoverySubmission(
    session: PostgresqlSession,
    expected: StoredIncidentAction,
  ): Promise<boolean>;
  applyRecoveryOutcome(
    session: PostgresqlSession,
    expected: StoredIncidentAction,
    result: IncidentActionResult,
    audit: IncidentAuditEvent,
  ): Promise<void>;
}

export const maximumIncidentAuditDeliveryBatchSize = 1_000;

export function requireIncidentAuditDeliveryLimit(limit: number | undefined): number | undefined {
  if (limit === undefined) return undefined;
  if (!Number.isSafeInteger(limit) || limit < 1 || limit > maximumIncidentAuditDeliveryBatchSize) {
    throw new RangeError(
      `Incident audit delivery limit must be an integer from 1 through ${maximumIncidentAuditDeliveryBatchSize}`,
    );
  }
  return limit;
}

export type AuthorizedIncidentActor = Readonly<{ actorId: string }>;

export type IncidentMutationResult =
  | Readonly<{ kind: "result"; result: IncidentActionResult }>
  | Readonly<{ kind: "forbidden" | "conflict" | "cancelUnderway" }>
  /** Only of the cancellation of an instance, which names one that the platform does not hold. */
  | Readonly<{ kind: "notFound" }>;

/** `cause` is set only when a caught failure was met, which the HTTP boundary then reports. */
export class IncidentSnapshotUnavailableError extends Error {
  constructor(cause?: unknown) {
    super("The current incident snapshot is unavailable.", { cause });
    this.name = "IncidentSnapshotUnavailableError";
  }
}

/** An incident or held step that nobody could be asked for, or that none of the open instances read has, while not all of them could be read. */
export class IncidentEntryNotFoundError extends IncidentSnapshotUnavailableError {
  /** `isTooEarly` says that Temporal knows no such Process instance, and that this counts once the engine has been found for an hour. */
  constructor(readonly isTooEarly = false) {
    super();
    this.name = "IncidentEntryNotFoundError";
  }
}

/** The engine has the Process instance of the entry, and Product 2 has not taken it up yet. */
export class IncidentEntryNotRecordedYetError extends IncidentSnapshotUnavailableError {
  constructor() {
    super();
    this.name = "IncidentEntryNotRecordedYetError";
  }
}

export class OperateIncidentIntegrityError extends Error {
  constructor(message: string) {
    super(message);
    this.name = "OperateIncidentIntegrityError";
  }
}

export class OperateIncidentStoredValueError extends Error {
  constructor(cause: unknown) {
    super("stored Operate incident value is invalid", { cause });
    this.name = "OperateIncidentStoredValueError";
  }
}
