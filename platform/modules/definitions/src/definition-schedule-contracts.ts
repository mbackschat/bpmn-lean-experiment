import type { DefinitionResourceSelection, DefinitionSourceOverlaySelection } from "@bpmn-lean/platform-engine-gateway";
import type { FailureReport } from "@bpmn-lean/platform-recovery-runtime";
import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import type { InPersonsTime, PublicSourceOverlayIdentity } from "@bpmn-lean/platform-contracts";
import type {
  DefinitionMetadata,
  DefinitionReference,
  DefinitionRepository,
  DefinitionSourceIdentity,
  DefinitionStartCapabilities,
  DefinitionScheduledTimerStart,
  ExactArtifactStore,
} from "./contracts.js";
import type { PassOver } from "./damaged-entries.js";
import type {
  ProcessWorkLocatorFactory,
} from "./confirmed-process-instance-contracts.js";
import type {
  ConfirmedProcessInstancePublicationService,
} from "./confirmed-process-instance-publication-service.js";

export const DefinitionScheduleState = {
  Creating: "creating",
  CreatingHost: "creatingHost",
  Scheduled: "scheduled",
  Cancelling: "cancelling",
  Started: "started",
  Refused: "refused",
  Missed: "missed",
  Cancelled: "cancelled",
} as const;

export type DefinitionScheduleState =
  typeof DefinitionScheduleState[keyof typeof DefinitionScheduleState];

/**
 * The public status of a schedule whose due instant has passed and of which nothing tells any more whether it started an
 * instance. It is an answer and no stored state: each reading asks the engine anew.
 */
export const definitionScheduleOutcomeUnknown = "outcomeUnknown";

/** The public status of a stored schedule whose identifier another installation holds in the engine: an answer and no stored state, too. */
export const definitionScheduleIdTaken = "idTaken";

/** Likewise that of one which the engine has not got while the deployment does not serve what its version needs. */
export const definitionScheduleUnserved = "unserved";

/** Likewise that of one of which the store and the engine say what does not fit together. */
export const definitionScheduleUnconfirmed = "unconfirmed";

/** What a stored schedule is told as while the engine does not have it as it is stored. */
export type DefinitionScheduleNotInForce = typeof definitionScheduleIdTaken | typeof definitionScheduleUnserved | typeof definitionScheduleUnconfirmed;

export const DefinitionScheduleHostPhase = {
  Pending: "pending",
  /** The action ran and the engine has not answered its firing yet. */
  Firing: "firing",
  Started: "started",
  /** The action ran and the engine refused the occurrence. */
  Refused: "refused",
  Missed: "missed",
  /** The deployment does not serve now what the version needs, so nothing was created; it may serve it again. */
  Unserved: "unserved",
  /** Nothing the engine can still ask tells whether the occurrence fired. */
  OutcomeUnknown: "outcomeUnknown",
  /** Another installation holds the Schedule's identifier in the engine, so this one's is not there. It can be free again later. */
  IdTaken: "idTaken",
  IntegrityFailure: "integrityFailure",
} as const;

export type DefinitionScheduleReference = DefinitionReference & Readonly<{
  scheduleId: string;
}>;

export type PutDefinitionSchedule = DefinitionScheduleReference & Readonly<{
  /** The occurrence the schedule fires, a canonical UTC instant. */
  dueAt: string;
}>;

/**
 * `processInstanceId` is the engine's identity of the instance the occurrence starts, read from the engine's
 * occurrence listing before reservation, so one occurrence binds at most one schedule.
 */
export type DefinitionSchedulePrivateIdentity = Readonly<{
  processInstanceId: string;
  hostScheduleId: string;
}>;

export type DefinitionScheduleCancellationOrigin =
  | typeof DefinitionScheduleState.CreatingHost
  | typeof DefinitionScheduleState.Scheduled;

export type NewDefinitionScheduleRecord = Readonly<{
  reference: DefinitionScheduleReference;
  definition: DefinitionMetadata;
  timerStart: DefinitionScheduledTimerStart;
  dueAt: string;
  identity: DefinitionSchedulePrivateIdentity;
}>;

/** `processLocator` is set exactly in `started`, `refusalCode` (the engine's code) exactly in `refused`. */
export type DefinitionScheduleRecord = NewDefinitionScheduleRecord & Readonly<{
  state: DefinitionScheduleState;
  cleanupComplete: boolean;
  cancellationOrigin: DefinitionScheduleCancellationOrigin | null;
  processLocator: string | null;
  refusalCode: string | null;
}>;

export type DefinitionScheduleReservation = Readonly<{
  inserted: boolean;
  record: DefinitionScheduleRecord;
}>;

export type DefinitionScheduleTransition = Readonly<{
  state: DefinitionScheduleState;
  cancellationOrigin?: DefinitionScheduleCancellationOrigin | null;
  processLocator?: string | null;
  refusalCode?: string | null;
  cleanupComplete?: boolean;
}>;

/** Atomic persistence operations; every method completes before any host await. */
export interface DefinitionScheduleRepository {
  /**
   * Inserts the record, or returns the one its public identity already holds; throws
   * `DefinitionScheduleConflictError` when another schedule holds its process-instance identity; one that is stored as cancelled holds none.
   */
  reserve(
    record: NewDefinitionScheduleRecord,
  ): Promise<DefinitionScheduleReservation>;
  get(
    reference: DefinitionScheduleReference,
  ): Promise<DefinitionScheduleRecord | null>;
  /** Tells why a row cannot be read to `passOver` and goes on, and fails without it. */
  listForDefinition(
    reference: DefinitionReference,
    passOver?: PassOver,
  ): Promise<ReadonlyArray<DefinitionScheduleRecord>>;
  /**
   * The open rows by identity alone, so that one that does not decode is found and reported by itself; an identity that
   * itself cannot be read goes to `reportUnreadable`.
   */
  listForReconciliation(reportUnreadable: (error: unknown) => void): Promise<ReadonlyArray<DefinitionScheduleReference>>;
  /** Changes the row only while it is exactly `judged`, whose every field its caller may have relied on; `null` when it is another. */
  compareAndSet(
    judged: DefinitionScheduleRecord,
    transition: DefinitionScheduleTransition,
  ): Promise<DefinitionScheduleRecord | null>;
  requestCancellation(
    reference: DefinitionScheduleReference,
  ): Promise<DefinitionScheduleRecord | null>;
  /** Takes a `cancelling` row away while it is exactly `judged`, and answers whether it did; a row in another state throws. */
  remove(judged: DefinitionScheduleRecord): Promise<boolean>;
}

export type DefinitionScheduleValidationRequest = Readonly<{
  bytes: Uint8Array;
  sourceId: string;
  expectedSha256: string;
  semanticProfile: string;
  expectedProcessId: string;
  sourceOverlay?: DefinitionSourceOverlaySelection | null;
  resources: ReadonlyArray<DefinitionResourceSelection>;
}>;

export type AcceptedDefinitionScheduleValidation = Readonly<{
  status: "accepted";
  source: DefinitionSourceIdentity;
  processId: string;
  semanticProfile: string;
  startCapabilities: DefinitionStartCapabilities;
  sourceOverlay: PublicSourceOverlayIdentity | null;
}>;

export type RejectedDefinitionScheduleValidation = Readonly<{
  status: "rejected";
  evidence: string;
}>;

export type DefinitionScheduleValidationResult =
  | AcceptedDefinitionScheduleValidation
  | RejectedDefinitionScheduleValidation;

export type DefinitionTimerStartHostRequest = Readonly<{
  bytes: Uint8Array;
  sourceOverlay?: DefinitionSourceOverlaySelection | null;
  definition: DefinitionMetadata;
  timerStart: DefinitionScheduledTimerStart;
}>;

export type DefinitionScheduleHostRequest = DefinitionTimerStartHostRequest & Readonly<{
  dueAt: string;
  processInstanceId: string;
  hostScheduleId: string;
}>;

export type DefinitionTimerOccurrencesHostRequest = DefinitionTimerStartHostRequest & Readonly<{
  resources: ReadonlyArray<DefinitionResourceSelection>;
  from: string;
  limit: number;
}>;

export type DefinitionTimerOccurrencesHostResult =
  | Readonly<{ kind: "listed"; occurrences: ReadonlyArray<Readonly<{ dueAt: string; processInstanceId: string }>> }>
  | Readonly<{ kind: "refused"; code: string; evidence: string }>
  | Readonly<{ kind: "integrityFailure"; evidence: string }>;

export type PendingDefinitionScheduleHostResult = Readonly<{
  phase: typeof DefinitionScheduleHostPhase.Pending | typeof DefinitionScheduleHostPhase.Firing;
  paused: boolean;
}>;

export type StartedDefinitionScheduleHostResult = Readonly<{
  phase: typeof DefinitionScheduleHostPhase.Started;
  processInstanceId: string;
  processLocator: string;
}>;

export type RefusedDefinitionScheduleHostResult = Readonly<{
  phase: typeof DefinitionScheduleHostPhase.Refused;
  code: string;
}>;

export type MissedDefinitionScheduleHostResult = Readonly<{
  phase: typeof DefinitionScheduleHostPhase.Missed | typeof DefinitionScheduleHostPhase.IdTaken;
}>;

export type IntegrityDefinitionScheduleHostResult = Readonly<{
  phase: typeof DefinitionScheduleHostPhase.IntegrityFailure;
  evidence: string;
}>;

export type UnservedDefinitionScheduleHostResult = Readonly<{
  phase: typeof DefinitionScheduleHostPhase.Unserved;
  evidence: string;
}>;

export type UnknownDefinitionScheduleHostResult = Readonly<{
  phase: typeof DefinitionScheduleHostPhase.OutcomeUnknown;
  evidence: string;
  /** The engine still has the firing, which ended without an answer; otherwise nothing of it is left. */
  firingFailed: boolean;
}>;

export type DefinitionScheduleHostResult =
  | PendingDefinitionScheduleHostResult
  | StartedDefinitionScheduleHostResult
  | RefusedDefinitionScheduleHostResult
  | MissedDefinitionScheduleHostResult
  | UnservedDefinitionScheduleHostResult
  | UnknownDefinitionScheduleHostResult
  | IntegrityDefinitionScheduleHostResult;

/** Handle-free host capability consumed by the definition schedule lifecycle. */
export interface DefinitionScheduleHost {
  validateDefinition(
    request: DefinitionScheduleValidationRequest,
  ): Promise<DefinitionScheduleValidationResult>;
  occurrences(
    request: DefinitionTimerOccurrencesHostRequest,
  ): Promise<DefinitionTimerOccurrencesHostResult>;
  createOrCompare(
    request: DefinitionScheduleHostRequest,
  ): Promise<DefinitionScheduleHostResult>;
  inspect(
    request: DefinitionScheduleHostRequest,
  ): Promise<DefinitionScheduleHostResult>;
  /** Stops an existing Schedule. */
  pause(
    request: DefinitionScheduleHostRequest,
  ): Promise<DefinitionScheduleHostResult>;
  /** Stops the Schedule of a creation nobody answered: a missing one is created paused, so a late create finds it. */
  hold(
    request: DefinitionScheduleHostRequest,
  ): Promise<DefinitionScheduleHostResult>;
  /** Answers `true` once the Schedule is gone, `false` while a stopped one must stay to refuse a late create. */
  delete(request: DefinitionScheduleHostRequest): Promise<boolean>;
}

export type DefinitionScheduleIdentityGenerators = Readonly<{
  hostScheduleId: (reference: DefinitionScheduleReference) => string;
}>;

export type DefinitionScheduleBase = Readonly<{
  scheduleId: string;
  definition: DefinitionMetadata;
  timerStart: DefinitionScheduledTimerStart;
  dueAt: string;
}>;

export type DefinitionSchedule =
  | (DefinitionScheduleBase & Readonly<{
      status: typeof DefinitionScheduleState.Scheduled;
      instance: null;
    }>)
  | (DefinitionScheduleBase & Readonly<{
      status: typeof DefinitionScheduleState.Started;
      instance: Readonly<{
        processInstanceId: string;
        definition: DefinitionMetadata;
      }>;
    }>)
  | (DefinitionScheduleBase & Readonly<{
      status: typeof DefinitionScheduleState.Refused;
      instance: null;
      refusal: string;
    }>)
  | (DefinitionScheduleBase & Readonly<{
      status: typeof DefinitionScheduleState.Missed;
      instance: null;
    }>)
  | (DefinitionScheduleBase & Readonly<{
      status: typeof DefinitionScheduleState.Cancelled;
      instance: null;
    }>)
  | (DefinitionScheduleBase & Readonly<{
      status: typeof definitionScheduleOutcomeUnknown;
      instance: null;
    }>)
  | (DefinitionScheduleBase & Readonly<{
      status: DefinitionScheduleNotInForce;
      instance: null;
      /** Whether its cancellation is stored. */
      cancelling: boolean;
    }>);

/** The occurrences of one exact version's Timer start, due at or after the requested instant. */
export type DefinitionScheduleOccurrences = Readonly<{
  definition: DefinitionMetadata;
  timerStart: DefinitionScheduledTimerStart;
  occurrences: ReadonlyArray<Readonly<{ dueAt: string }>>;
}>;

export type PutDefinitionScheduleResult = Readonly<{
  created: boolean;
  schedule: DefinitionSchedule;
}>;

export const DefinitionScheduleConflict = {
  /** Another planned start has the date. */
  DateHeld: "dateHeld",
  /** Another one has it whose cancellation is stored and not confirmed, so it may still start the instance of the date. */
  DateNotFreed: "dateNotFreed",
  /** The ID belongs to a planned start of another date. */
  IdUsed: "idUsed",
  /** The one to cancel has its outcome, or its action ran and waits for the engine's answer. */
  PastCancelling: "pastCancelling",
  /** The one to take away still has to refuse a create call that may be under way. */
  NotRemovableYet: "notRemovableYet",
  /** Another request took the planned start away meanwhile. */
  Removed: "removed",
} as const;

export type DefinitionScheduleConflict = typeof DefinitionScheduleConflict[keyof typeof DefinitionScheduleConflict];

/** The request cannot be met beside a planned start that is stored. */
export class DefinitionScheduleConflictError extends Error {
  readonly conflict: DefinitionScheduleConflict;
  /** The planned start in the way, `null` where it is none of the version asked about. */
  readonly scheduleId: string | null;

  constructor(message: string, conflict: DefinitionScheduleConflict, scheduleId: string | null) {
    super(message);
    this.conflict = conflict;
    this.scheduleId = scheduleId;
    this.name = "DefinitionScheduleConflictError";
  }
}

const notInForceDiagnoses = {
  [definitionScheduleIdTaken]: FailureDiagnosis.PlannedStartIdTaken,
  [definitionScheduleUnserved]: FailureDiagnosis.PlannedStartUnserved,
  [definitionScheduleUnconfirmed]: FailureDiagnosis.PlannedStartUnconfirmed,
} as const satisfies Record<DefinitionScheduleNotInForce, FailureDiagnosis>;

/** The engine does not have the row's Schedule as the row says. It concerns this one row, which stays as it is. */
export class DefinitionScheduleNotInForceError extends DiagnosedFailure {
  readonly record: DefinitionScheduleRecord;
  readonly status: DefinitionScheduleNotInForce;

  constructor(record: DefinitionScheduleRecord, status: DefinitionScheduleNotInForce, options: Readonly<{ cause?: unknown }> = {}) {
    super(notInForceDiagnoses[status], { processInstanceId: record.identity.processInstanceId, ...options });
    this.name = "DefinitionScheduleNotInForceError";
    this.record = record;
    this.status = status;
  }
}

/**
 * The engine gave no answer while the person waited. `record` is the row that is stored all the same, `null` where the request had stored none
 * and stores none later. Without a `cause` only the person's time was over, which is no failure of the server.
 */
export class DefinitionScheduleUnansweredError extends Error {
  readonly record: DefinitionScheduleRecord | null;

  constructor(record: DefinitionScheduleRecord | null, options: Readonly<{ cause?: unknown }> = {}) {
    super(`the engine gave no answer about a planned start${options.cause instanceof Error ? `: ${options.cause.message}` : ""}`, options);
    this.name = "DefinitionScheduleUnansweredError";
    this.record = record;
  }
}

export class DefinitionScheduleIntegrityError extends Error {
  constructor(message: string) {
    super(message);
    this.name = "DefinitionScheduleIntegrityError";
  }
}

export class DefinitionScheduleNotFoundError extends Error {
  readonly reference: Readonly<{ processId: string; version: number }>;

  constructor(reference: Readonly<{ processId: string; version: number }>) {
    super(`definition ${reference.processId}/${reference.version} was not found`);
    this.name = "DefinitionScheduleNotFoundError";
    this.reference = { ...reference };
  }
}

export class DefinitionScheduleValidationError extends Error {
  constructor(message: string) {
    super(message);
    this.name = "DefinitionScheduleValidationError";
  }
}

export type DefinitionScheduleServiceDependencies = Readonly<{
  artifacts: ExactArtifactStore;
  definitions: DefinitionRepository;
  schedules: DefinitionScheduleRepository;
  host: DefinitionScheduleHost;
  identities: DefinitionScheduleIdentityGenerators;
  now: () => number;
  confirmedInstances: ConfirmedProcessInstancePublicationService;
  locators: ProcessWorkLocatorFactory;
  /** Told why a host call had no answer where a later failure is the one that is thrown. */
  reportFailure: FailureReport;
  /** How long whoever plans, reads or cancels a start waits for the engine, `withoutPerson` where nobody does. */
  inPersonsTime: InPersonsTime;
}>;
