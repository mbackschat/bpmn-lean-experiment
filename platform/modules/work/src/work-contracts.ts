import type { DeepReadonly } from "@bpmn-lean/contract-types";
import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import type {
  CompletionRefusalReason,
  PublicProcessInstanceIdentity,
  PublicFormValue,
  PublicWorkTaskId,
  HumanTaskCatalogBindingIdentityV1,
  WorkAuditEvent,
  WorkClaimResult,
  WorkCompletionResult,
  WorkReleaseResult,
} from "@bpmn-lean/platform-contracts";

export type ConfirmedProcessWorkPublication = DeepReadonly<{
  instance: PublicProcessInstanceIdentity;
  locator: string;
}>;

/**
 * Asks the rest of the platform about an instance the engine does not know. `true` means that its end or stop is known, since the
 * engine told it while it knew the instance or its history is retained to that end, or that an operator released it. No task of it is shown then.
 * `false` means that nobody knows, which decides nothing; that the engine does not know the instance is by itself never a reason for `true`.
 */
export type KnownInstanceEnds = Readonly<{
  hasKnownEnd(processInstanceId: string): Promise<boolean>;
}>;

export type WorkProcessObservation = "active" | "closed" | "indeterminate";

export type WorkProcessRegistration = ConfirmedProcessWorkPublication & DeepReadonly<{
  observation: WorkProcessObservation;
}>;

/** A task occurrence stays paired with the hosting Process that supplied it. */
export type WorkTaskReference = DeepReadonly<{
  hostingProcessInstanceId: string;
  taskId: PublicWorkTaskId;
}>;

export type WorkClaimSnapshot = DeepReadonly<{
  claimGeneration: number;
  claim: null | { actorId: string; generation: number };
}>;

/** Whom the model names for the task that an action is about, as the engine has it now. Without it a task that nobody claimed yet passes for free. */
type NamedForTask = Readonly<{ namedPerson?: string | undefined }>;

export type WorkClaimTransitionInput = NamedForTask & DeepReadonly<{
  actionId: string;
  actorId: string;
  task: WorkTaskReference;
  expectedGeneration: number;
  audit: {
    claimed: WorkAuditEvent;
    idempotent: WorkAuditEvent;
    conflict: WorkAuditEvent;
  };
}>;

export type WorkClaimTransitionResult =
  | DeepReadonly<{ kind: "claimed"; result: WorkClaimResult }>
  | DeepReadonly<{ kind: "idempotent"; result: WorkClaimResult }>
  | DeepReadonly<{ kind: "conflict" }>
  /** The instance was deleted. */
  | DeepReadonly<{ kind: "notFound" }>;

export type StoredWorkClaimReleaseAction =
  | DeepReadonly<{
      binding: {
        actionId: string;
        actorId: string;
        task: WorkTaskReference;
        kind: "claim";
        expectedGeneration: number;
      };
      result: WorkClaimResult;
    }>
  | DeepReadonly<{
      binding: {
        actionId: string;
        actorId: string;
        task: WorkTaskReference;
        kind: "release";
        generation: number;
        /** Whose claim an operator freed the task from; without it the actor gave back their own. */
        heldBy?: string;
      };
      result: WorkReleaseResult;
    }>;

export type WorkReleaseTransitionInput = NamedForTask & DeepReadonly<{
  actionId: string;
  actorId: string;
  task: WorkTaskReference;
  generation: number;
  /** Who holds the claim that an operator takes away; without it the actor gives back their own. */
  heldBy?: string;
  audit: {
    released: WorkAuditEvent;
    idempotent: WorkAuditEvent;
    conflict: WorkAuditEvent;
  };
}>;

export type WorkReleaseTransitionResult =
  | DeepReadonly<{ kind: "released"; result: WorkReleaseResult }>
  | DeepReadonly<{ kind: "idempotent"; result: WorkReleaseResult }>
  | DeepReadonly<{ kind: "conflict" }>
  /** The engine may still act on a completion of this claim, whose values would then meet the next holder's task. */
  | DeepReadonly<{ kind: "completionUnderway" }>
  | DeepReadonly<{ kind: "notFound" }>;

/** What a person decides about a stored value that the one field of a generated form cannot show: it goes or it stays. */
export type WorkMisfitDecision = DeepReadonly<{ kind: "null" }> | WorkKeptValue;

export type WorkSubmittedField =
  | DeepReadonly<{
      key: string;
      declaredType: "string";
      value: { kind: "string"; value: string } | WorkMisfitDecision;
    }>
  | DeepReadonly<{
      key: string;
      declaredType: "boolean";
      value: { kind: "boolean"; value: boolean } | WorkMisfitDecision;
    }>;

export type LegacyWorkCompletionBinding = DeepReadonly<{
  actionId: string;
  actorId: string;
  task: WorkTaskReference;
  claimGeneration: number;
  /** `null` completes a task that asks for no entries. */
  submittedField: WorkSubmittedField | null;
}>;

export type WorkComputedSubmittedValue = Exclude<
  PublicFormValue,
  Readonly<{ kind: "absent" | "unsupported" }>
>;

/** The value that an item has as the engine completes the task: of a field hidden for the chosen action, or left alone with a value it cannot show. */
export type WorkKeptValue = DeepReadonly<{ kind: "kept" }>;

export type WorkComputedSubmittedBinding = DeepReadonly<{
  key: string;
  value: WorkComputedSubmittedValue | WorkKeptValue;
}>;

export type StructuredWorkCompletionBinding = DeepReadonly<{
  actionId: string;
  actorId: string;
  task: WorkTaskReference;
  claimGeneration: number;
  structuredCompletion: {
    catalogIdentity: HumanTaskCatalogBindingIdentityV1;
    resolutionActionId: string;
    /**
     * The versions of the values that the form showed, one for each of its fields, where the request named them. For a
     * field that is `kept` they alone tell which value was approved.
     */
    shownVersions?: string[];
    /**
     * The fields the request named, in canonical order. `submittedValues` has an entry for every field, so it
     * does not tell a request that left one out from one that named that value.
     */
    submittedKeys: string[];
    submittedValues: WorkComputedSubmittedBinding[];
  };
}>;

export type WorkCompletionBinding =
  | LegacyWorkCompletionBinding
  | StructuredWorkCompletionBinding;

export type WorkCompletionState =
  | "reserved"
  | "submitting"
  | "committed"
  | "rejected"
  | "indeterminate";

/**
 * How long a submission belongs to the process that began it. Recovery takes the action over afterwards and may settle it,
 * so that process sends nothing any more by then.
 */
export const submissionOwnedMs = 60_000;

export type StoredWorkCompletionAction = DeepReadonly<{
  binding: WorkCompletionBinding;
  state: WorkCompletionState;
  result: WorkCompletionResult | null;
}>;

export type WorkCompletionReservationInput = NamedForTask & DeepReadonly<{
  binding: WorkCompletionBinding;
  audit: WorkAuditEvent;
}>;

/** `completionUnderway`: another action of the same claim is not decided yet, so this one was not stored. */
export type WorkCompletionReservationResult =
  | DeepReadonly<{ kind: "reserved"; action: StoredWorkCompletionAction }>
  | DeepReadonly<{ kind: "retained"; action: StoredWorkCompletionAction }>
  | DeepReadonly<{ kind: "completionUnderway" }>
  | DeepReadonly<{ kind: "conflict" }>
  | DeepReadonly<{ kind: "notFound" }>;

/** `claimLost`: the action was never sent and its claim has passed on, so it stays `reserved` and is not sent now. */
export type WorkCompletionSubmissionResult =
  | DeepReadonly<{ kind: "acquired"; action: StoredWorkCompletionAction }>
  | DeepReadonly<{ kind: "retained"; action: StoredWorkCompletionAction }>
  | DeepReadonly<{ kind: "claimLost" }>
  | DeepReadonly<{ kind: "conflict" }>;

export type WorkCompletionOutcome =
  | DeepReadonly<{ kind: "committed" }>
  | DeepReadonly<{
      kind: "semanticRejected";
      outcome: "rolledBack" | "rejected" | "semanticFailure" | "unsupported";
      reason?: CompletionRefusalReason;
      names?: readonly string[];
    }>
  | DeepReadonly<{ kind: "processClosed" }>
  | DeepReadonly<{ kind: "indeterminate" }>;

/**
 * What one submission learned. That it was refused, was not taken or came after the instance's end settles the action only
 * if no answer to an earlier submission was lost, which may have committed; the stored action alone knows, so such an
 * outcome brings the audit event of either case. A refusal with one event is proven: the task was still open after it.
 */
export type WorkCompletionOutcomeInput =
  | DeepReadonly<{
      binding: WorkCompletionBinding;
      outcome: Exclude<WorkCompletionOutcome, { kind: "processClosed" }>;
      audit: WorkAuditEvent;
    }>
  | DeepReadonly<{
      binding: WorkCompletionBinding;
      outcome: Extract<WorkCompletionOutcome, { kind: "semanticRejected" | "processClosed" }> | { kind: "notTaken"; waitsForService?: true };
      audit: { nothingTaken: WorkAuditEvent; answerLostBefore: WorkAuditEvent };
    }>;

export type WorkCompletionOutcomeResult =
  | DeepReadonly<{ kind: "recorded"; action: StoredWorkCompletionAction }>
  | DeepReadonly<{ kind: "retained"; action: StoredWorkCompletionAction }>
  /** The data of the instance was deleted or is about to be, so nothing was stored. */
  | DeepReadonly<{ kind: "notFound" }>
  | DeepReadonly<{ kind: "conflict" }>;

export type WorkAuditOutboxItem = DeepReadonly<{
  ordinal: number;
  event: WorkAuditEvent;
}>;

export type WorkAuditEventSeed = Omit<WorkAuditEvent, "eventId" | "recordedAt">;

export interface WorkAuditEventFactory {
  create(input: WorkAuditEventSeed): WorkAuditEvent;
}

export class WorkRepositoryIntegrityError extends Error {
  constructor(message: string) {
    super(message);
    this.name = "WorkRepositoryIntegrityError";
  }
}

export class WorkRepositoryStoredValueError extends Error {
  constructor(cause: unknown) {
    super("stored Work repository value is invalid", { cause });
    this.name = "WorkRepositoryStoredValueError";
  }
}

export class WorkSchemaResetRequiredError extends DiagnosedFailure {
  constructor() {
    super(FailureDiagnosis.LocalWorkSchema);
    this.name = "WorkSchemaResetRequiredError";
  }
}
