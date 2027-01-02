import type { DeepReadonly } from "@bpmn-lean/contract-types";

import type { PublicAgedReadings } from "./aged-readings.js";
import type { AuditOrder } from "./audit-cursor.js";
import type { HistoryCompleteness, HistoryMark } from "./history-marks.js";
import type { PublicCalledProcess } from "./called-process.js";
import { PublicApiErrorCode } from "./definitions.js";
import type {
  PublicApiErrorCode as LegacyPublicApiErrorCode,
  PublicApiErrorResponse,
} from "./definitions.js";
import type { LaterActionMark } from "./later-action-mark.js";
import type { PublicEntryBusinessKeys } from "./listed-step-texts.js";
import type { PublicProcessInstanceIdentity } from "./process-instances.js";
import type { PublicUnreadInstances } from "./unread-instances.js";
import type { PublicUnsupportedTask } from "./unsupported-entries.js";
import type {
  PublicTaskForm,
  WorkFormValidationErrorResponse,
} from "./work-form-contracts.js";
import type {
  LegacyWorkCompletionRequest,
  StructuredWorkCompletionRequestV1,
} from "./work-completion-contracts.js";
import type { PublicEmptyCompletion, WorkCompletionRequestWithoutEntries } from "./work-completion-without-form.js";

export { completesWithoutEntries } from "./work-completion-contracts.js";
export type { PublicEmptyCompletion, PublicTakenOverValue, WorkCompletionRequestWithoutEntries } from "./work-completion-without-form.js";
export type {
  FormValidationIssue,
  FormValidationIssueTarget,
  HumanTaskCatalogBindingIdentityV1,
  PublicStructuredFormFieldValueV1,
  PublicStructuredTaskFormV1,
  PublicTaskForm,
  WorkFormValidationErrorResponse,
} from "./work-form-contracts.js";
export type {
  LegacyWorkCompletionRequest,
  StructuredWorkCompletionRequestV1,
} from "./work-completion-contracts.js";
export {
  LegacyWorkCompletionRequestBodyByteLimit,
  StructuredWorkCompletionRequestBodyByteLimit,
  workCompletionPatchByteLimit,
  structuredWorkCompletionRequestSchemaVersion,
} from "./work-completion-contracts.js";
export { charactersToShorten, workCompletionCanonicalJsonByteLength } from "./work-completion-canonical-json.js";
export {
  FormValidationIssueCode,
  structuredTaskFormSchemaVersion,
} from "./work-form-contracts.js";

/** Exact semantic identity of one engine-published User Task occurrence. */
export type PublicWorkTaskId = DeepReadonly<{
  processInstanceId: string;
  elementId: string;
  activation: number;
}>;

export type PublicWorkTaskAssignment = DeepReadonly<{
  assignment: {
    candidates: [{ kind: "group"; id: string }];
  };
}>;

export type PublicWorkTaskForm = DeepReadonly<{
  form: {
    fields: [{ key: string; type: "string" | "boolean" }];
  };
}>;

/** At least one of both. A task whose model names no group has no `assignment`, and only the operations group is told of it. */
export type PublicWorkTaskMetadata =
  | PublicWorkTaskAssignment
  | PublicWorkTaskForm
  | (PublicWorkTaskAssignment & PublicWorkTaskForm);

/** The group whose members may claim the task, `null` where its model names none. */
export function candidateGroupOf({ metadata }: Readonly<{ metadata?: PublicWorkTaskMetadata | undefined }>): string | null {
  return metadata !== undefined && "assignment" in metadata ? metadata.assignment.candidates[0].id : null;
}

export type PublicWorkTaskCatalogPresentation = DeepReadonly<{
  worklistPriority: number;
}>;

/**
 * One current actor-visible task with its distinct semantic and hosting identities. The list of tasks names the business keys
 * that are known: that of the task's own process and that of the original one, and in the answer to a search also `between`, those of the
 * processes in between without which the two would not explain the match. An instance has no key unless its start or its Call Activity
 * gave it one, and a called one does not inherit any.
 *
 * `lostByRelease` is present exactly when the current actor holds the task and could not claim it again after a release, as somebody whom the
 * model names and who is not in its group.
 */
export type PublicWorkTask = DeepReadonly<{
  task: {
    id: PublicWorkTaskId;
    name: string | null;
    state: "active";
    metadata?: PublicWorkTaskMetadata;
    calledProcess?: PublicCalledProcess;
  };
  hostingInstance: PublicProcessInstanceIdentity;
  claimGeneration: number;
  claim: null | { actorId: string; generation: number };
  claimableByCurrentActor: boolean;
  lostByRelease?: true;
  businessKeys?: PublicEntryBusinessKeys;
  catalogPresentation?: PublicWorkTaskCatalogPresentation;
}>;

/**
 * `unsupportedTasks` is present exactly when the reader belongs to the operations group and an open task cannot be
 * presented; `tasks` never holds such a task, and nobody else is told of one. `unread` is present exactly when an open
 * instance could not be read, so its tasks are missing here, or has changed since; only the operations group is told which instances
 * failed.
 * `unrecordedInstances` is present exactly when the platform found instances in the engine that it has not taken up, whose
 * tasks are missing here too; the instance search tells the operations group more of them. `lostRecords` counts the instances
 * whose own record the platform has lost, ended ones included; it is present exactly when there are any that nobody has dealt
 * with, whose tasks may be missing here without a name. `lostRecordsNotCounted` stands in its place while the server still counts them, for some
 * seconds after its start. `aged` is present exactly when an instance was read longer ago than the permitted age,
 * `everyInstanceAskedSinceEpochMs` as in `PublicIncidentSnapshot`.
 *
 * The tasks come in pages, in the order in which they are to be worked on: the ones the reader has claimed, then by priority, then those of the
 * instance registered first, of which a large one gives its first tasks of a group and lets those of others with the same priority go before
 * the rest. `nextPage` is present exactly when a further page may have tasks, and is the place that asks for it. Only it tells whether more
 * follows: a page can have fewer tasks than others, and even none, since those of instances that have just ended are left out.
 * `allTasks` is present exactly when this page is not the whole list. It counts the tasks of the whole one, and `isMore` says that there are more
 * than that. In the answer to
 * a search `tasks` and `unsupportedTasks` are the matches, `allTasks` counts these, and the rest is as without it.
 * `unsearchedBusinessKeys` is there only, exactly when a business key could not be read, so that a match by it may be missing.
 *
 * The list of claimed tasks, which only the operations group gets, has the same form: `tasks` are all that anybody has claimed, the
 * reader's own among them, by the name of who holds them and then as they are to be worked on, and it never has `unsupportedTasks`.
 */
export type WorkTaskSnapshot = DeepReadonly<{
  tasks: (PublicWorkTask & LaterActionMark)[];
  unsupportedTasks?: [PublicUnsupportedTask, ...PublicUnsupportedTask[]];
  unread?: PublicUnreadInstances;
  unrecordedInstances?: true;
  lostRecords?: number;
  lostRecordsNotCounted?: true;
  aged?: PublicAgedReadings;
  everyInstanceAskedSinceEpochMs?: number;
  allTasks?: { counted: number; isMore?: true };
  nextPage?: string;
  unsearchedBusinessKeys?: true;
}>;

/**
 * The current state of a form field's variable. An Integer or a null stands without the Java class or type the engine
 * knows of it. `unsupported` is any value outside the other arms, a Decimal, a Date or a too long list among them: no
 * field is compatible with it, and its content is not told.
 */
export type PublicFormValue =
  | DeepReadonly<{ kind: "absent" }>
  | DeepReadonly<{ kind: "null" }>
  | DeepReadonly<{ kind: "string"; value: string }>
  | DeepReadonly<{ kind: "boolean"; value: boolean }>
  | DeepReadonly<{ kind: "integer"; value: number }>
  | DeepReadonly<{ kind: "stringList"; value: string[] }>
  | DeepReadonly<{ kind: "unsupported" }>;

export type PublicFormField =
  | DeepReadonly<{
      key: string;
      type: "string";
      currentValue: Extract<PublicFormValue, { kind: "absent" | "null" | "string" }>;
      compatibility: "compatible";
    }>
  | DeepReadonly<{
      key: string;
      type: "boolean";
      currentValue: Extract<PublicFormValue, { kind: "absent" | "null" | "boolean" }>;
      compatibility: "compatible";
    }>
  | DeepReadonly<{
      key: string;
      type: "string";
      currentValue: Extract<PublicFormValue, { kind: "boolean" | "integer" | "stringList" | "unsupported" }>;
      compatibility: "incompatible";
    }>
  | DeepReadonly<{
      key: string;
      type: "boolean";
      currentValue: Extract<PublicFormValue, { kind: "string" | "integer" | "stringList" | "unsupported" }>;
      compatibility: "incompatible";
    }>;

export type PublicTaskDetail = DeepReadonly<{
  workTask: PublicWorkTask;
  form: PublicTaskForm;
  /** There only beside `form: null`, where completing the task does not simply mean that nothing was asked and nothing is written. */
  emptyCompletion?: PublicEmptyCompletion;
}>;

export type WorkClaimRequest = DeepReadonly<{
  actionId: string;
  expectedGeneration: number;
}>;

export type WorkClaimResult = DeepReadonly<{
  taskId: PublicWorkTaskId;
  claim: { actorId: string; generation: number };
}>;

export type WorkReleaseRequest = DeepReadonly<{
  actionId: string;
  generation: number;
}>;

/** `heldBy` is there only where an operator freed the task, and names whose claim that took away. */
export type WorkReleaseResult = DeepReadonly<{
  taskId: PublicWorkTaskId;
  claimGeneration: number;
  released: true;
  heldBy?: string;
}>;

/** An operator frees the task from the claim that they were shown: that of `heldBy`, with its `generation`. Nobody holds the task then. */
export type WorkFreeRequest = DeepReadonly<{
  taskId: PublicWorkTaskId;
  heldBy: string;
  generation: number;
}>;

export type WorkCompletionRequest =
  | LegacyWorkCompletionRequest
  | WorkCompletionRequestWithoutEntries
  | StructuredWorkCompletionRequestV1;

/**
 * Why the engine refused a completion, where the person who sent it can act on it. It is the platform's own word: the
 * engine's refusal codes are not part of this contract, and a refusal none of these fits carries its outcome alone.
 */
export enum CompletionRefusalReason {
  /** The task is no longer open, and nothing was taken. */
  TaskNotOpen = "taskNotOpen",
  /** A submitted value, or all together, are more than the engine stores. */
  ValueTooLarge = "valueTooLarge",
  /** An output of the task itself or a later step computes from the instance's data a value that the engine cannot compute or store. */
  ResultNotStorable = "resultNotStorable",
  /** With these values the instance would hold or pass on more data at once than the engine takes. */
  TooMuchData = "tooMuchData",
  /** The task leads to a Script that names more text than the engine hands to one, or may name any. */
  TooMuchForScript = "tooMuchForScript",
  /**
   * With these values the instance would run more steps at once than the engine takes, whether or not they ever ended. What
   * counts includes the business key given to each called Process, so there a shorter key can help.
   */
  TooManySteps = "tooManySteps",
  /** After the completion the instance would wait for more Timers at once than the engine keeps. */
  TooManyTimers = "tooManyTimers",
  /** After the completion the instance would wait for a Message that is found by a value of the instance, and that value is missing. */
  KeyMissing = "keyMissing",
  /** The same, and that value is an empty text. */
  KeyEmpty = "keyEmpty",
  /** The same, and that value is no text, as a number is none. */
  KeyNotText = "keyNotText",
  /** The process model expects a value of this task that the completion did not have. */
  EntriesExpected = "entriesExpected",
}

export type WorkCompletionResult =
  | DeepReadonly<{
      state: "committed";
      actionId: string;
      taskId: PublicWorkTaskId;
    }>
  | DeepReadonly<{
      state: "rejected";
      actionId: string;
      taskId: PublicWorkTaskId;
      engineResult:
        | {
            kind: "semantic";
            outcome: "rolledBack" | "rejected" | "semanticFailure" | "unsupported";
            reason?: CompletionRefusalReason;
            /** The variables that `EntriesExpected` is about, never none; there only where the engine could tell them. */
            names?: string[];
          }
        | { kind: "processClosed" }
        /**
         * The instance had no room for the completion at that moment and took nothing: a new action may try again, but
         * `waitsForService`, there only where true, says that it is taken only after a service of the instance answered.
         */
        | { kind: "notTaken"; waitsForService?: true };
    }>
  | DeepReadonly<{
      state: "indeterminate";
      actionId: string;
      taskId: PublicWorkTaskId;
    }>;

export type WorkAuditAction =
  | DeepReadonly<{
      kind: "claim";
      actionId: string;
      outcome: "claimed" | "idempotent" | "conflict";
    }>
  | DeepReadonly<{
      kind: "release";
      actionId: string;
      outcome: "released" | "idempotent" | "conflict";
      /** Whose claim the operator of this event freed the task from, or tried to. Without it the actor gave back their own. */
      heldBy?: string;
    }>
  | DeepReadonly<{
      kind: "completion";
      actionId: string;
      outcome: "reserved" | "committed" | "rejected" | "indeterminate";
    }>;

export type WorkAuditEvent = DeepReadonly<{
  eventId: string;
  actorId: string;
  recordedAt: string;
  hostingProcessInstanceId: string;
  taskId: PublicWorkTaskId;
  action: WorkAuditAction;
}>;

/** One ascending insertion-order page. A cursor resumes exclusively after its last event. */
export type WorkAuditPage = DeepReadonly<{
  events: WorkAuditEvent[];
  nextCursor: string | null;
  marks: HistoryMark<WorkAuditEvent>[];
  completeness: HistoryCompleteness;
}>;

export type WorkAuditRequest = DeepReadonly<{
  actorId?: string;
  taskProcessInstanceId?: string;
  hostingProcessInstanceId?: string;
  actionKind?: "claim" | "release" | "completion";
  order?: AuditOrder;
  /** Names the last event of a page read in the same order, and is refused in the other one. */
  cursor?: string;
  limit?: number;
}>;

export type WorkApiErrorCode =
  | LegacyPublicApiErrorCode
  | typeof PublicApiErrorCode.Forbidden
  | typeof PublicApiErrorCode.FormValidationFailed
  | typeof PublicApiErrorCode.FormValueIncompatible
  | typeof PublicApiErrorCode.WorkSnapshotUnavailable
  | typeof PublicApiErrorCode.OperatorNeeded
  | typeof PublicApiErrorCode.CompletionUnderway
  | typeof PublicApiErrorCode.InstanceDeleted;

/** Exact route-owned error set accepted by Work clients. */
export const WorkApiErrorCodes = [
  PublicApiErrorCode.InvalidRequest,
  PublicApiErrorCode.MethodNotAllowed,
  PublicApiErrorCode.UnsupportedMediaType,
  PublicApiErrorCode.PayloadTooLarge,
  PublicApiErrorCode.NotFound,
  PublicApiErrorCode.InternalFailure,
  PublicApiErrorCode.Conflict,
  PublicApiErrorCode.Forbidden,
  PublicApiErrorCode.FormValidationFailed,
  PublicApiErrorCode.FormValueIncompatible,
  PublicApiErrorCode.WorkSnapshotUnavailable,
  PublicApiErrorCode.OperatorNeeded,
  PublicApiErrorCode.CompletionUnderway,
  PublicApiErrorCode.InstanceDeleted,
] as const satisfies readonly WorkApiErrorCode[];

export type WorkApiErrorResponse =
  | PublicApiErrorResponse<Exclude<WorkApiErrorCode, typeof PublicApiErrorCode.FormValidationFailed>>
  | WorkFormValidationErrorResponse;
