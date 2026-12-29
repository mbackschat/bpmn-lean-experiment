import type {
  FormValidationIssue,
  LegacyWorkCompletionRequest,
  PublicTaskDetail,
  StructuredWorkCompletionRequestV1,
  WorkCompletionRequest,
  WorkCompletionResult,
} from "@bpmn-lean/platform-contracts";
import { completesWithoutEntries, FormValidationIssueCode, structuredWorkCompletionRequestSchemaVersion } from "@bpmn-lean/platform-contracts";

import { refusesSubmission, submitOnce } from "./submission-refusal.ts";
import { changedNeedsMessage, repeatChangedNeedsMessage } from "./work-refusal-without-entries.ts";
import { WorkApiError } from "./work-tasks-api.ts";

export const WorkCompletionViewKind = {
  Idle: "idle",
  Submitting: "submitting",
  TransportFailed: "transportFailed",
  Indeterminate: "indeterminate",
  NotAccepted: "notAccepted",
  ValidationFailed: "validationFailed",
  Rejected: "rejected",
} as const;

export type WorkCompletionView =
  | Readonly<{ kind: typeof WorkCompletionViewKind.Idle }>
  | Readonly<{ kind: typeof WorkCompletionViewKind.Submitting }>
  | Readonly<{ kind: typeof WorkCompletionViewKind.TransportFailed }>
  | Readonly<{ kind: typeof WorkCompletionViewKind.Indeterminate }>
  | Readonly<{
      kind: typeof WorkCompletionViewKind.NotAccepted;
      message: string;
      /** Whether the same form may be submitted again, as a new action. */
      submitAgain: boolean;
    }>
  | Readonly<{
      kind: typeof WorkCompletionViewKind.ValidationFailed;
      issues: readonly FormValidationIssue[];
    }>
  | Readonly<{
      kind: typeof WorkCompletionViewKind.Rejected;
      result: Extract<WorkCompletionResult, { state: "rejected" }>;
      withoutEntries?: true;
    }>;

/** Whether the outcome is still open. The task cannot be left then, so the page must show what resolves it. */
export function isCompletionUnresolved(view: WorkCompletionView): boolean {
  switch (view.kind) {
    case WorkCompletionViewKind.Submitting:
    case WorkCompletionViewKind.TransportFailed:
    case WorkCompletionViewKind.Indeterminate:
      return true;
    case WorkCompletionViewKind.Idle:
    case WorkCompletionViewKind.NotAccepted:
    case WorkCompletionViewKind.ValidationFailed:
    case WorkCompletionViewKind.Rejected:
      return false;
  }
}

export type RetainedCompletionOperation = Readonly<{
  actionId: string;
  request: WorkCompletionRequest;
  submittedBefore: boolean;
  /** Whether an answer said that the server holds the action, so that nobody else may take its place. */
  isHeld: boolean;
}>;

export type WorkCompletionResolution = Readonly<{
  operation: RetainedCompletionOperation | null;
  closeDetail: boolean;
  view: WorkCompletionView;
  /** Whether the released action was sent before without an answer, and so may still complete the task. */
  earlierMayComplete?: true;
}>;

/** Whether the completion ended without success, for whatever reason: the task's shown details may no longer tell it. */
export function outdatesTaskDetail({ operation, closeDetail }: WorkCompletionResolution): boolean {
  return operation === null && !closeDetail;
}

type CompletionApi = Readonly<{
  complete: (
    actionId: string,
    request: WorkCompletionRequest,
  ) => Promise<WorkCompletionResult>;
}>;

export type StructuredCompletionSubmission = Pick<
  StructuredWorkCompletionRequestV1,
  "resolutionActionId" | "fields"
>;

export type WorkCompletionSubmission =
  | LegacyWorkCompletionRequest["submittedValues"][0]["value"]
  | Readonly<{ kind: "none" }>
  | StructuredCompletionSubmission;

/** Mints and freezes one exact completion operation before its first submission. */
export function createRetainedCompletionOperation(
  detail: PublicTaskDetail,
  submission: WorkCompletionSubmission,
  createActionId: () => string,
): RetainedCompletionOperation {
  const claim = detail.workTask.claim;
  if (claim === null) {
    throw new Error("The current actor must claim the task before completion.");
  }
  const actionId = createActionId();
  if (typeof actionId !== "string" || actionId.length === 0) {
    throw new Error("Completion action identity must not be empty.");
  }
  const taskId = Object.freeze({
    processInstanceId: detail.workTask.task.id.processInstanceId,
    elementId: detail.workTask.task.id.elementId,
    activation: detail.workTask.task.id.activation,
  });
  const request = createCompletionRequest(detail, submission, taskId, claim.generation);
  return Object.freeze({ actionId, request, submittedBefore: false, isHeld: false });
}

function createCompletionRequest(
  detail: PublicTaskDetail,
  submission: WorkCompletionSubmission,
  taskId: StructuredWorkCompletionRequestV1["taskId"],
  expectedClaimGeneration: number,
): WorkCompletionRequest {
  const form = detail.form;
  if (isStructuredSubmission(submission)) {
    if (form === null || !("schemaVersion" in form)) {
      throw new Error("A structured completion requires a structured task form.");
    }
    return Object.freeze({
      schemaVersion: structuredWorkCompletionRequestSchemaVersion,
      taskId,
      expectedClaimGeneration,
      resolutionActionId: submission.resolutionActionId,
      fields: Object.freeze(structuredClone(submission.fields)),
      shownVersions: form.valueVersions,
    });
  }
  if (submission.kind === "none") {
    if (form !== null) throw new Error("Only a task without a form is completed without entries.");
    return Object.freeze({
      taskId, expectedClaimGeneration, submittedValues: Object.freeze([] as const),
      ...(detail.emptyCompletion?.kind === "takesOver" ? { shownVersion: detail.emptyCompletion.version } : {}),
    });
  }
  if (form === null || "schemaVersion" in form) {
    throw new Error("A legacy completion requires the legacy task form.");
  }
  const field = form.fields[0];
  const isEntry = submission.kind === "string" || submission.kind === "boolean";
  if (isEntry ? field.type !== submission.kind : field.compatibility === "compatible") {
    throw new Error("The completion value does not match the published field.");
  }
  const submittedValue = Object.freeze({ ...submission });
  const submittedValues = Object.freeze([Object.freeze({
    key: field.key,
    value: submittedValue,
  })]) as LegacyWorkCompletionRequest["submittedValues"];
  return Object.freeze({ taskId, expectedClaimGeneration, submittedValues, shownVersions: form.valueVersions });
}

function isStructuredSubmission(
  submission: WorkCompletionSubmission,
): submission is StructuredCompletionSubmission {
  return "resolutionActionId" in submission;
}

/** Reuses the already-minted identity and immutable request for every retry. */
export function submitRetainedCompletionOperation(
  api: CompletionApi,
  operation: RetainedCompletionOperation,
): Promise<WorkCompletionResult> {
  return submitOnce(operation, () => api.complete(operation.actionId, operation.request));
}

/** Resolves only terminal results; indeterminate keeps the exact operation retryable. */
export function resolveCompletionResult(
  operation: RetainedCompletionOperation,
  result: WorkCompletionResult,
): WorkCompletionResolution {
  switch (result.state) {
    case "committed":
      return {
        operation: null,
        closeDetail: true,
        view: { kind: WorkCompletionViewKind.Idle },
      };
    case "rejected":
      return {
        operation: null,
        closeDetail: false,
        view: {
          kind: WorkCompletionViewKind.Rejected,
          result,
          ...(completesWithoutEntries(operation.request) ? { withoutEntries: true as const } : {}),
        },
      };
    case "indeterminate":
      return {
        operation: Object.freeze({ ...retainForRepeat(operation), isHeld: true }),
        closeDetail: false,
        view: { kind: WorkCompletionViewKind.Indeterminate },
      };
  }
}

/**
 * Releases the operation when its first submission was refused, or a repeat was stopped for a changed value; every other
 * error keeps it retryable.
 *
 * The server compares the values only of an action it does not hold, so when it answered the repeat nothing of the earlier
 * submission was carried out. One that arrives later is compared with the same old versions and stopped as well, unless
 * the value was changed back; one that had been compared before the change, and was not stored yet, is still carried out.
 * Either way the engine completes the task once, so the person may go on, told that the earlier submission can be first.
 */
export function resolveCompletionError(
  operation: RetainedCompletionOperation,
  error: unknown,
): WorkCompletionResolution {
  if (error instanceof WorkApiError && operation.submittedBefore && !operation.isHeld) {
    const view: WorkCompletionView | null = stopsForChanges(error)
      ? { kind: WorkCompletionViewKind.ValidationFailed, issues: error.issues }
      : needsChanged(operation, error)
      ? { kind: WorkCompletionViewKind.NotAccepted, message: repeatChangedNeedsMessage, submitAgain: true }
      : null;
    if (view !== null) return { operation: null, closeDetail: false, view, earlierMayComplete: true };
  }
  if (!(error instanceof WorkApiError) || !refusesSubmission(error, operation.submittedBefore)) {
    return {
      operation: retainForRepeat(operation),
      closeDetail: false,
      view: { kind: WorkCompletionViewKind.TransportFailed },
    };
  }
  return {
    operation: null,
    closeDetail: false,
    view: error.code === "formValidationFailed"
      ? { kind: WorkCompletionViewKind.ValidationFailed, issues: error.issues }
      : needsChanged(operation, error)
      ? { kind: WorkCompletionViewKind.NotAccepted, message: changedNeedsMessage, submitAgain: true }
      : { kind: WorkCompletionViewKind.NotAccepted, message: completionRefusalMessage(error), submitAgain: error.status === 503 || error.status === 413 },
  };
}

/** The server's word for a completion without entries whose task needs or takes over something else than was shown. */
function needsChanged({ request }: RetainedCompletionOperation, { status, code }: WorkApiError): boolean {
  return status === 422 && code === "formValueIncompatible" && completesWithoutEntries(request);
}

function stopsForChanges({ status, code, issues }: WorkApiError): boolean {
  return status === 422 && code === "formValidationFailed" && issues.length > 0 &&
    issues.every((issue) => issue.code === FormValidationIssueCode.CurrentValueChanged);
}

function retainForRepeat(operation: RetainedCompletionOperation): RetainedCompletionOperation {
  return Object.freeze({ ...operation, submittedBefore: true });
}

function completionRefusalMessage(error: WorkApiError): string {
  if (error.code === "listCeilingExceeded") return `Completion was not accepted, and nothing was sent. ${error.message}`;
  switch (error.status) {
    case 404:
    case 409:
      return "Completion was not accepted because the task claim is no longer current.";
    case 413:
      return "Completion was not accepted because all entries together are too long. Nothing was sent: shorten the longest texts and complete the task again.";
    case 422:
      return "Completion was not accepted because the form value is no longer compatible.";
    case 503:
      return "Completion was not accepted because the current tasks cannot be read completely now. Nothing was sent; try again in a moment.";
    default:
      return "Completion was not accepted by the Work API.";
  }
}
