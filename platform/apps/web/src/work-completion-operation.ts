import type {
  FormValidationIssue,
  LegacyWorkCompletionRequest,
  PublicTaskDetail,
  StructuredWorkCompletionRequestV1,
  WorkCompletionRequest,
  WorkCompletionResult,
} from "@bpmn-lean/platform-contracts";
import {
  charactersToShorten, completesWithoutEntries, FormValidationIssueCode, structuredWorkCompletionRequestSchemaVersion, workCompletionCanonicalJsonByteLength,
  workCompletionPatchByteLimit,
} from "@bpmn-lean/platform-contracts";

import { characters } from "./character-count.ts";
import { NotAdmittedError } from "./page-person.ts";
import { refusesSubmission, submitOnce } from "./submission-refusal.ts";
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
  /** Whether the platform took nothing because of who is signed in, which says nothing of the task: its form goes as it stands, once more. */
  isUntouched?: true;
}>;

/** Whether the completion ended without success, for whatever reason: the task's shown details may no longer tell it. */
export function outdatesTaskDetail({ operation, closeDetail, isUntouched }: WorkCompletionResolution): boolean {
  return operation === null && !closeDetail && isUntouched !== true;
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
  if (error instanceof NotAdmittedError && !operation.submittedBefore) {
    return { operation: null, closeDetail: false, view: { kind: WorkCompletionViewKind.NotAccepted, message: error.message, submitAgain: true }, isUntouched: true };
  }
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
      : { kind: WorkCompletionViewKind.NotAccepted, message: completionRefusalMessage(error, operation.request), submitAgain: error.status === 503 || error.status === 413 || error.code === "completionUnderway" },
  };
}

/** The server found that the task needs or takes over something else than the page showed; the page then reads the task again. */
const compareAgain = "what it asks for or takes over has changed since this page showed it. Compare what the page shows now, then complete it again.";
const changedNeedsMessage = `The task was not completed, and nothing was sent: ${compareAgain}`;
/** Leaves open what becomes of the earlier submission. */
const repeatChangedNeedsMessage = `Your repeated completion was not accepted: ${compareAgain}`;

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

/** By how much the entries of a form pass what one completion writes, which the server no longer reads of a request this long. */
function excessNote(request: WorkCompletionRequest): string {
  if (!("fields" in request)) return "";
  const texts = Object.values(request.fields).filter((value) => typeof value === "string");
  const excess = charactersToShorten(texts, workCompletionCanonicalJsonByteLength(request.fields) - workCompletionPatchByteLimit);
  return excess === 0 ? "" : `, by about ${characters(excess)}`;
}

function completionRefusalMessage(error: WorkApiError, request: WorkCompletionRequest): string {
  if (error.code === "completionUnderway") {
    return "An earlier completion of this task is on its way, and the platform goes on with it by itself, at the latest after its next start at which the engine answers. " +
      `Nothing of this one was sent${completesWithoutEntries(request) ? "" : ", and what you entered is still on this page"}. ` +
      "If the engine takes the earlier one, the task leaves the list. If it refuses it, the task stays and you can complete it again here. Action history under Operations tells how it ended.";
  }
  switch (error.status) {
    case 404:
    case 409:
      return "Completion was not accepted because the task claim is no longer current. The task may be done, or an operator may have freed it." +
        (completesWithoutEntries(request) ? "" : " What you entered is still on this page.");
    case 413:
      return `Completion was not accepted because what you entered is too long altogether${excessNote(request)}. Nothing was sent: shorten your longest texts and complete the task again.`;
    case 422:
      return "Completion was not accepted because the form value is no longer compatible.";
    case 503:
      return `Completion was not accepted because this task cannot be read at the moment. Nothing was sent${completesWithoutEntries(request) ? "" : ", and what you entered is still on this page"}. Once it can be read again, complete it again.`;
    default:
      return "Completion was not accepted by the Work API.";
  }
}
