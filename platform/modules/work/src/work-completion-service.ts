import { completesWithoutEntries, FormValidationIssueCode, textFieldRoom, withoutPerson } from "@bpmn-lean/platform-contracts";
import type {
  FormValidationIssue,
  InPersonsTime,
  LegacyWorkCompletionRequest,
  PublicEmptyCompletion,
  PublicFormField,
  PublicWorkTaskId,
  WorkAuditAction,
  WorkAuditEvent,
  WorkCompletionRequest,
  WorkCompletionResult,
} from "@bpmn-lean/platform-contracts";
import type { ActorResolver } from "@bpmn-lean/platform-identity-policy";
import { deliverBesideAction } from "@bpmn-lean/platform-recovery-runtime";

import type {
  WorkCompletionBinding,
  WorkCompletionReservationInput,
  WorkCompletionReservationResult,
  WorkSubmittedField,
  WorkTaskReference,
} from "./work-contracts.js";
import { indeterminateResult, WorkCompletionSubmission } from "./work-completion-submission.js";
import type { WorkCompletionSubmissionOptions } from "./work-completion-submission.js";
import { recoverCompletion } from "./work-completion-recovery.js";
import type { WorkCompletionRecoveryRepository } from "./work-completion-recovery.js";
import type { WorkStructuredTaskReader } from "./work-service.js";
import { holdingOf } from "./work-task-projection.js";
import type {
  ActorVisibleWorkTaskDetail,
  WorkTaskDetailService,
} from "./work-task-detail-service.js";
import {
  changedSinceShown,
  computeStructuredFormCompletion,
  rejected,
  repeatsStructuredCompletion,
} from "./structured-form-computation.js";

export type WorkCompletionServiceResult =
  | Readonly<{ kind: "result"; result: WorkCompletionResult }>
  | Readonly<{ kind: "completionUnderway" | "conflict" | "notFound" | "formValueIncompatible" }>
  | Readonly<{
      kind: "formValidationFailed";
      issues: readonly [FormValidationIssue, ...FormValidationIssue[]];
    }>;

export type WorkCompletionRepository = WorkCompletionRecoveryRepository & Readonly<{
  reserveCompletion(
    input: WorkCompletionReservationInput,
  ): Promise<WorkCompletionReservationResult>;
}>;

export type WorkCompletionServiceOptions = WorkCompletionSubmissionOptions & Readonly<{
  outbox: Readonly<{ reconcileAll(): Promise<void> }>;
  work: WorkStructuredTaskReader;
  details: Pick<WorkTaskDetailService, "findVisibleTaskDetail">;
  actors: ActorResolver;
  repository: WorkCompletionRepository;
  /** Ends the wait of the person who completes a task. Absent where nobody waits. */
  inPersonsTime?: InPersonsTime;
  /** Throws `InstanceDeletedError` where the instance ended and its data was deleted. Nothing is stored for it then, not even that somebody asked again. */
  refuseDeleted?(processInstanceId: string): Promise<void>;
}>;

/** Owns who may complete a task with which values, and binds that durably before the submission takes over. */
export class WorkCompletionService {
  readonly #submission: WorkCompletionSubmission;

  constructor(private readonly options: WorkCompletionServiceOptions) {
    this.#submission = new WorkCompletionSubmission(options);
  }

  /** Advances one retained action for the recovery of a restarted platform, beside the requests this service answers. */
  recoverCompletion(actionId: string): Promise<WorkCompletionResult | null> {
    return recoverCompletion(this.options.repository, this.#submission, actionId);
  }

  async completeTask(
    actionId: string,
    request: WorkCompletionRequest,
  ): Promise<WorkCompletionServiceResult> {
    const actorId = this.options.actors.resolveActor().id;
    const retained = await this.options.repository.getCompletionAction(actionId);
    if (retained !== null) {
      if (retained.binding.actorId !== actorId) return { kind: "notFound" };
      if (!await this.#requestMatches(retained.binding, actionId, request)) {
        return { kind: "conflict" };
      }
      await this.options.refuseDeleted?.(retained.binding.task.hostingProcessInstanceId);
      return await this.#answer(retained.binding, () => this.#submission.advanceRetained(retained));
    }

    const visible = await this.options.details.findVisibleTaskDetail(
      structuredClone(request.taskId),
    );
    if (visible === null) return { kind: "notFound" };
    let binding: WorkCompletionBinding;
    if (isStructuredRequest(request)) {
      const form = visible.detail.form;
      if (form === null || !("schemaVersion" in form)) return { kind: "notFound" };
      const changed = changedSinceShown(form.taskDefinition, form.valueVersions, request);
      if (changed.length > 0) return rejected(changed);
      const computation = computeStructuredFormCompletion(
        form.taskDefinition,
        form.fields,
        request,
        actionId,
      );
      if (computation.kind === "formValidationFailed") return computation;
      binding = {
        actionId,
        actorId,
        task: referenceForVisible(visible),
        claimGeneration: request.expectedClaimGeneration,
        structuredCompletion: {
          catalogIdentity: form.catalogIdentity,
          resolutionActionId: computation.resolutionActionId,
          ...(request.shownVersions === undefined ? {} : { shownVersions: request.shownVersions }),
          submittedKeys: computation.submittedKeys,
          submittedValues: computation.submittedValues,
        },
      };
    } else if (completesWithoutEntries(request)) {
      if (visible.detail.form !== null || !mayCompleteEmpty(visible.detail.emptyCompletion, request.shownVersion)) return { kind: "formValueIncompatible" };
      binding = {
        actionId,
        actorId,
        task: referenceForVisible(visible),
        claimGeneration: request.expectedClaimGeneration,
        submittedField: null,
      };
    } else {
      const form = visible.detail.form;
      if (form === null || "schemaVersion" in form) return { kind: "notFound" };
      const field = form.fields[0];
      if (request.shownVersions !== undefined && request.shownVersions[0] !== form.valueVersions[0]) {
        return rejected([{ code: FormValidationIssueCode.CurrentValueChanged, target: { kind: "field", key: field.key } }]);
      }
      const submittedField = projectSubmittedField(field, request.submittedValues[0]);
      if (submittedField === null) return { kind: "formValueIncompatible" };
      if (submittedField.value.kind === "string" && textFieldRoom(submittedField.value.value) < 0) {
        return rejected([{ code: FormValidationIssueCode.ValueTooLarge, target: { kind: "field", key: field.key } }]);
      }
      binding = {
        actionId,
        actorId,
        task: referenceForVisible(visible),
        claimGeneration: request.expectedClaimGeneration,
        submittedField,
      };
    }
    const { claim } = holdingOf(visible);
    if (claim === null) return { kind: "notFound" };
    if (claim.actorId !== actorId || claim.generation !== request.expectedClaimGeneration) {
      return { kind: "conflict" };
    }
    const reservation = await this.options.repository.reserveCompletion({
      binding,
      namedPerson: visible.task.namedPerson,
      audit: this.#audit(binding.actorId, binding.task, {
        kind: "completion",
        actionId,
        outcome: "reserved",
      }),
    });
    switch (reservation.kind) {
      case "completionUnderway":
        return { kind: "completionUnderway" };
      case "notFound":
        await this.options.refuseDeleted?.(binding.task.hostingProcessInstanceId);
        return { kind: "conflict" };
      case "conflict":
        return { kind: "conflict" };
      case "reserved":
      case "retained":
        return await this.#answer(binding, () => this.#submission.advance(reservation.action, visible.registration.locator));
    }
  }

  /** An action whose claim has passed on is refused like a request that names a claim the actor no longer holds. */
  async #answer(binding: WorkCompletionBinding, submit: () => Promise<WorkCompletionResult | null>): Promise<WorkCompletionServiceResult> {
    const result = await this.#inTime(binding, submit);
    if (result !== null) return { kind: "result", result };
    await this.options.refuseDeleted?.(binding.task.hostingProcessInstanceId);
    return { kind: "conflict" };
  }

  /** What `submit` comes to, or that its end is open once the person must be told something: it is stored, goes on and records its end by itself. */
  async #inTime(binding: WorkCompletionBinding, submit: () => Promise<WorkCompletionResult | null>): Promise<WorkCompletionResult | null> {
    let isTold = false;
    return await (this.options.inPersonsTime ?? withoutPerson)(async () => {
      try {
        return await this.#thenDelivered(submit());
      } catch (error: unknown) {
        if (isTold) this.options.reportFailure(error);
        throw error;
      }
    }, () => {
      isTold = true;
      return indeterminateResult(binding);
    });
  }

  /** What `submission` comes to, after one delivery of all its events: while the history's file is locked, each delivery holds up the whole local server. */
  async #thenDelivered<Result>(submission: Promise<Result>): Promise<Result> {
    try {
      return await submission;
    } finally {
      await deliverBesideAction(this.options.outbox, this.options.reportFailure);
    }
  }

  async #requestMatches(
    binding: WorkCompletionBinding,
    actionId: string,
    request: WorkCompletionRequest,
  ): Promise<boolean> {
    if (
      binding.actionId !== actionId ||
      !sameTaskId(binding.task.taskId, request.taskId) ||
      binding.claimGeneration !== request.expectedClaimGeneration
    ) return false;
    if ("submittedField" in binding) {
      if (isStructuredRequest(request)) return false;
      if (completesWithoutEntries(request) || binding.submittedField === null) {
        return completesWithoutEntries(request) && binding.submittedField === null;
      }
      const submitted = request.submittedValues[0];
      return binding.submittedField.key === submitted.key &&
        sameJson(binding.submittedField.value, submitted.value);
    }
    if (!isStructuredRequest(request) ||
        binding.structuredCompletion.resolutionActionId !== request.resolutionActionId) {
      return false;
    }
    const bound = await this.options.work.readStructuredTask(
      binding.structuredCompletion.catalogIdentity,
      binding.task.taskId.elementId,
    );
    if (bound === null || !sameJson(
      bound.catalogIdentity,
      binding.structuredCompletion.catalogIdentity,
    )) return false;
    return repeatsStructuredCompletion(bound.taskDefinition, binding.structuredCompletion, request);
  }

  #audit(
    actorId: string,
    task: WorkTaskReference,
    action: WorkAuditAction,
  ): WorkAuditEvent {
    return this.options.auditEvents.create({
      actorId,
      hostingProcessInstanceId: task.hostingProcessInstanceId,
      taskId: structuredClone(task.taskId),
      action,
    });
  }
}

/** Where nobody can tell what the completion does, the engine decides. A caller that was shown nothing compares nothing. */
function mayCompleteEmpty(means: PublicEmptyCompletion | undefined, shownVersion: string | undefined): boolean {
  if (means?.kind === "refused" || means?.kind === "missing") return false;
  return shownVersion === undefined || (means?.kind === "takesOver" && means.version === shownVersion);
}

function referenceForVisible(
  visible: ActorVisibleWorkTaskDetail,
): WorkTaskReference {
  return {
    hostingProcessInstanceId: visible.registration.instance.processInstanceId,
    taskId: structuredClone(visible.task.id),
  };
}

function projectSubmittedField(
  field: PublicFormField,
  submitted: LegacyWorkCompletionRequest["submittedValues"][0],
): WorkSubmittedField | null {
  if (submitted.key !== field.key) return null;
  switch (submitted.value.kind) {
    case "string":
      return field.type === "string"
        ? { key: field.key, declaredType: "string", value: submitted.value }
        : null;
    case "boolean":
      return field.type === "boolean"
        ? { key: field.key, declaredType: "boolean", value: submitted.value }
        : null;
    case "null":
    case "kept":
      return field.compatibility === "incompatible"
        ? { key: field.key, declaredType: field.type, value: submitted.value }
        : null;
  }
}

function sameTaskId(left: PublicWorkTaskId, right: PublicWorkTaskId): boolean {
  return left.processInstanceId === right.processInstanceId &&
    left.elementId === right.elementId && left.activation === right.activation;
}

function sameJson(left: unknown, right: unknown): boolean {
  return JSON.stringify(left) === JSON.stringify(right);
}

function isStructuredRequest(
  request: WorkCompletionRequest,
): request is Extract<WorkCompletionRequest, { schemaVersion: unknown }> {
  return "schemaVersion" in request;
}
