import type {
  PublicWorkTaskId,
  WorkAuditEvent,
  WorkCompletionResult,
} from "@bpmn-lean/platform-contracts";

import type {
  StoredWorkCompletionAction,
  WorkAuditEventFactory,
  WorkCompletionBinding,
  WorkCompletionOutcome,
  WorkCompletionOutcomeInput,
  WorkCompletionOutcomeResult,
  WorkCompletionSubmissionResult,
  WorkProcessRegistration,
} from "./work-contracts.js";

export type WorkCompletionSubmissionRepository = Readonly<{
  getProcessRegistration(processInstanceId: string): Promise<WorkProcessRegistration | null>;
  beginCompletionSubmission(
    actionId: string,
    binding: WorkCompletionBinding,
  ): Promise<WorkCompletionSubmissionResult>;
  resumeCompletionSubmission(
    actionId: string,
    binding: WorkCompletionBinding,
  ): Promise<WorkCompletionSubmissionResult>;
  recordCompletionOutcome(
    input: WorkCompletionOutcomeInput,
  ): Promise<WorkCompletionOutcomeResult>;
}>;

export type WorkCompletionGateway = Readonly<{
  completeWork(request: Readonly<{
    locator: string;
    hostingProcessInstanceId: string;
    stimulus: Readonly<{
      kind: "completeUserTaskInstance";
      commandId: string;
      taskId: PublicWorkTaskId;
      submittedValues: readonly Readonly<{
        name: string;
        value:
          | Readonly<{ kind: "null" }>
          | Readonly<{ kind: "string"; value: string }>
          | Readonly<{ kind: "boolean"; value: boolean }>
          | Readonly<{ kind: "integer"; value: number }>
          | Readonly<{ kind: "stringList"; value: readonly string[] }>;
      }>[];
    }>;
  }>): Promise<EngineCompletionResult>;
}>;

type EngineCompletionResult =
  | Readonly<{
      kind: "semantic";
      commandId: string;
      outcome: "committed" | "rolledBack" | "rejected" | "semanticFailure" | "unsupported";
    }>
  | Readonly<{
      kind: "processClosed";
      commandId: string;
      receipt: Readonly<{ processInstanceId: string }>;
    }>
  | Readonly<{
      kind: "processUnknown";
      commandId: string;
      processInstanceId: string;
    }>
  | Readonly<{ kind: "notTaken"; commandId: string }>;

export type WorkCompletionSubmissionOptions = Readonly<{
  repository: WorkCompletionSubmissionRepository;
  gateway: WorkCompletionGateway;
  outbox: Readonly<{ reconcileAll(): Promise<void> }>;
  auditEvents: WorkAuditEventFactory;
}>;

export class WorkCompletionIntegrityError extends Error {
  constructor(message: string) {
    super(message);
    this.name = "WorkCompletionIntegrityError";
  }
}

/** Sends one bound completion action to the engine and records what came of it; it never asks who the actor is or what the form says now. */
export class WorkCompletionSubmission {
  readonly #active = new Set<string>();

  constructor(private readonly options: WorkCompletionSubmissionOptions) {}

  /**
   * Takes an action one submission further, or answers `null` for one that was never sent and whose claim has passed on.
   * A submission this process already has on its way is not sent a second time.
   */
  async advance(
    action: StoredWorkCompletionAction,
    locator: string,
  ): Promise<WorkCompletionResult | null> {
    const { repository } = this.options;
    const { actionId } = action.binding;
    let submission: WorkCompletionSubmissionResult;
    switch (action.state) {
      case "committed":
      case "rejected":
        return requireCompletionResult(action);
      case "submitting":
        if (this.#active.has(actionId)) return indeterminateResult(action.binding);
        submission = await repository.resumeCompletionSubmission(actionId, action.binding);
        break;
      case "reserved":
      case "indeterminate":
        submission = await repository.beginCompletionSubmission(actionId, action.binding);
        break;
    }
    switch (submission.kind) {
      case "conflict":
        throw new WorkCompletionIntegrityError("completion action changed before submission");
      case "claimLost":
        return null;
      case "retained":
        return retainedSubmissionResult(submission.action);
      case "acquired":
        return this.#submit(submission.action.binding, locator);
    }
  }

  /** Advances an action read from the store, at the address its own hosting registration names. */
  async advanceRetained(action: StoredWorkCompletionAction): Promise<WorkCompletionResult | null> {
    const { hostingProcessInstanceId } = action.binding.task;
    const registration = await this.options.repository.getProcessRegistration(hostingProcessInstanceId);
    if (registration === null) {
      throw new WorkCompletionIntegrityError("completion action has no exact hosting registration");
    }
    return this.advance(action, registration.locator);
  }

  async #submit(
    binding: WorkCompletionBinding,
    locator: string,
  ): Promise<WorkCompletionResult> {
    try {
      this.#active.add(binding.actionId);
      let outcome: WorkCompletionOutcomeInput["outcome"];
      try {
        const result = await this.options.gateway.completeWork({
          locator,
          hostingProcessInstanceId: binding.task.hostingProcessInstanceId,
          stimulus: {
            kind: "completeUserTaskInstance",
            commandId: binding.actionId,
            taskId: binding.task.taskId,
            submittedValues: submittedValuesFor(binding).map(({ key, value }) => ({
              name: key,
              value,
            })),
          },
        });
        outcome = classifyEngineResult(result, binding);
      } catch {
        outcome = { kind: "indeterminate" };
      }
      const recorded = await this.options.repository.recordCompletionOutcome(
        outcome.kind === "notTaken"
          ? {
              binding,
              outcome,
              audit: {
                nothingTaken: this.#outcomeAudit(binding, "rejected"),
                answerLostBefore: this.#outcomeAudit(binding, "indeterminate"),
              },
            }
          : { binding, outcome, audit: this.#outcomeAudit(binding, auditOutcomeFor(outcome)) },
      );
      await this.options.outbox.reconcileAll();
      switch (recorded.kind) {
        case "conflict":
          throw new WorkCompletionIntegrityError("completion outcome conflicted with retained action");
        case "recorded":
        case "retained":
          return requireCompletionResult(recorded.action);
      }
    } finally {
      this.#active.delete(binding.actionId);
    }
  }

  #outcomeAudit(
    binding: WorkCompletionBinding,
    outcome: "committed" | "rejected" | "indeterminate",
  ): WorkAuditEvent {
    return this.options.auditEvents.create({
      actorId: binding.actorId,
      hostingProcessInstanceId: binding.task.hostingProcessInstanceId,
      taskId: structuredClone(binding.task.taskId),
      action: { kind: "completion", actionId: binding.actionId, outcome },
    });
  }
}

function submittedValuesFor(binding: WorkCompletionBinding) {
  return "submittedField" in binding
    ? [{ key: binding.submittedField.key, value: binding.submittedField.value }]
    : binding.structuredCompletion.submittedValues;
}

function retainedSubmissionResult(action: StoredWorkCompletionAction): WorkCompletionResult {
  switch (action.state) {
    case "committed":
    case "rejected":
      return requireCompletionResult(action);
    case "reserved":
    case "submitting":
    case "indeterminate":
      return indeterminateResult(action.binding);
  }
}

function classifyEngineResult(
  result: EngineCompletionResult,
  binding: WorkCompletionBinding,
): WorkCompletionOutcomeInput["outcome"] {
  if (result.commandId !== binding.actionId) return { kind: "indeterminate" };
  switch (result.kind) {
    case "semantic":
      switch (result.outcome) {
        case "committed":
          return { kind: "committed" };
        case "rolledBack":
        case "rejected":
        case "semanticFailure":
        case "unsupported":
          return { kind: "semanticRejected", outcome: result.outcome };
      }
    case "processClosed":
      return result.receipt.processInstanceId === binding.task.hostingProcessInstanceId
        ? { kind: "processClosed" }
        : { kind: "indeterminate" };
    case "processUnknown":
      return { kind: "indeterminate" };
    case "notTaken":
      return { kind: "notTaken" };
  }
}

function auditOutcomeFor(
  outcome: WorkCompletionOutcome,
): "committed" | "rejected" | "indeterminate" {
  switch (outcome.kind) {
    case "committed":
      return "committed";
    case "semanticRejected":
    case "processClosed":
      return "rejected";
    case "indeterminate":
      return "indeterminate";
  }
}

function requireCompletionResult(action: StoredWorkCompletionAction): WorkCompletionResult {
  if (action.result === null) {
    throw new WorkCompletionIntegrityError("retained completion state has no result");
  }
  return structuredClone(action.result);
}

function indeterminateResult(binding: WorkCompletionBinding): WorkCompletionResult {
  return {
    state: "indeterminate",
    actionId: binding.actionId,
    taskId: structuredClone(binding.task.taskId),
  };
}
