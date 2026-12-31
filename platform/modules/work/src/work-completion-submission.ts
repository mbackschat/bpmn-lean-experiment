import type {
  CompletionRefusalReason,
  PublicWorkTaskId,
  WorkAuditEvent,
  WorkCompletionResult,
} from "@bpmn-lean/platform-contracts";
import { deliverBesideAction, guardedFailureReport } from "@bpmn-lean/platform-recovery-runtime";
import type { FailureReport } from "@bpmn-lean/platform-recovery-runtime";

import { submissionOwnedMs } from "./work-contracts.js";
import type {
  StoredWorkCompletionAction,
  WorkAuditEventFactory,
  WorkCompletionBinding,
  WorkCompletionOutcomeInput,
  WorkCompletionOutcomeResult,
  WorkCompletionSubmissionResult,
  WorkKeptValue,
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
  /** Sends nothing any more from `sendBeforeEpochMs` on: somebody else may have settled the action by then. */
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
          | WorkKeptValue
          | Readonly<{ kind: "null" }>
          | Readonly<{ kind: "string"; value: string }>
          | Readonly<{ kind: "boolean"; value: boolean }>
          | Readonly<{ kind: "integer"; value: number }>
          | Readonly<{ kind: "stringList"; value: readonly string[] }>;
      }>[];
    }>;
  }>, sendBeforeEpochMs: number): Promise<EngineCompletionResult>;
  /** Asked only whether the task is still open, so every answer but `found` is alike. */
  readWorkDetail(request: Readonly<{
    locator: string;
    hostingProcessInstanceId: string;
    taskId: PublicWorkTaskId;
    inputVariableNames: readonly string[];
  }>): Promise<Readonly<{ status: "found" | "notFound" | "closed" | "unknown" | "unavailable" | "unreadable" }>>;
}>;

type EngineCompletionResult =
  | Readonly<{
      kind: "semantic";
      commandId: string;
      outcome: "committed" | "rolledBack" | "rejected" | "semanticFailure" | "unsupported";
      /** Why it was refused, `null` where no reason of the contract fits. */
      reason?: CompletionRefusalReason | null;
      /** The values that were missing, where the reason is that. */
      names?: readonly string[];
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
  | Readonly<{ kind: "notTaken"; commandId: string; waitsForService?: true }>;

export type WorkCompletionSubmissionOptions = Readonly<{
  repository: WorkCompletionSubmissionRepository;
  gateway: WorkCompletionGateway;
  outbox: Readonly<{ reconcileAll(): Promise<void> }>;
  auditEvents: WorkAuditEventFactory;
  /** Whether an operator released the instance: then nothing is sent to it any more. */
  isReleased?: (processInstanceId: string) => Promise<boolean>;
  /** Told why the engine gave no answer, which the action records only as `indeterminate`. */
  reportFailure: FailureReport;
}>;

export class WorkCompletionIntegrityError extends Error {
  constructor(message: string) {
    super(message);
    this.name = "WorkCompletionIntegrityError";
  }
}

/** Whether `action` waits for an answer of an instance that an operator released, so that it stays as it is and is sent no more. */
export async function awaitsReleased(action: StoredWorkCompletionAction, isReleased: WorkCompletionSubmissionOptions["isReleased"]): Promise<boolean> {
  switch (action.state) {
    case "reserved":
    case "submitting":
    case "indeterminate":
      return await isReleased?.(action.binding.task.hostingProcessInstanceId) ?? false;
    case "committed":
    case "rejected":
      return false;
  }
}

/** Sends one bound completion action to the engine and records what came of it; it never asks who the actor is or what the form says now. */
export class WorkCompletionSubmission {
  readonly #active = new Set<string>();
  readonly #reportFailure: FailureReport;

  constructor(private readonly options: WorkCompletionSubmissionOptions) {
    this.#reportFailure = guardedFailureReport(options.reportFailure);
  }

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
    // Read before the transition, whose own clock then allows at least as long.
    const sendBeforeEpochMs = Date.now() + submissionOwnedMs;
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
        return this.#submit(submission.action, locator, sendBeforeEpochMs);
    }
  }

  /** Advances an action read from the store, at the address its own hosting registration names, unless its instance was released. */
  async advanceRetained(action: StoredWorkCompletionAction): Promise<WorkCompletionResult | null> {
    if (await awaitsReleased(action, this.options.isReleased)) return indeterminateResult(action.binding);
    const { hostingProcessInstanceId } = action.binding.task;
    const registration = await this.options.repository.getProcessRegistration(hostingProcessInstanceId);
    if (registration === null) {
      throw new WorkCompletionIntegrityError("completion action has no exact hosting registration");
    }
    return this.advance(action, registration.locator);
  }

  async #submit(
    { binding, result: lostBefore }: StoredWorkCompletionAction,
    locator: string,
    sendBeforeEpochMs: number,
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
        }, sendBeforeEpochMs);
        outcome = classifyEngineResult(result, binding);
      } catch (error: unknown) {
        this.#reportFailure(error);
        outcome = { kind: "indeterminate" };
      }
      const recorded = await this.options.repository.recordCompletionOutcome(
        await this.#outcomeInput(binding, outcome, lostBefore === null ? null : locator),
      );
      await deliverBesideAction(this.options.outbox, this.#reportFailure);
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

  /** `lostBeforeAt` is the instance's address where an answer to an earlier submission was lost. */
  async #outcomeInput(
    binding: WorkCompletionBinding,
    outcome: WorkCompletionOutcomeInput["outcome"],
    lostBeforeAt: string | null,
  ): Promise<WorkCompletionOutcomeInput> {
    switch (outcome.kind) {
      case "committed":
      case "indeterminate":
        return { binding, outcome, audit: this.#outcomeAudit(binding, outcome.kind) };
      case "semanticRejected":
        if (lostBeforeAt !== null && await this.#taskIsOpen(binding, lostBeforeAt)) {
          return { binding, outcome, audit: this.#outcomeAudit(binding, "rejected") };
        }
        break;
      case "processClosed":
      case "notTaken":
        break;
    }
    return {
      binding,
      outcome,
      audit: {
        nothingTaken: this.#outcomeAudit(binding, "rejected"),
        answerLostBefore: this.#outcomeAudit(binding, "indeterminate"),
      },
    };
  }

  /** A task that is open was never completed, since no commit opens the same occurrence again. */
  async #taskIsOpen({ task }: WorkCompletionBinding, locator: string): Promise<boolean> {
    try {
      const { status } = await this.options.gateway.readWorkDetail({
        locator,
        hostingProcessInstanceId: task.hostingProcessInstanceId,
        taskId: structuredClone(task.taskId),
        inputVariableNames: [],
      });
      return status === "found";
    } catch (error: unknown) {
      this.#reportFailure(error);
      return false;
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
  if ("structuredCompletion" in binding) return binding.structuredCompletion.submittedValues;
  const field = binding.submittedField;
  return field === null ? [] : [{ key: field.key, value: field.value }];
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
          return { kind: "semanticRejected", outcome: result.outcome, ...(result.reason === undefined || result.reason === null ? {} : { reason: result.reason }), ...(result.names === undefined ? {} : { names: result.names }) };
      }
    case "processClosed":
      return result.receipt.processInstanceId === binding.task.hostingProcessInstanceId
        ? { kind: "processClosed" }
        : { kind: "indeterminate" };
    case "processUnknown":
      return { kind: "indeterminate" };
    case "notTaken":
      return { kind: "notTaken", ...(result.waitsForService === undefined ? {} : { waitsForService: true }) };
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
