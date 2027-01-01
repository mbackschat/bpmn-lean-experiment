import type { WorkAuditEvent, WorkCompletionResult } from "@bpmn-lean/platform-contracts";

import type {
  StoredWorkClaimReleaseAction,
  StoredWorkCompletionAction,
  WorkClaimSnapshot,
  WorkClaimTransitionInput,
  WorkCompletionBinding,
  WorkCompletionOutcomeInput,
  WorkReleaseTransitionInput,
  WorkTaskReference,
} from "./work-contracts.js";
import {
  completionResult,
  requireAuditMatches,
  requireNonnegativeSafeInteger,
  requirePositiveSafeInteger,
  requireString,
  sameJson,
} from "./work-repository-values.js";

/**
 * Whether the history already tells the event by the one it holds for the same action and outcome.
 *
 * A refusal changes nothing and binds its action ID to nothing, so the ID can be refused again for another task, person or claim. The
 * history holds one event for each outcome of an ID, and the first refusal stays.
 */
export function isToldBy(held: WorkAuditEvent, event: WorkAuditEvent): boolean {
  return event.action.outcome === "conflict" ||
    held.actorId === event.actorId &&
    held.hostingProcessInstanceId === event.hostingProcessInstanceId &&
    sameJson(held.taskId, event.taskId) &&
    sameJson(held.action, event.action);
}

export function isStoredClaimAction(
  action: StoredWorkClaimReleaseAction,
): action is Extract<StoredWorkClaimReleaseAction, { binding: { kind: "claim" } }> {
  return action.binding.kind === "claim";
}

export function isStoredReleaseAction(
  action: StoredWorkClaimReleaseAction,
): action is Extract<StoredWorkClaimReleaseAction, { binding: { kind: "release" } }> {
  return action.binding.kind === "release";
}

/**
 * Who holds the task whose claim is `stored`. One that names a person is theirs from its beginning, without a claim of their own, as CIB
 * Seven's assignee holds it (CIB-INT-0099), until anything was done with the claim: once it was freed, the name does not come back.
 */
export function claimInForce(stored: WorkClaimSnapshot, namedPerson: string | undefined): WorkClaimSnapshot {
  return namedPerson === undefined || stored.claimGeneration !== 0 || stored.claim !== null ? stored
    : { claimGeneration: 1, claim: { actorId: namedPerson, generation: 1 } };
}

/** Whether the claim is still the one the completion was asked for under. */
export function holdsClaim(
  { claim }: WorkClaimSnapshot,
  binding: Pick<WorkCompletionBinding, "actorId" | "claimGeneration">,
): boolean {
  return claim?.actorId === binding.actorId && claim.generation === binding.claimGeneration;
}

export function validateClaimInput(
  input: WorkClaimTransitionInput,
  task: WorkTaskReference,
): void {
  requireString(input.actionId, "actionId");
  requireString(input.actorId, "actorId");
  requireNonnegativeSafeInteger(input.expectedGeneration, "expectedGeneration");
  requireAuditMatches(input.audit.claimed, { actorId: input.actorId, task, actionId: input.actionId, kind: "claim", outcome: "claimed" });
  requireAuditMatches(input.audit.idempotent, { actorId: input.actorId, task, actionId: input.actionId, kind: "claim", outcome: "idempotent" });
  requireAuditMatches(input.audit.conflict, { actorId: input.actorId, task, actionId: input.actionId, kind: "claim", outcome: "conflict" });
}

export function validateReleaseInput(
  input: WorkReleaseTransitionInput,
  task: WorkTaskReference,
): void {
  requireString(input.actionId, "actionId");
  requireString(input.actorId, "actorId");
  requirePositiveSafeInteger(input.generation, "generation");
  const { actionId, actorId, heldBy } = input;
  if (heldBy !== undefined) requireString(heldBy, "heldBy");
  for (const outcome of ["released", "idempotent", "conflict"] as const) {
    requireAuditMatches(input.audit[outcome], { actorId, task, actionId, kind: "release", outcome, ...(heldBy === undefined ? {} : { heldBy }) });
  }
}

/** What a release action is bound to, as the stored one tells it again. */
export function releaseBinding({ actionId, actorId, generation, heldBy }: WorkReleaseTransitionInput, task: WorkTaskReference) {
  return { actionId, actorId, task, kind: "release" as const, generation, ...(heldBy === undefined ? {} : { heldBy }) };
}

/** Why a release does not change the claim as it is `current`ly, or `null` where it does. */
export function releaseHindrance({ claim }: WorkClaimSnapshot, { actorId, generation, heldBy = actorId }: WorkReleaseTransitionInput): "conflict" | "notFound" | null {
  if (claim === null) return "notFound";
  return claim.actorId === heldBy && claim.generation === generation ? null : "conflict";
}

/** What a release that is carried out stores and answers. */
export function releaseResult({ generation, heldBy }: WorkReleaseTransitionInput, task: WorkTaskReference) {
  return { taskId: task.taskId, claimGeneration: generation + 1, released: true as const, ...(heldBy === undefined ? {} : { heldBy }) };
}

export function requireCompletionAudit(
  event: WorkAuditEvent,
  binding: WorkCompletionBinding,
  outcome: "reserved" | "committed" | "rejected" | "indeterminate",
): void {
  requireAuditMatches(event, {
    actorId: binding.actorId,
    task: binding.task,
    actionId: binding.actionId,
    kind: "completion",
    outcome,
  });
}

/** Checks an outcome's audit before any transaction. */
export function validateCompletionOutcome(input: WorkCompletionOutcomeInput, binding: WorkCompletionBinding): void {
  if ("eventId" in input.audit) {
    const { kind } = input.outcome;
    if (kind === "notTaken" || kind === "processClosed") throw new TypeError(`a completion with ${kind} needs the audit event of either case`);
    requireCompletionAudit(input.audit, binding, completionResult(binding, input.outcome).state);
    return;
  }
  requireCompletionAudit(input.audit.nothingTaken, binding, "rejected");
  requireCompletionAudit(input.audit.answerLostBefore, binding, "indeterminate");
}

/**
 * What an outcome makes of the action as it is stored now. A submission that was refused, was not taken or came after the
 * instance's end proves that nothing was taken only while the action has no result yet: a result there is the mark of an
 * earlier submission whose answer was lost. That one may have committed, for the engine's memory of an input ends one day.
 */
export function settledCompletion(
  input: WorkCompletionOutcomeInput,
  binding: WorkCompletionBinding,
  current: StoredWorkCompletionAction,
): Readonly<{ result: WorkCompletionResult; audit: WorkAuditEvent }> {
  if ("eventId" in input.audit) {
    return { result: completionResult(binding, input.outcome), audit: input.audit };
  }
  switch (current.state) {
    case "committed":
    case "rejected":
      return { result: requireStoredResult(current), audit: input.audit.nothingTaken };
    case "reserved":
    case "submitting":
    case "indeterminate":
      return current.result === null
        ? { result: completionResult(binding, input.outcome), audit: input.audit.nothingTaken }
        : { result: completionResult(binding, { kind: "indeterminate" }), audit: input.audit.answerLostBefore };
  }
}

/**
 * What becomes of one submission's result, since two servers and the recovery worker may have sent the same action at
 * once. The first final result stands: a late loss, refusal or closed instance says only that this submission learned
 * less, for the engine's memory of an input ends one day. Only a commit reported after a recorded refusal contradicts it,
 * and it is a conflict. While the action is `indeterminate`, a submission still on its way may decide it.
 */
export function outcomeDisposition(
  current: StoredWorkCompletionAction,
  result: WorkCompletionResult,
): "record" | "retain" | "conflict" {
  switch (current.state) {
    case "committed":
      return "retain";
    case "rejected":
      return result.state === "committed" ? "conflict" : "retain";
    case "submitting":
      return "record";
    case "indeterminate":
      return result.state === "indeterminate" ? "retain" : "record";
    case "reserved":
      return "conflict";
  }
}

function requireStoredResult(action: StoredWorkCompletionAction): WorkCompletionResult {
  if (action.result === null) throw new TypeError("a settled completion has no result");
  return action.result;
}
