import type { DeepReadonly } from "@bpmn-lean/contract-types";

import { readOwn, requireExactKeys, requirePositiveSafeInteger } from "./decoder-primitives.js";
import { decodePublicWorkTaskId } from "./work-task-snapshot-decoders.js";
import type { PublicWorkTaskId, WorkCompletionRequest } from "./work-tasks.js";

/** Completes a task that has no form of either kind; the server refuses it for a task with one. */
export type WorkCompletionRequestWithoutEntries = DeepReadonly<{
  taskId: PublicWorkTaskId;
  expectedClaimGeneration: number;
  submittedValues: [];
}>;

export function completesWithoutEntries(request: WorkCompletionRequest): request is WorkCompletionRequestWithoutEntries {
  return "submittedValues" in request && request.submittedValues.length === 0;
}

/** The request without entries that `value` is, `null` where it submits something. */
export function decodeRequestWithoutEntries(value: object): WorkCompletionRequestWithoutEntries | null {
  const submittedValues = readOwn(value, "submittedValues");
  if (!Array.isArray(submittedValues) || submittedValues.length !== 0) return null;
  requireExactKeys(value, "Work completion request", ["expectedClaimGeneration", "submittedValues", "taskId"]);
  return {
    taskId: decodePublicWorkTaskId(readOwn(value, "taskId"), "Work completion request.taskId"),
    expectedClaimGeneration: requirePositiveSafeInteger(readOwn(value, "expectedClaimGeneration"), "Work completion request.expectedClaimGeneration"),
    submittedValues: [],
  };
}
