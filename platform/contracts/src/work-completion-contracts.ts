import type { DeepReadonly } from "@bpmn-lean/contract-types";

import { singleTextBodyByteLimit } from "./engine-value-bounds.js";
import type {
  PublicFormValue,
  PublicWorkTaskId,
  WorkCompletionRequest,
  WorkCompletionRequestWithoutEntries,
} from "./work-tasks.js";

export const structuredWorkCompletionRequestSchemaVersion =
  "bpmn-lean-structured-work-completion/v1" as const;

/** A completion with the one text a person enters, and 64 bytes beside it for the version of its field. */
export const LegacyWorkCompletionRequestBodyByteLimit = singleTextBodyByteLimit + 64;

/** The canonical JSON of everything that one completion writes, in bytes at most. */
export const workCompletionPatchByteLimit = 65_536;

/** Twice what a completion can write, so that entries too long together are told by the form and not by the transport. */
export const StructuredWorkCompletionRequestBodyByteLimit = 2 * workCompletionPatchByteLimit;

/** The exact untagged M3 completion request arm. */
export type LegacyWorkCompletionRequest = DeepReadonly<{
  taskId: PublicWorkTaskId;
  expectedClaimGeneration: number;
  submittedValues: [{
    key: string;
    /** `kept` leaves a stored value that does not fit the field as it is, and null removes it; for one that fits, neither. */
    value: Extract<PublicFormValue, { kind: "string" | "boolean" | "null" }> | { kind: "kept" };
  }];
  shownVersions?: [string];
}>;

/** Product 2-only raw form submission. Product 1 receives only its computed patch. */
export type StructuredWorkCompletionRequestV1 = DeepReadonly<{
  schemaVersion: typeof structuredWorkCompletionRequestSchemaVersion;
  taskId: PublicWorkTaskId;
  expectedClaimGeneration: number;
  resolutionActionId: string;
  fields: Record<string, unknown>;
  /**
   * `PublicStructuredTaskFormV1.valueVersions` of the form the person had before them. Where a field that the action
   * shows has another value by now, nothing is completed (`currentValueChanged`). With them a field may be left out
   * whose stored value stays, also one the action requires. A caller that read no form leaves them out: nothing is
   * compared, and each value it submits is written.
   */
  shownVersions?: string[];
}>;

/** Stands apart from the decoders of these requests, since the first page of Work asks it and needs none of them. */
export function completesWithoutEntries(request: WorkCompletionRequest): request is WorkCompletionRequestWithoutEntries {
  return "submittedValues" in request && request.submittedValues.length === 0;
}
