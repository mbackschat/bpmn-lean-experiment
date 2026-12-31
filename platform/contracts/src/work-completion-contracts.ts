import type { DeepReadonly } from "@bpmn-lean/contract-types";

import type {
  PublicFormValue,
  PublicWorkTaskId,
  WorkCompletionRequest,
  WorkCompletionRequestWithoutEntries,
} from "./work-tasks.js";

export const structuredWorkCompletionRequestSchemaVersion =
  "bpmn-lean-structured-work-completion/v1" as const;

/** 4,096 bytes for what a person enters, and 64 beside them for the version of the one field. */
export const LegacyWorkCompletionRequestBodyByteLimit = 4_160;

/** 32,768 bytes for what a person enters, and 1,024 beside them for the versions of 32 fields. */
export const StructuredWorkCompletionRequestBodyByteLimit = 33_792;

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
   * shows has another value by now, nothing is completed (`currentValueChanged`). A caller that read no form leaves
   * them out, and nothing is compared.
   */
  shownVersions?: string[];
}>;

/** Stands apart from the decoders of these requests, since the first page of Work asks it and needs none of them. */
export function completesWithoutEntries(request: WorkCompletionRequest): request is WorkCompletionRequestWithoutEntries {
  return "submittedValues" in request && request.submittedValues.length === 0;
}
