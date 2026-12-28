import type { DeepReadonly } from "@bpmn-lean/contract-types";

import type { ProcessStop } from "./execution-publications.js";
import type { PublicationIdentity } from "./publication-identity.js";

export type FlowNodeOccurrencePublicationRequest = DeepReadonly<{
  afterRevision: number;
  limit?: number;
}>;

export type FlowNodeOccurrencePublicationDecodeContext = DeepReadonly<
  PublicationIdentity & FlowNodeOccurrencePublicationRequest
>;

export const FlowNodeOccurrenceTerminalKind = {
  Completed: "completed",
  Cancelled: "cancelled",
} as const;

export type FlowNodeOccurrenceTerminalKind =
  typeof FlowNodeOccurrenceTerminalKind[keyof typeof FlowNodeOccurrenceTerminalKind];

/** Whether an occurrence is the element itself or the body of a Multi-Instance Activity, which number apart. */
export const FlowNodeOccurrenceRole = {
  Element: "element",
  MultiInstanceBody: "multiInstanceBody",
} as const;

export type FlowNodeOccurrenceRole = typeof FlowNodeOccurrenceRole[keyof typeof FlowNodeOccurrenceRole];

/**
 * The kernel's identity of one flow-node occurrence (`Kernel.Run.keyJson`): `activation` counts the element's
 * activations under `role` in its process instance, so the key never repeats within the instance.
 */
export type FlowNodeOccurrenceKey = DeepReadonly<{
  processInstanceId: string;
  elementId: string;
  activation: number;
  role: FlowNodeOccurrenceRole;
}>;

/**
 * An occurrence began: its key, its parent's key and its element's BPMN source type; the kernel's scope ordinal is not
 * published. `parent` is the occurrence that owned the nearest enclosing scope (a Sub-Process, a Multi-Instance body, an
 * Activity) when this one began, in the same process instance; null at its process instance's root, a called instance's
 * included, so the activity-instance tree is read off the published facts and never constructed.
 */
export type FlowNodeOccurrenceStart = DeepReadonly<{
  occurrence: FlowNodeOccurrenceKey;
  parent: FlowNodeOccurrenceKey | null;
  sourceType: string;
}>;

/**
 * The definition a Call bound for a called process instance, as the engine names it: the process key, the namespace of
 * the Definitions that declare it, its deployment's version, version tag and ordinal, its tenant and its source digest.
 */
export type CalledProcessDefinition = DeepReadonly<{
  key: string;
  namespace: string | null;
  version: number | null;
  versionTag: string | null;
  deployment: number | null;
  tenant: string | null;
  sourceSha256: string | null;
}>;

/**
 * A process instance began. The root instance's record names neither a definition (it runs the page's own definition)
 * nor a caller; a called instance's names the definition its Call bound and the Call occurrence that called it.
 */
export type ProcessInstanceRecord = DeepReadonly<{
  processInstanceId: string;
  definition: CalledProcessDefinition | null;
  businessKey: string | null;
  caller: FlowNodeOccurrenceKey | null;
}>;

export type FlowNodeOccurrenceEnd = DeepReadonly<{
  occurrence: FlowNodeOccurrenceKey;
  terminal: FlowNodeOccurrenceTerminalKind;
}>;

/**
 * A firing an interruption of the same evaluation overtook: its Event occurred, and its work was cancelled before it
 * began, so `occurrence` never starts (BPMN 2.0.2 §13.4.4 orders no simultaneous triggers).
 */
export type DroppedFiring = DeepReadonly<{
  occurrence: FlowNodeOccurrenceKey;
  interruptedBy: FlowNodeOccurrenceKey;
}>;

/**
 * The occurrences one micro-step began and ended, those it leaves in BPMN's Ready state (`ready`, absent when none):
 * begun, their InputSet unavailable, so no work is offered (PD2), and those it moves from Ready to Active (`activated`,
 * absent when none) because a write made their InputSet available (BPMN 2.0.2 §10.4.2), the process instances it
 * began (`instances`, absent when none), and the firings it dropped (`dropped`, absent when none). A started occurrence not ended is Active unless it was made Ready and not yet
 * activated; a Ready one otherwise ends only by removal, as cancelled. `revision` positions the transition in the
 * publication.
 */
export type FlowNodeOccurrenceTransition = DeepReadonly<{
  revision: number;
  started: FlowNodeOccurrenceStart[];
  ended: FlowNodeOccurrenceEnd[];
  ready?: FlowNodeOccurrenceKey[];
  activated?: FlowNodeOccurrenceKey[];
  instances?: ProcessInstanceRecord[];
  dropped?: DroppedFiring[];
}>;

/**
 * The occurrence facts of one committed input, over the same revisions as its execution batch; `transitions` is
 * empty when the input began and ended no occurrence.
 */
export type FlowNodeOccurrenceBatch = DeepReadonly<{
  commandId: string;
  fromRevision: number;
  throughRevision: number;
  transitions: FlowNodeOccurrenceTransition[];
}>;

export type FlowNodeOccurrencePage = DeepReadonly<
  PublicationIdentity & {
    requestedAfterRevision: number;
    pageThroughRevision: number;
    headRevision: number;
    batches: FlowNodeOccurrenceBatch[];
  }
>;

export const FlowNodeOccurrencePublicationResultKind = {
  Available: "available",
  NotFound: "notFound",
  Unavailable: "unavailable",
  Gap: "gap",
  IntegrityFailure: "integrityFailure",
} as const;

/** As `ExecutionPublicationResult`. */
export type FlowNodeOccurrencePublicationResult = DeepReadonly<
  | {
      kind: typeof FlowNodeOccurrencePublicationResultKind.Available;
      page: FlowNodeOccurrencePage;
    }
  | { kind: typeof FlowNodeOccurrencePublicationResultKind.NotFound }
  | { kind: typeof FlowNodeOccurrencePublicationResultKind.Unavailable; stopped?: typeof ProcessStop.EndedOutsideEngine; paused?: true }
  | { kind: typeof FlowNodeOccurrencePublicationResultKind.Gap; retainedAfterRevision: number; early: boolean }
  | { kind: typeof FlowNodeOccurrencePublicationResultKind.IntegrityFailure }
>;
