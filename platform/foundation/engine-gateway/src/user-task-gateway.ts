/** What a stored definition version says of its User Tasks, read from its exact bytes, since no stored row holds it. */
import type { EngineDefinitionUserTask, EngineResourceSelection, EngineSourceOverlaySelection } from "@bpmn-lean/engine-api";
import { UnsupportedTaskReason } from "@bpmn-lean/platform-contracts";

import { unsupportedTaskReason } from "./entry-facts.js";
import type { GatewayContext } from "./gateway-context.js";
import { recompileStoredDefinition, type StoredDefinitionVersion } from "./stored-definition.js";

/** Why nobody can claim a task in Tasks: always, or only where an expression gives the fact as the task opens. */
export type ClaimHindrance = Readonly<{ reason: UnsupportedTaskReason; always: boolean }>;

export type DefinitionUserTask = Pick<EngineDefinitionUserTask, "elementId" | "expectedEntries" | "lostEntries" | "counterFields" | "undeclaredReads"> & Readonly<{
  /** The first reason found, `null` where the definition gives none. */
  claimHindrance: ClaimHindrance | null;
  /** Then only the operations group may claim the task, unless something hinders that too. */
  namesNoGroup: boolean;
  /** Whether it names one person, or has an expression that can, who then holds the task from its beginning. */
  namesPerson: boolean;
}>;

export type DefinitionUserTasksRequest = Readonly<{
  bytes: Uint8Array;
  sourceOverlay: EngineSourceOverlaySelection | null;
  resources: readonly EngineResourceSelection[];
  definition: StoredDefinitionVersion;
}>;

export class BpmnDefinitionUserTaskGateway {
  readonly #context: GatewayContext;

  constructor(context: GatewayContext) {
    this.#context = context;
  }

  /** Throws where the stored version compiles no longer or to something else. */
  async describeUserTasks({ bytes, sourceOverlay, resources, definition }: DefinitionUserTasksRequest): Promise<readonly DefinitionUserTask[]> {
    const resolution = await recompileStoredDefinition(this.#context, bytes, sourceOverlay, resources, definition);
    if (resolution.kind === "integrityFailure") throw new Error(resolution.evidence);
    return resolution.compilation.userTasks.map(definitionUserTask);
  }
}

export function definitionUserTask({ elementId, expectedEntries, lostEntries, counterFields, undeclaredReads, written, computed }: EngineDefinitionUserTask): DefinitionUserTask {
  return {
    elementId, expectedEntries, lostEntries, counterFields, undeclaredReads, claimHindrance: claimHindrance(written, computed),
    namesNoGroup: written.candidateGroups.length === 0 && !computed.includes("candidateGroups"),
    namesPerson: written.assignee !== null || computed.includes("assignee"),
  };
}

function claimHindrance(written: EngineDefinitionUserTask["written"], computed: EngineDefinitionUserTask["computed"]): ClaimHindrance | null {
  const always = unsupportedTaskReason({
    kind: "userTask", name: null, dueDate: null, followUpDate: null, priority: null, inputs: [], ...written,
    // Nobody knows yet which groups an expression gives, so it stands for one that can be presented.
    candidateGroups: computed.includes("candidateGroups") ? ["computed"] : written.candidateGroups,
  });
  if (always !== null) return { reason: always, always: true };
  if (computed.includes("candidateUsers")) return { reason: UnsupportedTaskReason.CandidateUsers, always: false };
  return computed.includes("formKey") ? { reason: UnsupportedTaskReason.FormKey, always: false } : null;
}
