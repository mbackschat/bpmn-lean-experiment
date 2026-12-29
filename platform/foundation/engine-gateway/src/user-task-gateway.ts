/** What a stored definition version says of its User Tasks, read from its exact bytes, since no stored row holds it. */
import type { EngineDefinitionUserTask, EngineResourceSelection, EngineSourceOverlaySelection } from "@bpmn-lean/engine-api";

import type { GatewayContext } from "./gateway-context.js";
import { recompileStoredDefinition, type StoredDefinitionVersion } from "./stored-definition.js";

export type DefinitionUserTask = EngineDefinitionUserTask;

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
    return resolution.compilation.userTasks;
  }
}
