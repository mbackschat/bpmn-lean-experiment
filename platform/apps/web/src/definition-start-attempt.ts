import { ProcessInstanceStartStatus } from "@bpmn-lean/platform-contracts";
import type {
  DefinitionVersionStartCommand,
  DeployedDefinitionVersion,
  ProcessInstanceStartResult,
} from "@bpmn-lean/platform-contracts";

import type { DefinitionApiClient } from "./definitions-api.ts";
import { adviseUnlessRefused } from "./submission-refusal.ts";

export const repeatStartHere =
  "The instance may start all the same. Start again here with the same values: that gives the same instance and no second one. With other values, or after the page was reloaded, a start is a new instance, so look under Operations first.";

/**
 * The starts of one page. A start keeps its identity until the server answers with its instance, so sending the same values
 * again repeats it; other values are another start. One that was rejected stored nothing, and its identity serves on.
 */
export class DefinitionStartAttempt {
  readonly #createStartId: () => string;
  #open: Readonly<{ values: string; startId: string }> | null = null;

  constructor(createStartId: () => string = () => globalThis.crypto.randomUUID()) {
    this.#createStartId = createStartId;
  }

  async start(
    api: Pick<DefinitionApiClient, "start">,
    definition: DeployedDefinitionVersion,
    command: DefinitionVersionStartCommand,
  ): Promise<ProcessInstanceStartResult> {
    const values = JSON.stringify([definition.processId, definition.version, command]);
    const held = this.#open?.values === values ? this.#open : null;
    const open = held ?? { values, startId: this.#createStartId() };
    this.#open = open;
    const result = await adviseUnlessRefused(repeatStartHere, held !== null, api.start(definition, open.startId, command));
    if (result.status === ProcessInstanceStartStatus.Started) this.#open = null;
    return result;
  }
}
