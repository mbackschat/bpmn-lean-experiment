import type { BpmnDefinitionUserTaskGateway, DefinitionUserTask } from "@bpmn-lean/platform-engine-gateway";

import type { DefinitionReference, DefinitionRepository, ExactArtifactStore } from "./contracts.js";
import { readRetainedDefinitionArtifacts } from "./definition-artifacts.js";

/** How many versions' tasks are held, so that the next reading of a task compiles nothing. */
const heldVersions = 64;

/** What a stored version says of one of its User Tasks. */
export class DefinitionUserTaskService {
  readonly #held = new Map<string, Promise<readonly DefinitionUserTask[]>>();

  constructor(private readonly dependencies: Readonly<{
    repository: Pick<DefinitionRepository, "get" | "decisionFiles">;
    artifacts: ExactArtifactStore;
    host: Pick<BpmnDefinitionUserTaskGateway, "describeUserTasks">;
  }>) {}

  /** `null` for an element that is no User Task of the version; throws where the version is not stored or compiles no longer. */
  async userTask({ processId, version }: DefinitionReference, elementId: string): Promise<DefinitionUserTask | null> {
    const key = JSON.stringify([processId, version]);
    const held = this.#held.get(key) ?? this.#describe({ processId, version });
    this.#held.delete(key);
    this.#held.set(key, held);
    const [oldest] = this.#held.keys();
    if (this.#held.size > heldVersions && oldest !== undefined) this.#held.delete(oldest);
    try {
      return (await held).find((task) => task.elementId === elementId) ?? null;
    } catch (error: unknown) {
      if (this.#held.get(key) === held) this.#held.delete(key);
      throw error;
    }
  }

  async #describe(reference: DefinitionReference): Promise<readonly DefinitionUserTask[]> {
    const { repository, artifacts, host } = this.dependencies;
    const definition = await repository.get(reference);
    if (definition === null) throw new Error("the version of an open task is not stored");
    return await host.describeUserTasks({ ...await readRetainedDefinitionArtifacts(artifacts, repository, definition), definition });
  }
}
