import type { BpmnDefinitionUserTaskGateway, DefinitionUserTask } from "@bpmn-lean/platform-engine-gateway";
import { guardedFailureReport } from "@bpmn-lean/platform-recovery-runtime";
import type { FailureReport } from "@bpmn-lean/platform-recovery-runtime";

import type { DefinitionReference, DefinitionRepository, ExactArtifactStore } from "./contracts.js";
import { readRetainedDefinitionArtifacts } from "./definition-artifacts.js";

/** How many versions' tasks are held, so that the next reading of a task compiles nothing. */
const heldVersions = 64;

/** How long a version that does not compile is not tried again; what is stored of it never changes, but the engine's release may. */
const failureHeldMs = 10 * 60_000;

type Reading = { readonly tasks: Promise<readonly DefinitionUserTask[] | null>; until: number };

/** What a stored version says of one of its User Tasks. */
export class DefinitionUserTaskService {
  readonly #held = new Map<string, Reading>();
  readonly #report: (error: unknown) => void;

  constructor(private readonly dependencies: Readonly<{
    repository: Pick<DefinitionRepository, "get" | "decisionFiles">;
    artifacts: ExactArtifactStore;
    host: Pick<BpmnDefinitionUserTaskGateway, "describeUserTasks">;
    reportFailure: FailureReport;
    nowMs?: () => number;
  }>) {
    this.#report = guardedFailureReport(dependencies.reportFailure);
  }

  /** `null` where nobody can tell: the version cannot be read, compiles no longer or has no such User Task. A failure is reported once for each trial. */
  async userTask({ processId, version }: DefinitionReference, elementId: string): Promise<DefinitionUserTask | null> {
    const key = JSON.stringify([processId, version]);
    const held = this.#held.get(key);
    const reading = held !== undefined && this.#now() < held.until ? held : this.#read({ processId, version });
    this.#held.delete(key);
    this.#held.set(key, reading);
    const [oldest] = this.#held.keys();
    if (this.#held.size > heldVersions && oldest !== undefined) this.#held.delete(oldest);
    return (await reading.tasks)?.find((task) => task.elementId === elementId) ?? null;
  }

  #now(): number {
    return (this.dependencies.nowMs ?? Date.now)();
  }

  #read(reference: DefinitionReference): Reading {
    const { repository, artifacts, host } = this.dependencies;
    const describe = async (): Promise<readonly DefinitionUserTask[] | null> => {
      let heldFor = 0;
      try {
        const definition = await repository.get(reference);
        if (definition === null) throw new Error("the version of an open task is not stored");
        const stored = await readRetainedDefinitionArtifacts(artifacts, repository, definition);
        heldFor = failureHeldMs;
        return await host.describeUserTasks({ ...stored, definition });
      } catch (error: unknown) {
        reading.until = this.#now() + heldFor;
        this.#report(error);
        return null;
      }
    };
    const reading: Reading = { tasks: Promise.resolve().then(describe), until: Infinity };
    return reading;
  }
}
