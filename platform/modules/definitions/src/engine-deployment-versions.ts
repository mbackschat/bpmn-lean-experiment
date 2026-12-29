import { publicationDefinition } from "@bpmn-lean/platform-contracts";
import type { PublicationDefinitionIdentity } from "@bpmn-lean/platform-contracts";

import type { DefinitionDeploymentNumberRepository, DefinitionMetadata, DefinitionReference, UnregisteredVersion } from "./contracts.js";

/** The engine that told the numbers, by its first Run, and whether Temporal still shows it. */
type NumberingEngine = Readonly<{ firstRunId: string; isShown: () => Promise<boolean> }>;

type Failure = Readonly<{ error: unknown }>;

/** How many versions the engine is asked for at a time. */
const askedAtOnce = 10;

/** How long a version is not asked for again after the engine held none under its identity. */
const unheldForMs = 600_000;

type EngineDeploymentVersionsOptions = Readonly<{
  repository: DefinitionDeploymentNumberRepository;
  engine: Readonly<{ deploymentNumber(definition: PublicationDefinitionIdentity, sendBeforeEpochMs: number): Promise<number | null> }>;
}>;

/**
 * Which stored version the engine holds under a deployment's number. A version is looked for among all once, and remembered. The
 * engine confirms it each time before it is used, since a Temporal put back to an older state has the same first Run and gives the
 * numbers it lost out again. Another engine has other numbers, so no answer counts before a look after it showed the same one.
 */
export class EngineDeploymentVersions {
  /** Until when a version is not asked for again. */
  readonly #unheld = new Map<string, number>();

  constructor(private readonly options: EngineDeploymentVersionsOptions) {}

  /** The version remembered for a number, which the engine was not asked to confirm. */
  async known(engineRunId: string, deploymentId: number): Promise<DefinitionReference | null> {
    return await this.options.repository.versionOfDeployment(engineRunId, deploymentId);
  }

  async unregistered(processId: string, sourceSha256: string): Promise<UnregisteredVersion | null> {
    return await this.options.repository.unregisteredVersion(processId, sourceSha256);
  }

  /** The versions that the engine confirmed now. A number left out belongs to no stored version, unless a `failure` says that not every answer came before `sendBeforeEpochMs`. */
  async of({ firstRunId, isShown }: NumberingEngine, deploymentIds: readonly number[], sendBeforeEpochMs: number,
  ): Promise<Readonly<{ versions: ReadonlyMap<number, DefinitionReference>; failure: Failure | null }>> {
    const { repository, engine } = this.options;
    const versions = new Map<number, DefinitionReference>();
    const complete = (): boolean => deploymentIds.every((deploymentId) => versions.has(deploymentId));
    let failure: Failure | null = null;
    const ask = async (definitions: readonly DefinitionMetadata[], remembered: ReadonlyMap<DefinitionMetadata, number>): Promise<void> => {
      for (let from = 0; from < definitions.length && !complete(); from += askedAtOnce) {
        if (Date.now() >= sendBeforeEpochMs) throw new Error("the engine was not asked for the number of every definition version in time");
        const answers = await Promise.allSettled(definitions.slice(from, from + askedAtOnce).map(async (definition) =>
          ({ definition, deploymentId: await engine.deploymentNumber(publicationDefinition(definition), sendBeforeEpochMs) })));
        if (!await isShown()) throw new Error("Temporal showed another engine, or none, after the question for the numbers of definition versions");
        for (const answer of answers) {
          if (answer.status === "rejected") {
            failure ??= { error: answer.reason };
            continue;
          }
          const { definition, deploymentId } = answer.value;
          if (deploymentId === null) {
            this.#unheld.set(unheldKey(firstRunId, definition), Date.now() + unheldForMs);
            if (remembered.has(definition)) await repository.forgetDeployment(firstRunId, definition);
            continue;
          }
          if (remembered.get(definition) !== deploymentId) await repository.recordDeployment(firstRunId, definition, deploymentId);
          if (deploymentIds.includes(deploymentId)) versions.set(deploymentId, definition);
        }
      }
    };
    try {
      const remembered = new Map<DefinitionMetadata, number>();
      for (const deploymentId of deploymentIds) {
        const definition = await repository.versionOfDeployment(firstRunId, deploymentId);
        if (definition !== null) remembered.set(definition, deploymentId);
      }
      await ask([...remembered.keys()], remembered);
      if (!complete()) {
        const lacking = await repository.listWithoutDeployment(firstRunId);
        await ask(lacking.filter((definition) => (this.#unheld.get(unheldKey(firstRunId, definition)) ?? 0) <= Date.now()), new Map());
      }
    } catch (error: unknown) {
      failure ??= { error };
    }
    return { versions, failure: complete() ? null : failure };
  }
}

function unheldKey(engineRunId: string, { processId, version }: DefinitionReference): string {
  return JSON.stringify([engineRunId, version, processId]);
}
