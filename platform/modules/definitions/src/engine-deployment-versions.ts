import { publicationDefinition } from "@bpmn-lean/platform-contracts";
import type { PublicationDefinitionIdentity } from "@bpmn-lean/platform-contracts";

import type { DefinitionDeploymentNumberRepository, DefinitionReference } from "./contracts.js";

/** How many versions the engine is asked for at a time. */
const askedAtOnce = 10;

type EngineDeploymentVersionsOptions = Readonly<{
  repository: DefinitionDeploymentNumberRepository;
  engine: Readonly<{ deploymentNumber(definition: PublicationDefinitionIdentity, sendBeforeEpochMs: number): Promise<number | null> }>;
}>;

/**
 * Which stored version the engine holds under a deployment's number. The engine numbers its deployments itself and never changes
 * one, so each version is asked for once, when a number turns up that belongs to none.
 */
export class EngineDeploymentVersions {
  constructor(private readonly options: EngineDeploymentVersionsOptions) {}

  async known(deploymentId: number): Promise<DefinitionReference | null> {
    return await this.options.repository.versionOfDeployment(deploymentId);
  }

  /** A number left out belongs to no stored version. It is thrown where the engine did not tell all numbers before `sendBeforeEpochMs`; those it told are kept. */
  async of(deploymentIds: readonly number[], sendBeforeEpochMs: number): Promise<ReadonlyMap<number, DefinitionReference>> {
    const found = new Map<number, DefinitionReference>();
    const search = async (): Promise<boolean> => {
      for (const deploymentId of deploymentIds) {
        const version = found.has(deploymentId) ? null : await this.known(deploymentId);
        if (version !== null) found.set(deploymentId, version);
      }
      return deploymentIds.every((deploymentId) => found.has(deploymentId));
    };
    if (await search()) return found;
    const { repository, engine } = this.options;
    const lacking = await repository.listWithoutDeployment();
    for (let from = 0; from < lacking.length; from += askedAtOnce) {
      if (Date.now() >= sendBeforeEpochMs) throw new Error("the engine was not asked for the number of every definition version in time");
      await Promise.all(lacking.slice(from, from + askedAtOnce).map(async (definition) => {
        const deploymentId = await engine.deploymentNumber(publicationDefinition(definition), sendBeforeEpochMs);
        if (deploymentId !== null) await repository.recordDeployment(definition, deploymentId);
      }));
      if (await search()) return found;
    }
    return found;
  }
}
