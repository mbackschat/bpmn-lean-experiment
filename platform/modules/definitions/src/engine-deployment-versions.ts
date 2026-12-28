import { publicationDefinition } from "@bpmn-lean/platform-contracts";
import type { PublicationDefinitionIdentity } from "@bpmn-lean/platform-contracts";

import type { DefinitionDeploymentNumberRepository, DefinitionReference } from "./contracts.js";

/** The engine that told the numbers, by its first Run, and whether Temporal still shows it. */
type NumberingEngine = Readonly<{ firstRunId: string; isShown: () => Promise<boolean> }>;

/** How many versions the engine is asked for at a time. */
const askedAtOnce = 10;

type EngineDeploymentVersionsOptions = Readonly<{
  repository: DefinitionDeploymentNumberRepository;
  engine: Readonly<{ deploymentNumber(definition: PublicationDefinitionIdentity, sendBeforeEpochMs: number): Promise<number | null> }>;
}>;

/**
 * Which stored version the engine holds under a deployment's number. The engine numbers its deployments itself and never changes
 * one, so each version is asked for once, when a number turns up that belongs to none. Another engine has other numbers, so none is
 * kept before a look after the answers showed the same one.
 */
export class EngineDeploymentVersions {
  constructor(private readonly options: EngineDeploymentVersionsOptions) {}

  async known(engineRunId: string, deploymentId: number): Promise<DefinitionReference | null> {
    return await this.options.repository.versionOfDeployment(engineRunId, deploymentId);
  }

  /** A number left out belongs to no stored version. It is thrown where the engine did not tell all numbers before `sendBeforeEpochMs`; those it told are kept. */
  async of({ firstRunId, isShown }: NumberingEngine, deploymentIds: readonly number[], sendBeforeEpochMs: number): Promise<ReadonlyMap<number, DefinitionReference>> {
    const found = new Map<number, DefinitionReference>();
    const search = async (): Promise<boolean> => {
      for (const deploymentId of deploymentIds) {
        const version = found.has(deploymentId) ? null : await this.known(firstRunId, deploymentId);
        if (version !== null) found.set(deploymentId, version);
      }
      return deploymentIds.every((deploymentId) => found.has(deploymentId));
    };
    if (await search()) return found;
    const { repository, engine } = this.options;
    const lacking = await repository.listWithoutDeployment(firstRunId);
    let silent: PromiseRejectedResult | undefined;
    for (let from = 0; from < lacking.length; from += askedAtOnce) {
      if (Date.now() >= sendBeforeEpochMs) throw new Error("the engine was not asked for the number of every definition version in time");
      const answers = await Promise.allSettled(lacking.slice(from, from + askedAtOnce).map(async (definition) =>
        ({ definition, deploymentId: await engine.deploymentNumber(publicationDefinition(definition), sendBeforeEpochMs) })));
      if (!await isShown()) throw new Error("Temporal showed another engine, or none, after the question for the numbers of definition versions");
      for (const answer of answers) {
        if (answer.status === "rejected") silent ??= answer;
        else if (answer.value.deploymentId !== null) await repository.recordDeployment(firstRunId, answer.value.definition, answer.value.deploymentId);
      }
      if (await search()) return found;
    }
    if (silent !== undefined) throw silent.reason;
    return found;
  }
}
