import type { RegisteredDefinitionVersion } from "@bpmn-lean/platform-engine-gateway";

import type {
  DefinitionDeploymentNumberRepository, DefinitionEngineRegistrationRepository, DefinitionMetadata, DefinitionReference, DefinitionRepository, UnregisteredVersion,
} from "./contracts.js";
import { contentOf, sameContent } from "./engine-numbers.js";

/** The engine that told the versions, by its first Run, and whether Temporal still shows it. */
type NumberingEngine = Readonly<{ firstRunId: string; isShown: () => Promise<boolean> }>;

type Failure = Readonly<{ error: unknown }>;

/** How many deployments the engine is asked for at a time. */
const askedAtOnce = 10;

type EngineDeploymentVersionsOptions = Readonly<{
  repository: DefinitionDeploymentNumberRepository & Pick<DefinitionRepository, "get" | "decisionFiles"> & Pick<DefinitionEngineRegistrationRepository, "engineRegistration">;
  engine: Readonly<{ deployedVersion(deploymentId: number, sendBeforeEpochMs: number): Promise<RegisteredDefinitionVersion | null> }>;
}>;

/**
 * Which stored version the engine holds under a deployment's number. The engine tells it each time before it is used, since a
 * Temporal put back to an older state has the same first Run and gives the numbers it lost out again; what it told is remembered
 * for a page that asks no engine. Another engine has other numbers, so no answer counts before a look after it showed the same one.
 */
export class EngineDeploymentVersions {
  constructor(private readonly options: EngineDeploymentVersionsOptions) {}

  /** The version remembered for a number, which the engine was not asked to confirm. */
  async known(engineRunId: string, deploymentId: number): Promise<DefinitionReference | null> {
    return await this.options.repository.versionOfDeployment(engineRunId, deploymentId);
  }

  async unregistered(processId: string, sourceSha256: string): Promise<UnregisteredVersion | null> {
    return await this.options.repository.unregisteredVersion(processId, sourceSha256);
  }

  /** The versions that the engine told now. A number left out belongs to no registered version here, unless a `failure` says that not every answer came before `sendBeforeEpochMs`. */
  async of({ firstRunId, isShown }: NumberingEngine, deploymentIds: readonly number[], sendBeforeEpochMs: number,
  ): Promise<Readonly<{ versions: ReadonlyMap<number, DefinitionReference>; failure: Failure | null }>> {
    const versions = new Map<number, DefinitionReference>();
    let failure: Failure | null = null;
    try {
      for (let from = 0; from < deploymentIds.length; from += askedAtOnce) {
        if (Date.now() >= sendBeforeEpochMs) throw new Error("the engine was not asked for the version of every deployment in time");
        const asked = deploymentIds.slice(from, from + askedAtOnce);
        const answers = await Promise.allSettled(asked.map(async (deploymentId) => await this.options.engine.deployedVersion(deploymentId, sendBeforeEpochMs)));
        if (!await isShown()) throw new Error("Temporal showed another engine, or none, after the question for the versions of deployments");
        for (const [index, answer] of answers.entries()) {
          if (answer.status === "rejected") {
            failure ??= { error: answer.reason };
            continue;
          }
          const version = await this.#remember(firstRunId, asked[index]!, answer.value);
          if (version !== null) versions.set(asked[index]!, version);
        }
      }
    } catch (error: unknown) {
      failure ??= { error };
    }
    return { versions, failure };
  }

  /** The registered version here that is the one `told`, remembered under its number in the place of another one. */
  async #remember(engineRunId: string, deploymentId: number, told: RegisteredDefinitionVersion | null): Promise<DefinitionMetadata | null> {
    const { repository } = this.options;
    const stored = told === null ? null : await repository.get(told);
    const version = stored !== null && sameContent(contentOf(stored, await repository.decisionFiles(stored)), told!) &&
      (await repository.engineRegistration(stored))?.state === "registered" ? stored : null;
    const remembered = await repository.versionOfDeployment(engineRunId, deploymentId);
    if (remembered?.processId === version?.processId && remembered?.version === version?.version) return version;
    if (version !== null) await repository.recordDeployment(engineRunId, version, deploymentId);
    else await repository.forgetDeployment(engineRunId, remembered!);
    return version;
  }
}
