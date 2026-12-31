/** Names two states of the engine's population that only an operator ends, where the engine itself only throws or refuses. */
import { NotTakenError, PopulationGoneError, PopulationStandsError, enginePopulationStandsCode, engineShardLostCode, type EngineHost } from "@bpmn-lean/engine-api";
import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";

type Population = EngineHost["population"];

/** The codes with which a population that stands refuses a request. */
const standing: ReadonlySet<string> = new Set([enginePopulationStandsCode, engineShardLostCode]);

/** Whether a request was not taken for a reason that only whoever runs the platform ends, however long one waits. */
export function needsOperator(code: string): boolean {
  return standing.has(code);
}

/**
 * `population`, whose errors say so when it was never created, ended or stands; every other failure stays as it is. A
 * request it does not take while it stands stays a refusal for the moment, which nobody logs, so `reportFailure` is told.
 */
export function diagnosedPopulation(population: Population, reportFailure: (error: unknown) => void): Population {
  const diagnosed = async <T>(call: () => Promise<T>): Promise<T> => {
    try {
      return await call();
    } catch (error) {
      if (error instanceof PopulationGoneError) throw new DiagnosedFailure(FailureDiagnosis.EnginePopulationGone, { cause: error });
      const stands = (): DiagnosedFailure => new DiagnosedFailure(FailureDiagnosis.EnginePopulationStands, { cause: error });
      if (error instanceof PopulationStandsError) throw stands();
      if (error instanceof NotTakenError && standing.has(error.code)) reportFailure(stands());
      throw error;
    }
  };
  return {
    population: population.population,
    registerDeployment: (request) => diagnosed(() => population.registerDeployment(request)),
    deployment: (deploymentRequestId) => diagnosed(() => population.deployment(deploymentRequestId)),
    deployments: () => diagnosed(() => population.deployments()),
    registered: (deploymentId) => diagnosed(() => population.registered(deploymentId)),
    registeredVersions: (deploymentId) => diagnosed(() => population.registeredVersions(deploymentId)),
    newestVersions: (keys) => diagnosed(() => population.newestVersions(keys)),
    deploymentIds: () => diagnosed(() => population.deploymentIds()),
    labelled: (deploymentId) => diagnosed(() => population.labelled(deploymentId)),
    command: (kind, command) => diagnosed(() => population.command(kind, command)),
    result: (commandId) => diagnosed(() => population.result(commandId)),
    standing: () => diagnosed(() => population.standing()),
    sighting: () => population.sighting(),
    backlog: () => diagnosed(() => population.backlog()),
  };
}
