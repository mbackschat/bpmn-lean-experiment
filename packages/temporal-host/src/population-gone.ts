/**
 * What a caller is told of a population that nobody created, whose ingress ended, or whose ingress stands with the caller's
 * command ([population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress)). It is thrown and never
 * answered as a refusal: the first two say nothing of an earlier sending, and the last command was taken. The same request
 * may be made again.
 */

/** Nobody created the population, its creation did not finish, or Temporal removed its ingress after it had ended. */
export const populationAbsentCode = "host.population.absent";
/** The population's ingress ended, by an operator or by a fault, and nothing begins it again. */
export const populationEndedCode = "host.population.ended";

export class PopulationGoneError extends Error {
  override readonly name = "PopulationGoneError";

  constructor(readonly code: typeof populationAbsentCode | typeof populationEndedCode, readonly population: string) {
    super(code === populationEndedCode ? `the ingress of population ${population} ended (${code})`
      : `there is no population ${population}, which create-population makes once, before the first version is registered (${code})`);
  }
}

/**
 * The ingress took the command and stands (`actionFailedCode`, `shardLostCode`, or `receiverUnansweredCode` for a step that
 * waits too long for a Workflow, `standsAfterMs`): it settles the command, once, when it goes on, which may
 * take until an operator acted, so nobody waits for the answer meanwhile.
 */
export class PopulationStandsError extends Error {
  override readonly name = "PopulationStandsError";

  constructor(readonly code: string, readonly population: string) {
    super(`the ingress of population ${population} stands and settles the command once it goes on (${code})`);
  }
}
