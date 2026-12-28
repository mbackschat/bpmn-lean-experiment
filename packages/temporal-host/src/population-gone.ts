/**
 * What a caller is told of a population that nobody created or whose ingress ended
 * ([population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress)). It is thrown and never answered as a
 * refusal, since it says nothing of an earlier sending; the same request may be made again once the population is there.
 */

/** Nobody created the population, its creation did not finish, or Temporal removed its ingress after it had ended. */
export const populationAbsentCode = "host.population.absent";
/** The population's ingress ended, by an operator or by a fault, and nothing begins it again. */
export const populationEndedCode = "host.population.ended";

export class PopulationGoneError extends Error {
  override readonly name = "PopulationGoneError";

  constructor(readonly code: typeof populationAbsentCode | typeof populationEndedCode, readonly population: string) {
    super(code === populationEndedCode ? `the ingress of population ${population} ended (${code})`
      : `there is no population ${population}, which create-population makes once (${code})`);
  }
}
