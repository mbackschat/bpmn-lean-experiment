/** A population on a real server, for the hosted tests. */
import { PopulationClient, type HostConfig } from "@bpmn-lean/temporal-host/client";
import { createPopulation } from "@bpmn-lean/temporal-host/testing";

/** The client of `population`, once that was created on `taskQueue`. */
export async function createdPopulation(client: ConstructorParameters<typeof PopulationClient>[0], taskQueue: string, population: string,
  config: HostConfig, limits: Parameters<typeof createPopulation>[4] = {}): Promise<PopulationClient> {
  await createPopulation(client, taskQueue, population, config, limits);
  return new PopulationClient(client, population, config);
}
