/** A Workflow that reads one page of a scan, as the population ingress does, whose attempts have the time a test gives them. */
import { proxyActivities } from "@temporalio/workflow";

import type { PopulationActivities } from "../../src/population-contract.ts";

export type PageName = "scanPopulation" | "scanSnapshot";

export async function readPage(name: PageName, request: unknown, startToCloseMs: number): Promise<unknown> {
  const activities = proxyActivities<Pick<PopulationActivities, PageName>>({ startToCloseTimeout: startToCloseMs,
    retry: { initialInterval: "1s", backoffCoefficient: 2, maximumInterval: "1m" } });
  return (activities[name] as (request: unknown) => Promise<unknown>)(request);
}
