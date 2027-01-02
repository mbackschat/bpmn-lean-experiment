/**
 * The creation of a population, the only thing that starts an ingress, and what Temporal says of one
 * ([population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress)).
 *
 * A start alone makes a closed ingress. A Signal to exactly the Run that was started opens it, so an ingress started twice,
 * once without the knowledge of the other, is never taken for the first. Temporal keeps both without a Worker.
 */
import { WorkflowExecutionAlreadyStartedError, type Client } from "@temporalio/client";

import { ingressTaskTimeout } from "./capacity.js";
import { engineConfig, type HostConfig } from "./host-contract.js";
import { isAbsent } from "./not-found.js";
import { populationIngressWorkflowId } from "./population-address.js";
import { populationIngressWorkflowType, type PopulationIngressArgs } from "./population-contract.js";
import { PopulationGoneError, populationAbsentCode, populationEndedCode } from "./population-gone.js";
import { openPopulationSignal } from "./protocol.js";

type Ingress = (args: PopulationIngressArgs) => Promise<void>;

/** What a test lowers of an ingress (`PopulationIngressArgs`). */
export type IngressLimits = Partial<Pick<PopulationIngressArgs, "rolloverEvents" | "continuationBytes" | "historyBytes">>;

/** The statuses a Workflow execution keeps for good. */
const closedStatuses: ReadonlySet<string> = new Set(["COMPLETED", "FAILED", "CANCELLED", "TERMINATED", "TIMED_OUT"]);

/** The current Run of the population's ingress, and whether it is the chain's first; it asks no Worker. */
async function currentRun(client: Client, population: string): Promise<{ readonly runId: string; readonly first: boolean }> {
  const workflowId = populationIngressWorkflowId(population);
  const found = await client.workflow.getHandle(workflowId).describe().catch(async (error: unknown): Promise<never> => {
    throw await isAbsent(client, workflowId, error) ? new PopulationGoneError(populationAbsentCode, population) : error;
  });
  if (closedStatuses.has(found.status.name)) throw new PopulationGoneError(populationEndedCode, population);
  return { runId: found.runId, first: found.raw.workflowExecutionInfo?.firstRunId === found.runId };
}

/** Throws `PopulationGoneError` unless the population's ingress runs, opened or not. */
export async function requireIngress(client: Client, population: string): Promise<void> {
  await currentRun(client, population);
}

/**
 * Creates `population`, whose ingress starts its chains under `config`, or finishes a creation that did not come to its
 * end. A population that is there keeps what it has, its configuration included, and one that ended is not begun again
 * (`PopulationGoneError`). It does not ask whether an earlier population of the name left instances behind.
 */
export async function createPopulation(client: Client, taskQueue: string, population: string, config: HostConfig, limits: IngressLimits = {}): Promise<void> {
  const open = (runId: string) => client.workflow.getHandle(populationIngressWorkflowId(population), runId).signal(openPopulationSignal);
  try {
    const { firstExecutionRunId } = await client.workflow.start<Ingress>(populationIngressWorkflowType, {
      workflowId: populationIngressWorkflowId(population),
      taskQueue,
      workflowIdReusePolicy: "REJECT_DUPLICATE",
      workflowTaskTimeout: ingressTaskTimeout,
      args: [{ population, config, rolloverEvents: null, continuationBytes: null, historyBytes: null, ...limits, carried: null }],
    });
    return await open(firstExecutionRunId);
  } catch (error) {
    if (!(error instanceof WorkflowExecutionAlreadyStartedError)) throw error;
  }
  const { runId, first } = await currentRun(client, population);
  // Only an open ingress continues as new.
  if (first) await open(runId);
}

/** Creates the one population of an engine deployment, which its Task Queue names. */
export function createEnginePopulation(client: Client, taskQueue: string): Promise<void> {
  return createPopulation(client, taskQueue, taskQueue, engineConfig);
}
