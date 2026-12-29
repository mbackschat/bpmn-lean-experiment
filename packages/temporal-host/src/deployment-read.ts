/**
 * A Query of a registered deployment's Workflow, and whether that Workflow can answer one at all. Whoever repeats a Query
 * that is never answered waits without end, and the ingress with it, so the population goes on without such a deployment
 * (`population-lost.ts`).
 */
import type { Client, WorkflowHandle } from "@temporalio/client";

import { closedForGood, isUnaskable } from "./closed-chain.js";
import { isAbsent } from "./not-found.js";
import { deploymentWorkflowId } from "./population-address.js";

/**
 * What `ask` reads of the deployment `deploymentId`, which registered, so its Workflow was started; `null` once nobody can
 * read it any more: the server says that it holds no such Workflow (`isAbsent`), or it closed for good where the server
 * puts it no Query. A Query that fails otherwise is thrown, to be asked again: no Worker or service answers, or the Worker
 * that took it could not replay the Run, which the server reports as it does a Query that Worker does not know, so another Worker may answer it.
 */
export async function askDeployment<T>(client: Client, population: string, deploymentId: number,
  ask: (deployment: WorkflowHandle) => Promise<T>): Promise<{ readonly answer: T } | null> {
  const workflowId = deploymentWorkflowId(population, deploymentId);
  let deployment = client.workflow.getHandle(workflowId);
  // One that closed only after its Query failed may have completed a Workflow Task between the two, so it is asked once
  // more, by its Run: what is known closed is that Run alone, and another's failure would tell nothing of it.
  for (let closed = false; ; closed = true) {
    try {
      return { answer: await ask(deployment) };
    } catch (error) {
      if (await isAbsent(client, workflowId, error)) return null;
      if (!isUnaskable(error)) throw error;
      if (closed) return null;
      const { runId, status } = await deployment.describe();
      if (!closedForGood[status.code]) throw error;
      deployment = client.workflow.getHandle(workflowId, runId);
    }
  }
}
