/**
 * A Query of a registered deployment's Workflow, and whether that Workflow can answer one at all. Whoever repeats a Query
 * that is never answered waits without end, and the ingress with it, so the population goes on without such a deployment
 * (`population-lost.ts`).
 */
import { WorkflowNotFoundError, isGrpcServiceError, type Client, type WorkflowHandle } from "@temporalio/client";

import { closedForGood } from "./closed-chain.js";
import { deploymentWorkflowId } from "./population-address.js";

/** The gRPC status of a request the state of what it addresses forbids ([status codes](https://grpc.github.io/grpc/core/md_doc_statuscodes.html)). */
const grpcFailedPrecondition = 9;

/**
 * What the server says of a Run it puts no Query to, by the state it keeps of it: it completed no Workflow Task, or its
 * Workflow Task failed until the third attempt (Server 1.31.2, `service/history/consts/const.go` 115,
 * `service/history/api/queryworkflow/api.go` 115-145). A closed Run keeps that state. The status alone does not tell them,
 * since a namespace active in another cluster has it too; the typed detail does not either, since a state that only is not
 * ready yet carries the same.
 */
const unaskable = ["Workflow execution closed before WorkflowTaskStarted event", "Unable to query workflow due to Workflow Task in failed state."];

function isUnaskable(error: unknown): boolean {
  for (let cause: unknown = error; cause instanceof Error; cause = cause.cause) {
    if (isGrpcServiceError(cause) && cause.code === grpcFailedPrecondition) {
      const said = cause.details || cause.message;
      return unaskable.some((text) => said.includes(text));
    }
  }
  return false;
}

/**
 * What `ask` reads of the deployment `deploymentId`, which registered, so its Workflow was started; `null` once nobody can
 * read it any more: Temporal holds no such Workflow, or it closed for good where the server puts it no Query. A Query that
 * fails otherwise is thrown, to be asked again: no Worker or service answers, or the Worker that took it could not replay
 * the Run, which the server reports as it does a Query that Worker does not know, so another Worker may answer it.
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
      if (error instanceof WorkflowNotFoundError) return null;
      if (!isUnaskable(error)) throw error;
      if (closed) return null;
      const { runId, status } = await deployment.describe();
      if (!closedForGood[status.code]) throw error;
      deployment = client.workflow.getHandle(workflowId, runId);
    }
  }
}
