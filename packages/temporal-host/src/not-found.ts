/**
 * What it means that a call did not find a chain, decided here for every caller that nobody could correct afterwards. The SDK's
 * handle makes one error of every not-found and keeps no detail, so the service's own call is asked then: only the server's typed
 * detail tells an absence, and a proxy that found nothing has none. The server also answers an Update to a chain that closed with a
 * not-found. A chain that it shows open was not looked for where it stands, or went on in another Run since, so the call is
 * repeated.
 */
import { WorkflowNotFoundError, isGrpcServiceError, type Client } from "@temporalio/client";

import { closedForGood } from "./closed-chain.js";
import { saysNotFound } from "./status-detail.js";

/** The last Run of a chain, as the server describes it: the chain's first Run, and whether it closed for good. */
export interface LastRun {
  readonly firstRunId: string;
  readonly closed: boolean;
}

/** Whether `error`, as the service's own call throws it, is the server's word that it holds nothing there. */
export function isServersNotFound(error: unknown): boolean {
  return isGrpcServiceError(error) && saysNotFound(error.metadata.get("grpc-status-details-bin"));
}

/** The last Run of the chain `workflowId`, `null` once the server itself says that it holds none. Every other failure is thrown. */
export async function lastRunOf(client: Client, workflowId: string): Promise<LastRun | null> {
  let info: Awaited<ReturnType<Client["workflowService"]["describeWorkflowExecution"]>>["workflowExecutionInfo"];
  try {
    ({ workflowExecutionInfo: info } = await client.workflowService.describeWorkflowExecution({ namespace: client.options.namespace, execution: { workflowId } }));
  } catch (error) {
    if (isServersNotFound(error)) return null;
    throw error;
  }
  if (info?.status == null || !info.firstRunId) throw new TypeError(`Temporal does not name the status and the first Run of ${workflowId}`);
  return { firstRunId: info.firstRunId, closed: closedForGood[info.status as keyof typeof closedForGood] };
}

/** Whether `error` of a call to the chain `workflowId` is a not-found, and the server holds no such chain. */
export async function isAbsent(client: Client, workflowId: string, error: unknown): Promise<boolean> {
  return error instanceof WorkflowNotFoundError && await lastRunOf(client, workflowId) === null;
}

/** Whether `error` of an Update or a Query of open chains is a not-found, and the chain takes nothing any more: it is absent or closed. */
export async function takesNothing(client: Client, workflowId: string, error: unknown): Promise<boolean> {
  if (!(error instanceof WorkflowNotFoundError)) return false;
  const last = await lastRunOf(client, workflowId);
  return last === null || last.closed;
}
