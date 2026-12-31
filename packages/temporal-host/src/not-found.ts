/**
 * What it means that a call did not find a chain, decided here for every caller that nobody could correct afterwards. The SDK's
 * handle makes one error of every not-found and keeps no detail, so the service's own call is asked then: only the server's typed
 * detail tells an absence, and a proxy that found nothing has none. The server also answers an Update to a chain that closed with a
 * not-found. A chain that it shows open was not looked for where it stands, or went on in another Run since, so the call is
 * repeated. Schedules are asked for alike.
 */
import { ScheduleNotFoundError, WorkflowNotFoundError, type Client } from "@temporalio/client";

import { closedForGood } from "./closed-chain.js";
import { isServersNotFound } from "./status-detail.js";

/** The last Run of a chain, as the server describes it, the chain's first Run, and whether it closed for good. */
export interface LastRun {
  readonly runId: string;
  readonly firstRunId: string;
  readonly closed: boolean;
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
  if (info?.status == null || !info.firstRunId || !info.execution?.runId) throw new TypeError(`Temporal does not name the status, the last Run and the first Run of ${workflowId}`);
  return { runId: info.execution.runId, firstRunId: info.firstRunId, closed: closedForGood[info.status as keyof typeof closedForGood] };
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

/** Whether `error` of a call to the Schedule `scheduleId` is a not-found, and the server holds no such Schedule. */
export async function isScheduleAbsent(client: Client, scheduleId: string, error: unknown): Promise<boolean> {
  if (!(error instanceof ScheduleNotFoundError)) return false;
  try {
    await client.workflowService.describeSchedule({ namespace: client.options.namespace, scheduleId });
  } catch (still) {
    if (isServersNotFound(still)) return true;
    throw still;
  }
  return false;
}
