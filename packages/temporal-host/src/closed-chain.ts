/**
 * What a chain that closed had committed. A Query tells it, as the last Run's handlers replay it, unless that Run closed
 * before it completed a Workflow Task, as one terminated right after a Continue-As-New: such a Run answers no Query, for
 * good (Server 1.31.2, `service/history/api/queryworkflow/api.go` 115-119), and whoever repeats the Query waits without
 * end. That Run took nothing, so what it was handed is all the chain holds, and its first Event keeps that for as long as
 * Temporal retains the Run. The Run before it would answer the same by a Query, but only through a Worker, and Temporal
 * may remove it earlier, since the retention period of each Run begins as it closes.
 */
import { isGrpcServiceError, type Client, type QueryRejectedError } from "@temporalio/client";

import type { RunProcessArgs } from "./host-contract.js";
import { runHistoryEvents, workflowInput, type RunHistoryEvent } from "./run-history.js";

/** `temporal.api.enums.v1.WorkflowExecutionStatus`, whose names the SDK's client does not export. */
type ChainStatus = QueryRejectedError["status"];

/**
 * Whether a chain of each status never runs again; one this SDK does not know has no entry and is no such evidence. A
 * successor's Run or a resumed one still takes what its predecessor was sent.
 */
export const closedForGood: Readonly<Record<ChainStatus, boolean>> = {
  0: false, // UNSPECIFIED
  1: false, // RUNNING
  2: true, // COMPLETED
  3: true, // FAILED
  4: true, // CANCELED
  5: true, // TERMINATED
  6: false, // CONTINUED_AS_NEW
  7: true, // TIMED_OUT
  8: false, // PAUSED
};

/** gRPC's FAILED_PRECONDITION ([status codes](https://grpc.github.io/grpc/core/md_doc_statuscodes.html)). */
const grpcFailedPrecondition = 9;

/** Whether the server refused a Query for the state of its Run; the client wraps the service's failure as a cause of its own. */
function refusedForItsRun(error: unknown): boolean {
  for (let cause: unknown = error; cause instanceof Error; cause = cause.cause) {
    if (isGrpcServiceError(cause) && cause.code === grpcFailedPrecondition) return true;
  }
  return false;
}

/**
 * What `ask` reads of the chain `workflowId` by a Query, or `handed` finds in the argument of its last Run when that Run
 * closed before it completed a Workflow Task. The server refuses other Queries with the same code, as those of a Run whose
 * Workflow Task keeps failing, so the Run's own history decides; any other Run's refusal is thrown.
 */
export async function committedBy<T>(client: Client, workflowId: string, ask: () => Promise<T>, handed: (args: RunProcessArgs) => T): Promise<T> {
  try {
    return await ask();
  } catch (error) {
    if (!refusedForItsRun(error)) throw error;
    const args = await handedToUntaskedRun(client, workflowId);
    if (args === null) throw error;
    return handed(args);
  }
}

/** The argument of the chain's last Run when it closed for good before it completed a Workflow Task, else `null`. */
async function handedToUntaskedRun(client: Client, workflowId: string): Promise<RunProcessArgs | null> {
  // One Run is judged and read: a Reset may give the chain another meanwhile, whose argument says nothing of what it took.
  const { runId, status } = await client.workflow.getHandle(workflowId).describe();
  if (!closedForGood[status.code]) return null;
  let started: RunHistoryEvent | undefined;
  for await (const event of runHistoryEvents(client, workflowId, runId)) {
    if (event.workflowTaskCompletedEventAttributes != null) return null;
    started ??= event;
  }
  const args = await workflowInput<RunProcessArgs>(client, workflowId, started);
  if (args === undefined) throw new TypeError(`the Run ${runId} of ${workflowId} holds no argument`);
  return args;
}
