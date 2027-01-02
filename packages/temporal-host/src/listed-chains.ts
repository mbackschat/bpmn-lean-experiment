/**
 * The process chains of an engine as the server lists them, for a caller that lost its own record of them. The list is the
 * server's visibility store: it is written after the Workflow, mostly within seconds, so a caller looks again at what began
 * shortly before. It takes no Worker.
 */
import { isGrpcServiceError, type Client } from "@temporalio/client";

import { workflowType } from "./host-contract.js";
import type { JsonValue } from "./port.js";
import { ListRefusedError, changeMark, listedChainsAtOnce, type ListedChain, type ListedChains } from "./process-port.js";
import { decodedPayload } from "./run-history.js";
import { onTaskQueue } from "./task-queue-query.js";

/** gRPC's RESOURCE_EXHAUSTED ([status codes](https://grpc.github.io/grpc/core/md_doc_statuscodes.html)). */
const grpcResourceExhausted = 8;

/**
 * One page of the chains on `taskQueue` whose last Run began at `sinceMs` or later, from the first on with `null`, ended ones
 * included for as long as the server keeps them, or without them where `running` is given. A page may be empty and not the last.
 */
export async function listChains(client: Client, taskQueue: string, sinceMs: number | null, page: string | null, running: boolean): Promise<ListedChains> {
  return await pageOf(client, taskQueue, page, running ? 'ExecutionStatus = "Running"' : 'ExecutionStatus != "ContinuedAsNew"',
    ...sinceMs === null ? [] : [`StartTime >= "${new Date(sinceMs).toISOString()}"`]);
}

/**
 * One page of the chains on `taskQueue` that the server closed at `sinceMs` or later. For the server a running one closes at the end of the year 9999
 * (`getCoalesceCloseTimeExpr`, Server 1.31.2), so only the upper edge leaves those out. To ask for what does not run instead had it read all that do:
 * 116 to 288 ms for each page beside 450,000 (hosted, PostgreSQL 18.4, 2027-01-01).
 */
export async function listEndedChains(client: Client, taskQueue: string, sinceMs: number, page: string | null): Promise<ListedChains> {
  return await pageOf(client, taskQueue, page, 'ExecutionStatus != "ContinuedAsNew"', `CloseTime BETWEEN "${new Date(sinceMs).toISOString()}" AND "9000-01-01T00:00:00Z"`);
}

async function pageOf(client: Client, taskQueue: string, page: string | null, ...conditions: readonly string[]): Promise<ListedChains> {
  const { namespace } = client.options;
  const query = onTaskQueue(taskQueue, `WorkflowType = "${workflowType}"`, ...conditions);
  const { executions, nextPageToken } = await client.workflowService.listWorkflowExecutions({
    namespace, query, pageSize: listedChainsAtOnce, nextPageToken: page === null ? null : Buffer.from(page, "base64"),
  }).catch((error: unknown): never => { throw isRefused(error) ? new ListRefusedError(error) : error; });
  const own = (executions ?? []).filter((listed) => listed.taskQueue === taskQueue);
  const chains = await Promise.all(own.map(async ({ execution, startTime, memo: listed }): Promise<ListedChain> => {
    const { workflowId, runId } = execution ?? {};
    if (!workflowId || !runId || startTime?.seconds == null) throw new TypeError("the server lists a Workflow without its IDs or start");
    const memo = await decodedMemo(client, workflowId, listed?.fields ?? {});
    return {
      workflowId, startedMs: startTime.seconds.toNumber() * 1_000 + Math.floor((startTime.nanos ?? 0) / 1_000_000),
      memo, mark: changeMark(runId, memo),
    };
  }));
  return { chains, next: nextPageToken == null || nextPageToken.length === 0 ? null : Buffer.from(nextPageToken).toString("base64") };
}

/**
 * Whether the server had no room: it takes 10 questions to its list a second for each Namespace and frontend unless
 * `frontend.namespaceRPS.visibility` says otherwise, those for Schedules and counts among them (Server 1.31.0, `constants.go`, `quotas.go`).
 */
function isRefused(error: unknown): boolean {
  for (let cause = error; cause instanceof Error; cause = cause.cause) if (isGrpcServiceError(cause)) return cause.code === grpcResourceExhausted;
  return false;
}

type Fields = Readonly<Record<string, Parameters<typeof decodedPayload>[2]>>;

async function decodedMemo(client: Client, workflowId: string, fields: Fields): Promise<ListedChain["memo"]> {
  const context = { type: "workflow", namespace: client.options.namespace, workflowId } as const;
  try {
    const members = await Promise.all(Object.entries(fields).map(async ([name, payload]) => [name, await decodedPayload<JsonValue>(client, context, payload)] as const));
    return members.length === 0 ? null : Object.fromEntries(members);
  } catch {
    return null;
  }
}
