/**
 * The creation of an engine deployment's population by whoever sets the deployment up (`evaluation-worker.ts`): what
 * `createEnginePopulation` leaves open, whether the name is free and whether the Namespace answers yet.
 */
import { NamespaceNotFoundError, WorkflowNotFoundError, isGrpcServiceError, type Client } from "@temporalio/client";

import { isScheduleAbsent } from "./not-found.js";
import { timerFiringWorkflowType } from "./population-contract.js";
import { createEnginePopulation, requireIngress } from "./population-creation.js";
import { PopulationGoneError, populationAbsentCode } from "./population-gone.js";
import { isAskedExactly, onTaskQueue } from "./task-queue-query.js";

/** How long either function goes on: far more than a healthy server takes, and little for the operator who waits. */
const setupMs = 60_000;

/** The pause before a new Namespace is asked again. */
const againMs = 1_000;

/** gRPC's NOT_FOUND ([status codes](https://grpc.github.io/grpc/core/md_doc_statuscodes.html)). */
const grpcNotFound = 5;

/**
 * Creates the population of the engine deployment `taskQueue`, once it is known that no earlier one of the name left
 * anything behind: its instances and records would be taken for the new one's. Where the ingress is there already, its
 * creation is only brought to its end, and the name is not asked about: only a late copy of a creation's start could have
 * begun that ingress beside what an earlier one left, and the check would refuse to finish a creation that broke off.
 */
export function setUpEnginePopulation(client: Client, taskQueue: string): Promise<void> {
  return client.withDeadline(Date.now() + setupMs, async () => {
    try {
      await requireIngress(client, taskQueue);
    } catch (error) {
      if (!isAbsent(error)) throw error;
      await requireFreeName(client, taskQueue).catch(async (taken: unknown) => {
        // Another program may have begun the ingress since, whose Workflow is then the one found.
        await requireIngress(client, taskQueue).catch((still: unknown): never => { throw isAbsent(still) ? taken : still; });
      });
    }
    await createEnginePopulation(client, taskQueue);
  });
}

const isAbsent = (error: unknown): boolean => error instanceof PopulationGoneError && error.code === populationAbsentCode;

/** `createEnginePopulation` on a Namespace registered just before, which the server's parts may learn of one after the other. */
export async function setUpFreshEnginePopulation(client: Client, taskQueue: string): Promise<void> {
  const until = Date.now() + setupMs;
  for (;;) {
    try {
      return await client.withDeadline(until, () => createEnginePopulation(client, taskQueue));
    } catch (error) {
      if (!notFound(error) || Date.now() + againMs >= until) throw error;
    }
    await new Promise((resolve) => setTimeout(resolve, againMs));
  }
}

function notFound(error: unknown): boolean {
  if (error instanceof NamespaceNotFoundError || error instanceof WorkflowNotFoundError) return true;
  for (let cause = error; cause instanceof Error; cause = cause.cause) {
    if (isGrpcServiceError(cause) && cause.code === grpcNotFound) return true;
  }
  return false;
}

/** Refuses a Task Queue on which Temporal knows a Workflow, open or closed, or for which a Schedule of the engine starts one. */
async function requireFreeName(client: Client, taskQueue: string): Promise<void> {
  if (await holdsWorkflow(client, taskQueue)) throw inUse(taskQueue, "Temporal holds Workflows on it");
  for await (const { scheduleId, action } of client.schedule.list()) {
    if (action?.workflowType !== timerFiringWorkflowType) continue;
    // Only the description names the queue; a Schedule deleted since it was listed starts nothing.
    const described = await client.schedule.getHandle(scheduleId).describe().catch(async (error: unknown) => {
      if (await isScheduleAbsent(client, scheduleId, error)) return null;
      throw error;
    });
    if (described?.action.taskQueue === taskQueue) throw inUse(taskQueue, `Schedule ${scheduleId} starts a Workflow on it`);
  }
}

/** Whether Temporal lists a Workflow on `taskQueue`; a count would hold those of other names that the question cannot leave out. */
async function holdsWorkflow(client: Client, taskQueue: string): Promise<boolean> {
  const question = { namespace: client.options.namespace, query: onTaskQueue(taskQueue), pageSize: isAskedExactly(taskQueue) ? 1 : null };
  for (let nextPageToken: Uint8Array | null | undefined; ;) {
    const page = await client.workflowService.listWorkflowExecutions({ ...question, nextPageToken: nextPageToken ?? null });
    if ((page.executions ?? []).some((listed) => listed.taskQueue === taskQueue)) return true;
    nextPageToken = page.nextPageToken;
    if (nextPageToken == null || nextPageToken.length === 0) return false;
  }
}

const inUse = (taskQueue: string, what: string): Error =>
  new Error(`Task Queue ${taskQueue} is not free for a new population: ${what}; choose another, or end what is open there and delete its Schedules, then wait until the retention period has removed the Workflows`);
