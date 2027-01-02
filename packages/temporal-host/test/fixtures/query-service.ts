/**
 * The connection a test's client of Temporal has, for the Queries the SDK's own client sends over it: the host's client
 * that asks open chains only (`population-activities.ts`) is a real one, so its request, what it raises for a rejected
 * Query and its payloads are the SDK's.
 */
import { ServiceError, WorkflowNotFoundError, defaultPayloadConverter, type Client } from "@temporalio/client";

import { describes } from "./described-chain.ts";

/** A Query as it reaches the service. `rejectsClosed` is the condition NOT_OPEN; no other but NONE is taken. */
export interface ServedQuery {
  readonly workflowId: string;
  readonly runId: string | undefined;
  readonly name: string;
  readonly args: readonly unknown[];
  readonly rejectsClosed: boolean;
}

/** The service's answer: the Query's own, or the status of a Run it is not put to. */
export type QueryAnswer = Readonly<{ answered: unknown }> | Readonly<{ rejected: number }>;

type Payloads = NonNullable<Parameters<typeof defaultPayloadConverter.fromPayload>[0]>[];
interface QueryRequest {
  readonly queryRejectCondition: number;
  readonly execution: { readonly workflowId: string; readonly runId?: string };
  readonly query: { readonly queryType: string; readonly queryArgs: { readonly payloads: Payloads | null } };
}

/** `temporal.api.enums.v1.QueryRejectCondition`. */
const conditions: ReadonlyMap<number, boolean> = new Map([[1, false], [2, true]]);
const notFound = { code: 5, details: "workflow not found", metadata: { get: () => [] } };

/** `workflow` with the connection and options the SDK's client is made from; `serve` answers the Queries sent over it. */
export function overQueryService<W extends object>(workflow: W, serve: (query: ServedQuery) => Promise<QueryAnswer>): W {
  const queryWorkflow = async ({ queryRejectCondition, execution, query }: QueryRequest) => {
    const rejectsClosed = conditions.get(queryRejectCondition);
    if (rejectsClosed === undefined) throw new Error(`the test's service takes no condition ${String(queryRejectCondition)}`);
    try {
      const answer = await serve({ workflowId: execution.workflowId, runId: execution.runId, name: query.queryType,
        args: (query.queryArgs.payloads ?? []).map((payload) => defaultPayloadConverter.fromPayload(payload)), rejectsClosed });
      return "rejected" in answer ? { queryRejected: { status: answer.rejected } }
        : { queryResult: { payloads: [defaultPayloadConverter.toPayload(answer.answered)] } };
    } catch (error) {
      // The service throws the call's own error, which the SDK's client turns into its own.
      if (error instanceof WorkflowNotFoundError) throw Object.assign(new Error(notFound.details), notFound);
      throw error instanceof ServiceError && error.cause !== undefined ? error.cause : error;
    }
  };
  return Object.assign(workflow, { connection: { workflowService: { queryWorkflow }, withDeadline: (_until: number, call: () => Promise<unknown>) => call(), withAbortSignal: (_signal: AbortSignal, call: () => Promise<unknown>) => call() }, options: { namespace: "default" } });
}

/** A client over Workflows that all run and answer every Query by `answer`, whichever of the host's clients asks; one that `answer` does not find is absent. */
export function queryClient(answer: (workflowId: string, name: string, args: readonly unknown[]) => Promise<unknown>): Client {
  const workflow = overQueryService({
    getHandle: (workflowId: string) => ({ query: ({ name }: { readonly name: string }, ...args: unknown[]) => answer(workflowId, name, args) }),
  }, async ({ workflowId, name, args }) => ({ answered: await answer(workflowId, name, args) }));
  return { ...describes(() => null), withAbortSignal: <R>(_signal: AbortSignal, fn: () => Promise<R>): Promise<R> => fn(), workflow } as unknown as Client;
}
