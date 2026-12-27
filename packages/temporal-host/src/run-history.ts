/** One Run's Event History, read from the service page by page and only as far as its reader goes on, and the argument in its first Event. */
import type { Client } from "@temporalio/client";

type HistoryPage = Awaited<ReturnType<Client["workflowService"]["getWorkflowExecutionHistory"]>>;
export type RunHistoryEvent = NonNullable<NonNullable<HistoryPage["history"]>["events"]>[number];

/**
 * A Run's Events in order, the latest Run's without `runId`, read four a page. The client's gRPC channel takes at most
 * 4 MiB a message (the grpc-js default), and `fetchHistory` asks for the server's default page, which outgrew it at a Run
 * near the server's 4 MiB history suggestion (Verify 43419579034). No Event of this host exceeds the 448 KiB continuation
 * argument, so four stay far below the limit. The Worker is not exposed: sdk-core raises its own limit to 128 MiB
 * (`get_decode_max_size`). It takes no Worker and reads a closed Run, a terminated one included.
 */
export async function* runHistoryEvents(client: Client, workflowId: string, runId?: string): AsyncGenerator<RunHistoryEvent, void> {
  let nextPageToken: Uint8Array | null = null;
  do {
    const page: HistoryPage = await client.workflowService.getWorkflowExecutionHistory({
      namespace: client.options.namespace,
      execution: { workflowId, runId: runId ?? null },
      maximumPageSize: 4,
      nextPageToken,
    });
    yield* page.history?.events ?? [];
    nextPageToken = page.nextPageToken ?? null;
  } while (nextPageToken != null && nextPageToken.length > 0);
}

/**
 * The argument the Workflow `workflowId` began with, by its first Event, decoded as the SDK's client encoded it: the
 * codecs in opposite order, then the converter, each told the Workflow the payload belongs to. The SDK exports no
 * function for it. A payload the converter offloaded to external storage does not decode, which throws.
 */
export async function workflowInput<T>(client: Client, workflowId: string, started: RunHistoryEvent | undefined): Promise<T | undefined> {
  const { namespace, loadedDataConverter: { payloadCodecs, payloadConverter } } = client.options;
  const context = { type: "workflow", namespace, workflowId } as const;
  let payloads = [...started?.workflowExecutionStartedEventAttributes?.input?.payloads ?? []];
  for (const codec of payloadCodecs.toReversed()) payloads = await codec.decode(payloads, context);
  const [payload] = payloads;
  return payload === undefined ? undefined : payloadConverter.fromPayload<T>(payload, context);
}
