/** One Run's Event History, read from the service page by page and only as far as its reader goes on. */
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
