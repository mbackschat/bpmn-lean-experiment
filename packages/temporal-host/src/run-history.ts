/** One Run's Event History, read from the service page by page and only as far as its reader goes on, and the arguments its Events hold. */
import type { Client } from "@temporalio/client";

import { isServersNotFound } from "./status-detail.js";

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
 * The first Event of the Run `runId`, read alone, since that one may hold 448 KiB; `null` once the server says by its typed
 * detail that it holds no such Run, as after the retention period. It says the same of a Run that never was, so the ID must
 * come from the chain itself. Every other failure is thrown.
 */
export async function firstRunEvent(client: Client, workflowId: string, runId: string): Promise<RunHistoryEvent | null> {
  try {
    const { history } = await client.workflowService.getWorkflowExecutionHistory({
      namespace: client.options.namespace, execution: { workflowId, runId }, maximumPageSize: 1,
    });
    const [event] = history?.events ?? [];
    if (event === undefined) throw new TypeError(`a Run of ${workflowId} has no first Event`);
    return event;
  } catch (error) {
    if (isServersNotFound(error)) return null;
    throw error;
  }
}

/** How far a Run's history was read backwards: the token of the page to read next, in base64. */
export interface HistoryPlace {
  readonly runId: string;
  readonly page: string;
}

/** Where an earlier attempt of a reader stood, if it left a word, and how this one leaves its own. */
export interface ReadPlaces {
  readonly left: unknown;
  readonly leave: (place: HistoryPlace) => void;
}

/**
 * The Events of the Run `runId` from its last one back, four a page as `runHistoryEvents` reads them. A Run may hold more
 * Events than one attempt of an Activity can read, so after each page the place is left, and the next attempt goes on
 * there; the place in another Run says nothing.
 */
export async function* runHistoryBackwards(client: Client, workflowId: string, runId: string, { left, leave }: ReadPlaces): AsyncGenerator<RunHistoryEvent, void> {
  const place = left as HistoryPlace | null | undefined;
  let nextPageToken: Uint8Array | null = place?.runId === runId ? Buffer.from(place.page, "base64") : null;
  do {
    const page: Awaited<ReturnType<Client["workflowService"]["getWorkflowExecutionHistoryReverse"]>> =
      await client.workflowService.getWorkflowExecutionHistoryReverse({
        namespace: client.options.namespace,
        execution: { workflowId, runId },
        maximumPageSize: 4,
        nextPageToken,
      });
    yield* page.history?.events ?? [];
    nextPageToken = page.nextPageToken ?? null;
    if (nextPageToken != null && nextPageToken.length > 0) leave({ runId, page: Buffer.from(nextPageToken).toString("base64") });
  } while (nextPageToken != null && nextPageToken.length > 0);
}

/** The argument the Workflow `workflowId` began with, by its first Event. */
export function workflowInput<T>(client: Client, workflowId: string, started: RunHistoryEvent | undefined): Promise<T | undefined> {
  return firstPayload(client, { type: "workflow", namespace: client.options.namespace, workflowId }, started?.workflowExecutionStartedEventAttributes?.input?.payloads);
}

/** The request of the Activity whose scheduling `scheduled` records. */
export function activityRequest<T>(client: Client, workflowId: string, scheduled: RunHistoryEvent): Promise<T | undefined> {
  const { activityId, input } = scheduled.activityTaskScheduledEventAttributes ?? {};
  return firstPayload(client, { type: "activity", namespace: client.options.namespace, workflowId, ...activityId ? { activityId } : {}, isLocal: false }, input?.payloads);
}

/** The first argument of the Signal whose arrival `signaled` records. */
export function signalArgument<T>(client: Client, workflowId: string, signaled: RunHistoryEvent): Promise<T | undefined> {
  return firstPayload(client, { type: "workflow", namespace: client.options.namespace, workflowId }, signaled.workflowExecutionSignaledEventAttributes?.input?.payloads);
}

/** The result of the Workflow whose completion `completed` records. */
export function workflowResult<T>(client: Client, workflowId: string, completed: RunHistoryEvent): Promise<T | undefined> {
  return firstPayload(client, { type: "workflow", namespace: client.options.namespace, workflowId }, completed.workflowExecutionCompletedEventAttributes?.result?.payloads);
}

type Payload = Parameters<Client["options"]["loadedDataConverter"]["payloadConverter"]["fromPayload"]>[0];
type SerializationContext = Parameters<Client["options"]["loadedDataConverter"]["payloadCodecs"][number]["decode"]>[1];

/**
 * The first value a Workflow's Event holds, its decoding told the Workflow or Activity the payload belongs to. The SDK exports no
 * function for it. A payload the converter offloaded to external storage does not decode, which throws.
 */
async function firstPayload<T>(client: Client, context: SerializationContext, encoded: readonly Payload[] | null | undefined): Promise<T | undefined> {
  const [payload] = encoded ?? [];
  return payload === undefined ? undefined : await decodedPayload<T>(client, context, payload);
}

/** One payload, decoded as the SDK encoded it: the codecs in opposite order, then the converter. */
export async function decodedPayload<T>(client: Client, context: SerializationContext, encoded: Payload): Promise<T> {
  const { payloadCodecs, payloadConverter } = client.options.loadedDataConverter;
  let payload = encoded;
  for (const codec of payloadCodecs.toReversed()) {
    const [decoded] = await codec.decode([payload], context);
    if (decoded === undefined) throw new TypeError("a codec left nothing of a payload");
    payload = decoded;
  }
  return payloadConverter.fromPayload<T>(payload, context);
}
