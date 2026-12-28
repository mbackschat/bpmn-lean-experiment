/**
 * A process that serves effect handlers and nothing else of the engine, whose own Worker (`worker.ts`) may run in another
 * process or on another computer. The two meet only at the server, by the names of the handlers' Task Queues (`handler-queue.ts`).
 */
import type { NativeConnection } from "@temporalio/worker";

import { longestAttemptMs } from "./activity-retry.js";
import { canonicalJson } from "./canonical-json.js";
import { createEffectActivities } from "./effect-activities.js";
import type { EffectRegistration } from "./handler-contract.js";
import { engineQueueRefusal, handlerKeysRefusal, handlerQueue } from "./handler-queue.js";
import { openWorker } from "./sdk-worker.js";
import type { TemporalServer } from "./temporal-server.js";
import { connectWorker } from "./worker-connection.js";
import { combined, openWorkers } from "./worker-group.js";

export { TemporalSettingsError, readTemporalTls, type TemporalServer, type TemporalSettingsPrefix, type TemporalTls } from "./temporal-server.js";

/** The SDK's own default for all Activities of a Worker (1.27.0). */
const defaultCallsPerHandler = 100;
/** What a handler's Worker keeps open to ask for work, instead of the SDK's 10, since a process has one such Worker per handler. */
const pollersPerHandler = 2;

/** What one of a process's Workers serves. */
export interface WorkerPart {
  readonly taskQueue: string;
  readonly activities: object;
  readonly maxConcurrentActivityTaskExecutions?: number;
  readonly maxConcurrentActivityTaskPolls?: number;
}

/** Why a Worker cannot keep the time of a handler, `null` when it can. Temporal ends an attempt at the longest time itself. */
function timeRefusal({ protocol, operation, timeoutMs }: EffectRegistration): string | null {
  return timeoutMs === undefined || (Number.isInteger(timeoutMs) && timeoutMs >= 1_000 && timeoutMs <= longestAttemptMs) ? null
    : `timeoutMs of the handler ${canonicalJson([protocol, operation])} must be a whole number from 1000 to ${String(longestAttemptMs)}, not ${String(timeoutMs)}`;
}

/** One Worker for each of `handlers`, on its own Task Queue beside `engineQueue`; throws when no process can serve them together. */
export function handlerParts(engineQueue: string, handlers: readonly EffectRegistration[], calls = defaultCallsPerHandler): readonly WorkerPart[] {
  const refusal = engineQueueRefusal(engineQueue) ?? handlerKeysRefusal(handlers) ??
    (Number.isSafeInteger(calls) && calls > 0 ? null : "callsPerHandler must be a positive integer") ?? handlers.map(timeRefusal).find((found) => found !== null) ?? null;
  if (refusal !== null) throw new TypeError(refusal);
  return handlers.map((effect) => ({
    taskQueue: handlerQueue(engineQueue, effect),
    activities: createEffectActivities(effect),
    maxConcurrentActivityTaskExecutions: calls,
    maxConcurrentActivityTaskPolls: Math.min(pollersPerHandler, calls),
  }));
}

export interface HandlerWorkerOptions extends TemporalServer {
  readonly namespace: string;
  /** The Task Queue of the engine whose steps the handlers answer. */
  readonly engineTaskQueue: string;
  /** The handlers this process serves, at least one, each protocol and operation once. */
  readonly handlers: readonly EffectRegistration[];
  /** How many calls of one handler this process takes at once, 100 without it. An abandoned call frees its place while its code may still run. */
  readonly callsPerHandler?: number;
  /** What the server shows as the name of this process. */
  readonly identity?: string;
}

/** The Workers of one process as one: they start, stop and fail together. */
export interface HandlerWorker {
  /**
   * Serves until `shutdown`, SIGINT or SIGTERM, then aborts the `cancellationSignal` of the calls under way, waits for them
   * without a limit and closes the connection. Rejects when a Worker fails, which stops the others.
   */
  run(): Promise<void>;
  /** Takes no further call. An error before `run`. */
  shutdown(): void;
}

/**
 * Connects and prepares a Worker for each handler, none of which takes a call before `run`. Fails when the server or the Namespace is
 * not there, and before it connects when the handlers cannot be served together.
 */
export async function createHandlerWorker(options: HandlerWorkerOptions): Promise<HandlerWorker> {
  const { namespace, identity } = options;
  if (options.handlers.length === 0) throw new TypeError("a Worker without a handler serves nothing");
  const parts = handlerParts(options.engineTaskQueue, options.handlers, options.callsPerHandler);
  const connection = await connectWorker(options);
  const workers = await closing(connection, false, () =>
    openWorkers(parts.map((part) => () => openWorker({ ...part, connection, namespace, ...(identity === undefined ? {} : { identity }) }))));
  return { run: () => closing(connection, true, () => workers.run()), shutdown: () => { workers.shutdown(); } };
}

/** `work`, after which `connection` is closed: `always`, or only if it failed. A failure to close comes after its own. */
async function closing<T>(connection: NativeConnection, always: boolean, work: () => Promise<T>): Promise<T> {
  let done: T;
  try {
    done = await work();
  } catch (error) {
    const failures: [unknown, ...unknown[]] = [error];
    await connection.close().catch((left: unknown) => { failures.push(left); });
    throw combined(failures);
  }
  if (always) await connection.close();
  return done;
}
