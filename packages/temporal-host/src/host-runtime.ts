/**
 * The client side of one deployment: the process, population and Schedule ports over one lazily opened Temporal
 * connection.
 * Its declarations name only the ports, so a caller composes a deployment without type-checking the SDK.
 */
import { Client, Connection } from "@temporalio/client";

import { ProcessClient } from "./client.js";
import { engineQueueRefusal } from "./handler-queue.js";
import type { HostConfig } from "./host-contract.js";
import { PopulationClient } from "./population-client.js";
import type { PopulationHost, ProcessHost } from "./process-port.js";
import { ScheduleClient } from "./schedule-client.js";
import type { ScheduleHost } from "./schedules.js";
import { connectionSecurity, type TemporalServer } from "./temporal-server.js";
import { TimerClient } from "./timer-client.js";
import type { TimerHost } from "./timer-host.js";
import { recordingRetries } from "./transmissions.js";

/**
 * How soon the connection tries a server that is away again. By default gRPC pauses for 1 second and then ever longer, up to 2 minutes
 * (`@grpc/grpc-js` 1.14.5, `backoff-timeout.ts`), and a request within a pause fails unsent, so a server that is back would count as away.
 */
const reconnectMs = 500;

export interface HostClientOptions extends TemporalServer {
  readonly namespace: string;
  /** The engine's Task Queue, which a Worker must be able to serve (`engineQueueRefusal`). */
  readonly taskQueue: string;
  readonly connectTimeoutMs: number;
  /** How long `publication` waits while an earlier Run is read, 0 without it: for a caller nobody makes ask again. */
  readonly earlierRunWaitMs?: number;
}

/** Reads the files of `options.tls` at once, so a `TemporalSettingsError` comes before anything connects. Nothing does until the first call or `ensureConnected`; `close` is idempotent. */
export interface HostClientRuntime {
  readonly processes: ProcessHost;
  readonly schedules: ScheduleHost;
  /** The drivers of the Timer starts of populations whose chains run under `config`. */
  timers(config: HostConfig): TimerHost;
  /** The population `name`, which must have been created (`population-creation.ts`) and whose chains run under `config`. */
  population(name: string, config: HostConfig): PopulationHost;
  ensureConnected(): Promise<void>;
  close(): Promise<void>;
}

export function createHostClientRuntime(options: HostClientOptions): HostClientRuntime {
  const refusal = engineQueueRefusal(options.taskQueue);
  if (refusal !== null) throw new TypeError(refusal);
  const connection = Connection.lazy({
    address: options.address, connectTimeout: options.connectTimeoutMs, interceptors: [recordingRetries], ...connectionSecurity(options.tls),
    channelArgs: { "grpc.initial_reconnect_backoff_ms": reconnectMs, "grpc.max_reconnect_backoff_ms": reconnectMs },
  });
  const client = new Client({ connection, namespace: options.namespace });
  const closing = new AbortController();
  let closed: Promise<void> | undefined;
  return {
    processes: new ProcessClient(client, options.taskQueue, options.earlierRunWaitMs === undefined ? {} : { waitMs: options.earlierRunWaitMs }, closing.signal),
    schedules: new ScheduleClient(client, options.taskQueue),
    timers: (config) => new TimerClient(client, options.taskQueue, config),
    population: (name, config) => new PopulationClient(client, name, config),
    ensureConnected: () => connection.ensureConnected(),
    close: () => {
      closing.abort();
      return closed ??= connection.close();
    },
  };
}
