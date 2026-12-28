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
import { recordingRetries } from "./transmissions.js";

export interface HostClientOptions {
  readonly address: string;
  readonly namespace: string;
  /** The engine's Task Queue, which a Worker must be able to serve (`engineQueueRefusal`). */
  readonly taskQueue: string;
  readonly connectTimeoutMs: number;
}

/** Nothing connects until the first call or `ensureConnected`; `close` is idempotent. */
export interface HostClientRuntime {
  readonly processes: ProcessHost;
  readonly schedules: ScheduleHost;
  /** The population `name`, which must have been created (`population-creation.ts`) and whose chains run under `config`. */
  population(name: string, config: HostConfig): PopulationHost;
  ensureConnected(): Promise<void>;
  close(): Promise<void>;
}

export function createHostClientRuntime(options: HostClientOptions): HostClientRuntime {
  const refusal = engineQueueRefusal(options.taskQueue);
  if (refusal !== null) throw new TypeError(refusal);
  const connection = Connection.lazy({ address: options.address, connectTimeout: options.connectTimeoutMs, interceptors: [recordingRetries] });
  const client = new Client({ connection, namespace: options.namespace });
  let closing: Promise<void> | undefined;
  return {
    processes: new ProcessClient(client, options.taskQueue),
    schedules: new ScheduleClient(client, options.taskQueue),
    population: (name, config) => new PopulationClient(client, name, config),
    ensureConnected: () => connection.ensureConnected(),
    close: () => (closing ??= connection.close()),
  };
}
