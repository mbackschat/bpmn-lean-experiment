/** The one place that opens a Worker's connection, so that no process of Workers goes past `temporal-server.ts`; a client's is opened in `host-runtime.ts`. */
import { NativeConnection } from "@temporalio/worker";

import { connectionSecurity, type TemporalServer } from "./temporal-server.js";

export async function connectWorker({ address, tls }: TemporalServer): Promise<NativeConnection> {
  const security = connectionSecurity(tls);
  try {
    return await NativeConnection.connect({ address, ...security });
  } catch (error) {
    throw new Error(`Temporal at ${address} is unreachable or refuses this connection: ${error instanceof Error ? error.message : String(error)}`, { cause: error });
  }
}
