/** A process of its own that serves the handlers, configured as the evaluation distribution configures its Worker (`compose.yaml`). */
import { createHandlerWorker, readTemporalTls } from "@bpmn-lean/effect-handlers/temporal";

import { handlers } from "./handlers.ts";

function setting(name: string): string {
  const value = process.env[name];
  if (value === undefined || value === "") throw new Error(`${name} is not set`);
  return value;
}

try {
  const worker = await createHandlerWorker({
    address: setting("BPMN_TEMPORAL_ADDRESS"),
    tls: readTemporalTls(process.env, "BPMN_TEMPORAL_"),
    namespace: setting("BPMN_TEMPORAL_NAMESPACE"),
    engineTaskQueue: setting("BPMN_TEMPORAL_TASK_QUEUE"),
    identity: setting("BPMN_WORKER_IDENTITY"),
    handlers,
  });
  // SIGINT and SIGTERM end it: it takes no further call, aborts the `cancellationSignal` of those under way and waits for each
  // until it answers or its time is over. What a call does after that may keep the process alive, so whatever stops it must kill it at last.
  await worker.run();
} catch (error) {
  console.error("The Worker failed:", error);
  // A Worker that failed may hold the process open.
  process.exit(1);
}
