/** A process of its own that serves the handlers, configured as the evaluation distribution configures its Worker (`compose.yaml`). */
import { createHandlerWorker } from "@bpmn-lean/effect-handlers/temporal";

import { handlers } from "./handlers.ts";

function setting(name: string): string {
  const value = process.env[name];
  if (value === undefined || value === "") throw new Error(`${name} is not set`);
  return value;
}

try {
  const worker = await createHandlerWorker({
    address: setting("BPMN_TEMPORAL_ADDRESS"),
    namespace: setting("BPMN_TEMPORAL_NAMESPACE"),
    engineTaskQueue: setting("BPMN_TEMPORAL_TASK_QUEUE"),
    identity: setting("BPMN_WORKER_IDENTITY"),
    handlers,
  });
  // SIGINT and SIGTERM end it: it takes no further call and waits for those under way.
  await worker.run();
} catch (error) {
  console.error("The Worker failed:", error);
  // A Worker that failed may hold the process open.
  process.exit(1);
}
