import type { InstanceSearchService } from "@bpmn-lean/platform-operate";

import type { CloseableResource } from "./runtime.js";

/** How long one step may take; the engine is asked for half of it at most. */
const stepMs = 10_000;

/**
 * Local mode's one search for instances without a record. It goes on beside the server, step by step until nothing is due, and
 * ends with the first step that gets no answer, which is reported. Closing it lets no further step begin and waits for the running
 * one, whose requests would otherwise be sent again over a connection that is closed by then.
 */
export function startInstanceSearch(search: Pick<InstanceSearchService, "step">, reportFailure: (error: unknown) => void): CloseableResource {
  let closed = false;
  const run = async (): Promise<void> => {
    for (let again = true; again && !closed;) {
      const step = await search.step(Date.now() + stepMs);
      if (step.failure !== null) throw step.failure.error;
      again = step.again;
    }
  };
  const ended = run().catch(reportFailure);
  return { close: async () => { closed = true; await ended; } };
}
