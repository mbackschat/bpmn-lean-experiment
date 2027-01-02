import { shortInstanceSearchEveryMs } from "@bpmn-lean/platform-operate";
import type { InstanceSearchService } from "@bpmn-lean/platform-operate";

import type { CloseableResource } from "./runtime.js";

/** How long one step may take; the engine is asked for half of it at most. */
const stepMs = 10_000;

/** The pause after steps of which one failed, as where Temporal starts after the server. */
const retryMs = 60_000;

/**
 * Local mode's search for instances without a record, beside the server from its start on: the steps of a round follow one another,
 * and both kinds of rounds come as often as in shared mode. Closing it lets no further step begin and waits for the running one, whose
 * requests would otherwise be sent again over a connection that is closed by then.
 */
export function startInstanceSearch(search: Pick<InstanceSearchService, "step">, reportFailure: (error: unknown) => void): CloseableResource {
  let closed = false;
  let timer: ReturnType<typeof setTimeout> | undefined;
  /** Makes the steps that are due, and returns when to look again; a step that is not due then only reads that. */
  const stepsThatAreDue = async (): Promise<number> => {
    let pauseMs = shortInstanceSearchEveryMs;
    for (let again = true; again && !closed;) {
      const step = await search.step(Date.now() + stepMs);
      if (step.failure !== null) {
        reportFailure(step.failure.error);
        pauseMs = retryMs;
      }
      again = step.again;
    }
    return pauseMs;
  };
  const begin = async (): Promise<void> => {
    const pauseMs = await stepsThatAreDue().catch((error: unknown) => {
      reportFailure(error);
      return retryMs;
    });
    if (!closed) timer = setTimeout(() => { running = begin(); }, pauseMs);
  };
  let running = begin();
  return { close: async () => {
    closed = true;
    clearTimeout(timer);
    await running;
  } };
}
