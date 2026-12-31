import type { BusinessKeyCollector } from "@bpmn-lean/platform-operate";

import type { CloseableResource } from "./runtime.js";

/**
 * Local mode's rounds for the business keys of called instances, beside the server and never within a request, so that no list waits
 * for them. Closing lets no further question begin and waits for those under way, which the engine has 5 seconds to answer.
 */
export function startBusinessKeyRounds(collector: Pick<BusinessKeyCollector, "round">, everyMs: number, reportFailure: (error: unknown) => void): CloseableResource {
  let closed = false;
  let running = Promise.resolve();
  let timer: ReturnType<typeof setTimeout> | undefined;
  const wait = (): void => {
    if (!closed) timer = setTimeout(() => { running = collector.round(() => closed).catch(reportFailure).then(wait); }, everyMs);
  };
  wait();
  return { close: async () => {
    closed = true;
    clearTimeout(timer);
    await running;
  } };
}
