import type { CloseableResource } from "./runtime.js";

/**
 * Rounds of work in local mode, beside the server and never within a request, so that no answer waits for them. Each begins `everyMs` after the
 * one before has ended. Closing lets no further question begin, which a round learns from `closing`, and waits for those under way.
 */
export function startRounds(round: (closing: () => boolean) => Promise<void>, everyMs: number, reportFailure: (error: unknown) => void): CloseableResource {
  let closed = false;
  let running = Promise.resolve();
  let timer: ReturnType<typeof setTimeout> | undefined;
  const wait = (): void => {
    if (!closed) timer = setTimeout(() => { running = round(() => closed).catch(reportFailure).then(wait); }, everyMs);
  };
  wait();
  return { close: async () => {
    closed = true;
    clearTimeout(timer);
    await running;
  } };
}
