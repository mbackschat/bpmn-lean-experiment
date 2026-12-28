/**
 * Until when some work may send Temporal anything, whichever of its calls come to it. A connection that repeats its
 * requests with `recordingRetries` keeps to it, for a question as for a command: whoever set the time has stopped waiting
 * and somebody else may go on in its place, so nothing of that work has a use any more. A call that names its own time
 * (`ProcessHost.command`) ends with the earlier one. What was sent before may still arrive.
 */
import { AsyncLocalStorage } from "node:async_hooks";

const limits = new AsyncLocalStorage<number>();

/**
 * Runs `work`, which sends nothing from `epochMs` on. The innermost time holds: `Infinity` within work that has one is for
 * what must be sent all the same, and says why where it is written.
 */
export async function sendingBefore<T>(epochMs: number, work: () => Promise<T>): Promise<T> {
  return await limits.run(epochMs, work);
}

/** The time of the work that is being done, `Infinity` when nobody set one. */
export function sendLimitEpochMs(): number {
  return limits.getStore() ?? Infinity;
}
