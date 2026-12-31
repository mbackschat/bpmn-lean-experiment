/**
 * Until when some work may send Temporal anything, whichever of its calls come to it. A connection that repeats its
 * requests with `recordingRetries` keeps to it, for a question as for a command: whoever set the time has stopped waiting
 * and somebody else may go on in its place, so nothing of that work has a use any more. A call that names its own time
 * (`ProcessHost.command`) ends with the earlier one. What was sent before may still arrive.
 */
import { AsyncLocalStorage } from "node:async_hooks";

const limits = new AsyncLocalStorage<number>();
const withoutRepeats = new AsyncLocalStorage<true | undefined>();
const readers = new AsyncLocalStorage<AbortSignal | undefined>();

/** How long a person is kept waiting for a Temporal that is away, where a page asks it. */
export const unreachableMs = 5_000;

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

/**
 * Runs `work`, whose requests the connection sends once each. It is for whoever keeps a pace of its own or measures how long the server takes:
 * a repeat, and the pause before it, would be neither seen nor counted.
 */
export async function sendingOnce<T>(work: () => Promise<T>): Promise<T> {
  return await withoutRepeats.run(true, work);
}

export function isSentOnce(): boolean {
  return withoutRepeats.getStore() ?? false;
}

/**
 * Runs `work`, which only asks, for somebody who waits until `over` is aborted. Nothing of it is sent from then on, and a request that is
 * told that nobody can be reached (UNAVAILABLE) is not repeated beyond `unreachableMs`, which ends no request that is merely slow.
 */
export async function sendingUntil<T>(over: AbortSignal, work: () => Promise<T>): Promise<T> {
  return await readers.run(over, work);
}

/** The end of the reading that is being done, `undefined` outside one. */
export function readingOver(): AbortSignal | undefined {
  return readers.getStore();
}

/** Runs `work`, which serves others than the caller it began with, so nothing that this caller set for its own requests holds for it. */
export async function sendingForAll<T>(work: () => Promise<T>): Promise<T> {
  return await limits.run(Infinity, () => readers.run(undefined, () => withoutRepeats.run(undefined, work)));
}
