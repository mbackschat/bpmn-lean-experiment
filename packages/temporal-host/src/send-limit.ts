/**
 * Until when some work may send Temporal anything, whichever of its calls come to it. A connection that repeats its
 * requests with `recordingRetries` keeps to it, for a question as for a command: whoever set the time has stopped waiting
 * and somebody else may go on in its place, so nothing of that work has a use any more. A call that names its own time
 * (`ProcessHost.command`) ends with the earlier one. What was sent before may still arrive.
 */
import { AsyncLocalStorage } from "node:async_hooks";

const limits = new AsyncLocalStorage<number>();
const withoutRepeats = new AsyncLocalStorage<true | undefined>();
const readers = new AsyncLocalStorage<Reading | undefined>();

/**
 * What a reading knows of the server, by the answers to its own requests and to the looks for the server beside them
 * (`server-watch.ts`), so that both agree on when it counts as away.
 */
export class Reading {
  #signEpochMs = Date.now();
  #unreachableSinceEpochMs: number | null = null;
  /** Whether nobody waits for it any more. */
  over = false;

  constructor(private readonly awayMs: number) {}

  /** The server answered something, a refusal included. */
  answered(): void {
    this.#signEpochMs = Date.now();
    this.#unreachableSinceEpochMs = null;
  }

  /** A request of the reading reached nobody. Until the first of a row the connection held, so the time runs from there. */
  unreachable(): void {
    this.#unreachableSinceEpochMs ??= Date.now();
  }

  /** From when on the server counts as away, unless it answers before. */
  get awayFromEpochMs(): number {
    return (this.#unreachableSinceEpochMs ?? this.#signEpochMs) + this.awayMs;
  }
}

/**
 * Runs `work`, which sends nothing from `epochMs` on, nor from an earlier time of the work it belongs to. `Infinity` within work
 * that has a time is for what must be sent all the same, and says why where it is written.
 */
export async function sendingBefore<T>(epochMs: number, work: () => Promise<T>): Promise<T> {
  return await limits.run(epochMs === Infinity ? Infinity : Math.min(epochMs, sendLimitEpochMs()), work);
}

/** What a request ends with that is not sent, since the time of its work, or the reading it belongs to, is over. */
export class SendingOverError extends Error {
  override readonly name = "SendingOverError";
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
 * Runs `work`, which only asks, as `reading`. Once that is over it begins no request and waits for no repeat; one that waits already is
 * still sent. A request that reaches nobody is repeated until the server counts as away, as often as the SDK repeats one at most.
 */
export async function sendingFor<T>(reading: Reading, work: () => Promise<T>): Promise<T> {
  return await readers.run(reading, work);
}

/** The reading that is being done, `undefined` outside one. */
export function currentReading(): Reading | undefined {
  return readers.getStore();
}

/** Runs `work`, which serves others than the caller it began with, so nothing that this caller set for its own requests holds for it. */
export async function sendingForAll<T>(work: () => Promise<T>): Promise<T> {
  return await limits.run(Infinity, () => readers.run(undefined, () => withoutRepeats.run(undefined, work)));
}
