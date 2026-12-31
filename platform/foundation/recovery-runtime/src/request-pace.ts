export type RequestPaceOptions = Readonly<{
  perSecond: number;
  /** A clock that nobody sets, by default the one of the process. */
  monotonicMs?: () => number;
  delay?: (ms: number) => Promise<void>;
}>;

/** Keeps the requests of one process of which a server takes only so many a second. Whoever sends one takes a turn before. */
export class RequestPace {
  readonly #everyMs: number;
  readonly #monotonicMs: () => number;
  readonly #delay: (ms: number) => Promise<void>;
  #nextAtMs = -Infinity;

  constructor({ perSecond, monotonicMs = () => performance.now(), delay = pause }: RequestPaceOptions) {
    this.#everyMs = 1_000 / perSecond;
    this.#monotonicMs = monotonicMs;
    this.#delay = delay;
  }

  /** Waits for the next turn. `false`, at once and without taking it, where that would come at `beforeEpochMs` or later. */
  async turn(beforeEpochMs: number): Promise<boolean> {
    const nowMs = this.#monotonicMs();
    const atMs = Math.max(nowMs, this.#nextAtMs);
    if (Date.now() + atMs - nowMs >= beforeEpochMs) return false;
    this.#nextAtMs = atMs + this.#everyMs;
    if (atMs > nowMs) await this.#delay(atMs - nowMs);
    return true;
  }
}

export async function pause(ms: number): Promise<void> {
  await new Promise<void>((resolve) => { setTimeout(resolve, ms); });
}
