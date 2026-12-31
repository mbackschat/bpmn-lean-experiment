/** `isEarlier` says that the reading had begun before the look that got it, so that it can lack what was written in between. */
export type SharedLook<Value> = Readonly<{ value: Value; isEarlier: boolean }>;

/** For how long after it ended a reading serves everybody who looks: always the same time, or one by how long the reading took. */
export type SharedFor = number | ((tookMs: number) => number);

/**
 * One reading of the store for everybody who looks while it runs or shortly after it. It holds one value at most, for as long as it is
 * shared, and begins no second reading beside a running one. A failed reading reaches those who waited for it and nobody
 * else. Whoever gets an earlier reading has to see to what must not be missing from it, and to who may see what of it.
 */
export class SharedReading<Value> {
  readonly #read: () => Promise<Value>;
  readonly #sharedForMs: (tookMs: number) => number;
  readonly #now: () => number;
  #running: Promise<Value> | null = null;
  #next: Promise<Value> | null = null;
  #held: Readonly<{ value: Value; untilMs: number }> | null = null;

  constructor(read: () => Promise<Value>, sharedForMs: SharedFor, now: () => number = () => performance.now()) {
    if (typeof sharedForMs === "number" && (!Number.isSafeInteger(sharedForMs) || sharedForMs < 1)) throw new TypeError("a reading must be shared for a positive time");
    this.#read = read;
    this.#sharedForMs = typeof sharedForMs === "number" ? () => sharedForMs : sharedForMs;
    this.#now = now;
  }

  async look(): Promise<SharedLook<Value>> {
    if (this.#held !== null && this.#now() < this.#held.untilMs) return { value: this.#held.value, isEarlier: true };
    if (this.#running !== null) return { value: await this.#running, isEarlier: true };
    return { value: await this.#begin(), isEarlier: false };
  }

  /** A reading that begins after this call. Everybody who asks for one before it begins gets the same. */
  async renew(): Promise<Value> {
    if (this.#running === null && this.#next === null) return await this.#begin();
    this.#next ??= this.#beginAfterRunning();
    return await this.#next;
  }

  /** Called while a reading runs, so that it waits before it lets go of the place its own promise is put in. */
  async #beginAfterRunning(): Promise<Value> {
    while (this.#running !== null) await this.#running.catch(() => undefined);
    // Nobody may join this one any more once it reads.
    this.#next = null;
    return await this.#begin();
  }

  async #begin(): Promise<Value> {
    const beganAtMs = this.#now();
    const running = this.#read();
    this.#running = running;
    try {
      const value = await running;
      this.#hold(value, this.#sharedForMs(this.#now() - beganAtMs));
      return value;
    } finally {
      this.#running = null;
    }
  }

  #hold(value: Value, forMs: number): void {
    const held = { value, untilMs: this.#now() + forMs };
    this.#held = held;
    // Nobody may look again for long, and the value is large.
    setTimeout(() => { if (this.#held === held) this.#held = null; }, forMs).unref();
  }
}
