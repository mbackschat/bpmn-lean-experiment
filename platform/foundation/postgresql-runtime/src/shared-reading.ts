/** `isEarlier` says that the reading had begun before the look that got it, so that it can lack what was written in between. */
export type SharedLook<Value> = Readonly<{ value: Value; isEarlier: boolean }>;

/**
 * One reading of the store for everybody who looks while it runs or shortly after it. It holds one value at most, for as long as it is
 * shared, and begins no second reading beside a running one. A failed reading reaches those who waited for it and nobody
 * else. Whoever gets an earlier reading has to see to what must not be missing from it, and to who may see what of it.
 */
export class SharedReading<Value> {
  readonly #read: () => Promise<Value>;
  readonly #sharedForMs: number;
  readonly #now: () => number;
  #running: Promise<Value> | null = null;
  #next: Promise<Value> | null = null;
  #held: Readonly<{ value: Value; untilMs: number }> | null = null;

  constructor(read: () => Promise<Value>, sharedForMs: number, now: () => number = () => performance.now()) {
    if (!Number.isSafeInteger(sharedForMs) || sharedForMs < 1) throw new TypeError("a reading must be shared for a positive time");
    this.#read = read;
    this.#sharedForMs = sharedForMs;
    this.#now = now;
  }

  async look(): Promise<SharedLook<Value>> {
    if (this.#held !== null && this.#now() < this.#held.untilMs) return { value: this.#held.value, isEarlier: true };
    if (this.#running !== null) return { value: await this.#running, isEarlier: true };
    return { value: await this.#begin(), isEarlier: false };
  }

  /** A reading that begins after this call. Everybody who asks for one before it begins gets the same. */
  async renew(): Promise<Value> {
    this.#next ??= this.#beginNext();
    return await this.#next;
  }

  async #beginNext(): Promise<Value> {
    try {
      // Nobody may join this one any more once it reads.
      while (this.#running !== null) await this.#running.catch(() => undefined);
    } finally {
      this.#next = null;
    }
    return await this.#begin();
  }

  async #begin(): Promise<Value> {
    const running = this.#read();
    this.#running = running;
    try {
      const value = await running;
      this.#hold(value);
      return value;
    } finally {
      this.#running = null;
    }
  }

  #hold(value: Value): void {
    const held = { value, untilMs: this.#now() + this.#sharedForMs };
    this.#held = held;
    // Nobody may look again for long, and the value is large.
    setTimeout(() => { if (this.#held === held) this.#held = null; }, this.#sharedForMs).unref();
  }
}
