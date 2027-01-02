import { readForEverybody } from "./connection-places.js";

/** `isEarlier` says that the reading had begun before the look that got it, so that it can lack what was written in between. */
export type SharedLook<Value> = Readonly<{ value: Value; isEarlier: boolean }>;

/** For how long after it ended a reading serves everybody who looks: always the same time, or one by how long the reading took. */
export type SharedFor = number | ((tookMs: number) => number);

/**
 * A reading that failed is not repeated for three times as long as it took, so that one that ends with the time of its statement takes at most a
 * quarter of a connection. One that failed quickly costs next to nothing, and the next look may find the store there again.
 */
export const pauseAfterFailureMs = (tookMs: number): number => tookMs < 100 ? 0 : 3 * tookMs;

/**
 * One reading of the store for everybody who looks while it runs or shortly after it. It holds one value at most, for as long as it is
 * shared, and begins no second reading beside a running one. A failed reading reaches those who waited for it, and those who look with nothing
 * else to get during the pause after it (`pauseAfterFailureMs`): nobody waits for what fails again. Whoever gets an earlier reading has to see to what must not be missing from it, and to who may see what of it.
 *
 * It takes its connections apart from those of the looks (`readForEverybody`), or a few slow ones would hold up what all others wait for.
 *
 * With `meanwhileForMs` nobody waits for a reading that only replaces another: for so long after it was shared, an old one is still given to who looks,
 * and the first of these looks has it read anew for those after it. Only who looks later than that, or first of all, waits.
 */
export class SharedReading<Value> {
  readonly #read: () => Promise<Value>;
  readonly #sharedForMs: (tookMs: number) => number;
  readonly #now: () => number;
  readonly #meanwhileForMs: number;
  #running: Promise<Value> | null = null;
  #next: Promise<Value> | null = null;
  #held: Readonly<{ value: Value; untilMs: number }> | null = null;
  #failed: Readonly<{ error: unknown; untilMs: number }> | null = null;

  constructor(read: () => Promise<Value>, sharedForMs: SharedFor, now: () => number = () => performance.now(), meanwhileForMs = 0) {
    if (typeof sharedForMs === "number" && (!Number.isSafeInteger(sharedForMs) || sharedForMs < 1)) throw new TypeError("a reading must be shared for a positive time");
    this.#read = read;
    this.#sharedForMs = typeof sharedForMs === "number" ? () => sharedForMs : sharedForMs;
    this.#now = now;
    this.#meanwhileForMs = meanwhileForMs;
  }

  async look(): Promise<SharedLook<Value>> {
    const [held, now] = [this.#held, this.#now()];
    const failed = this.#failed !== null && now < this.#failed.untilMs ? this.#failed : null;
    if (held !== null && now < held.untilMs + this.#meanwhileForMs) {
      // What fails here is asked again after its pause, and told once nothing is left to give meanwhile.
      if (now >= held.untilMs && this.#running === null && failed === null) this.#begin().catch(() => undefined);
      return { value: held.value, isEarlier: true };
    }
    if (this.#running !== null) return { value: await this.#running, isEarlier: true };
    if (failed !== null) throw failed.error;
    return { value: await this.#begin(), isEarlier: false };
  }

  /** A reading that begins after this call, also during the pause after a failed one. Everybody who asks for one before it begins gets the same. */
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
    const running = readForEverybody(this.#read);
    this.#running = running;
    try {
      const value = await running;
      this.#failed = null;
      this.#hold(value, this.#sharedForMs(this.#now() - beganAtMs));
      return value;
    } catch (error: unknown) {
      const now = this.#now();
      this.#failed = { error, untilMs: now + pauseAfterFailureMs(now - beganAtMs) };
      throw error;
    } finally {
      this.#running = null;
    }
  }

  #hold(value: Value, forMs: number): void {
    const held = { value, untilMs: this.#now() + forMs };
    this.#held = held;
    // Nobody may look again for long, and the value is large.
    setTimeout(() => { if (this.#held === held) this.#held = null; }, forMs + this.#meanwhileForMs).unref();
  }
}
