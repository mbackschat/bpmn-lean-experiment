/** As it was at fe587f10e3, before the cure. It is on this branch alone, so that both can be measured on the same computer. */
/**
 * A number, or a few, that takes a second to read, changes slowly and is told beside a list. Nobody who looks waits for it: whoever looks when it is
 * old has it read anew for those after them, and gets the last one meanwhile. A reading that fails is begun again by the next look.
 */
export class EarlierHeldReading<Value> {
  #held: Readonly<{ value: Value; untilMs: number }> | null = null;
  #running: Promise<Value> | null = null;
  #isFailing = false;

  /** `reportFailure` is told once until a reading comes through, since nothing else shows that the value stands still. */
  constructor(private readonly options: Readonly<{ read: () => Promise<Value>; heldForMs: number; reportFailure: (error: unknown) => void; now?: (() => number) | undefined }>) {}

  /** The last value, `null` before there is any. */
  look(): Value | null {
    if (this.#held === null || this.#now() >= this.#held.untilMs) this.#begin().catch(() => undefined);
    return this.#held?.value ?? null;
  }

  /** The same for who cannot do without, and waits only where there is no value yet. */
  async need(): Promise<Value> {
    return this.look() ?? await this.#begin();
  }

  /** Waits for the reading that runs, if one does, whatever comes of it. */
  async settled(): Promise<void> {
    await this.#running?.catch(() => undefined);
  }

  #begin(): Promise<Value> {
    this.#running ??= this.#read().finally(() => { this.#running = null; });
    return this.#running;
  }

  async #read(): Promise<Value> {
    try {
      const value = await this.options.read();
      this.#held = { value, untilMs: this.#now() + this.options.heldForMs };
      this.#isFailing = false;
      return value;
    } catch (error: unknown) {
      if (!this.#isFailing) this.options.reportFailure(error);
      this.#isFailing = true;
      throw error;
    }
  }

  #now(): number {
    return (this.options.now ?? (() => performance.now()))();
  }
}
