import { readForEverybody } from "@bpmn-lean/platform-postgresql-runtime";
import { pauseAfterFailureMs } from "@bpmn-lean/platform-postgresql-runtime/shared-reading";

/**
 * A number, or a few, that takes a second to read, changes slowly and is told beside a list. Nobody who looks waits for it: whoever looks when it is
 * old has it read anew for those after them, and gets the last one meanwhile. A reading that fails is begun again by the first look after its pause (`pauseAfterFailureMs`).
 */
export class HeldReading<Value> {
  #held: Readonly<{ value: Value; untilMs: number }> | null = null;
  #running: Promise<Value> | null = null;
  /** Until when no look begins a reading, and `null` while none fails. */
  #pausedUntilMs: number | null = null;

  /** `reportFailure` is told once until a reading comes through, since nothing else shows that the value stands still. */
  constructor(private readonly options: Readonly<{ read: () => Promise<Value>; heldForMs: number; reportFailure: (error: unknown) => void; now?: (() => number) | undefined }>) {}

  /** The last value, `null` before there is any. */
  look(): Value | null {
    if (this.#now() >= (this.#pausedUntilMs ?? this.#held?.untilMs ?? -Infinity)) this.#begin().catch(() => undefined);
    return this.#held?.value ?? null;
  }

  /** The same for who cannot do without, and waits only where there is no value yet, for a reading that begins also during a pause. */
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
    const beganAtMs = this.#now();
    try {
      const value = await readForEverybody(this.options.read);
      this.#held = { value, untilMs: this.#now() + this.options.heldForMs };
      this.#pausedUntilMs = null;
      return value;
    } catch (error: unknown) {
      if (this.#pausedUntilMs === null) this.options.reportFailure(error);
      const now = this.#now();
      this.#pausedUntilMs = now + pauseAfterFailureMs(now - beganAtMs);
      throw error;
    }
  }

  #now(): number {
    return (this.options.now ?? (() => performance.now()))();
  }
}
