/**
 * A prototype for a measurement, no part of the product: how many places the queue that all engine Workers share gets. It begins
 * with `floor` places and doubles them up to `most` each time a Task of that queue ends within half a second. While any Task runs
 * longer than two seconds, and until short ones followed it, the queue has `floor` places again. With `most` as large as `floor`
 * the number is fixed. A place that only waits with a
 * poll counts. The Worker's own queue, which brings the instances in memory, is never held up,
 * also not by today's 40 for both queues together, which nothing measured here reaches.
 */
import type { CustomSlotSupplier, SlotPermit, TunerHolder, WorkflowSlotInfo } from "@temporalio/worker";

const rule = { shortMs: 500, longMs: 2_000 } as const;

interface Place extends SlotPermit { readonly shared: boolean; usedAt: number | null }
interface Waiting { readonly take: (place: Place) => void }

export class Places implements CustomSlotSupplier<WorkflowSlotInfo> {
  readonly type = "custom" as const;
  readonly #floor: number;
  readonly #most: number;
  readonly #held = new Set<Place>();
  readonly #waiting = new Set<Waiting>();
  #places: number;
  /** The most Tasks of the shared queue that ran at a time, since the last `summary`. */
  #mostRunning = 0;
  #longest = 0;

  constructor(floor: number, most = 8) {
    this.#floor = floor;
    this.#most = most;
    this.#places = floor;
  }

  reserveSlot({ isSticky }: { readonly isSticky: boolean }, abort: AbortSignal): Promise<SlotPermit> {
    if (isSticky) return Promise.resolve(this.#take(false));
    return new Promise((resolve, reject) => {
      const waiting: Waiting = { take: (place) => { abort.removeEventListener("abort", given); resolve(place); } };
      const given = (): void => { this.#waiting.delete(waiting); reject(abort.reason as Error); };
      if (abort.aborted) { reject(abort.reason as Error); return; }
      abort.addEventListener("abort", given, { once: true });
      this.#waiting.add(waiting);
      this.#serve();
    });
  }

  /** Only a Task that the server hands over with an answer asks this way; the engine asks for none. */
  tryReserveSlot(): SlotPermit | null { return null; }

  markSlotUsed({ permit }: { readonly permit: SlotPermit }): void {
    (permit as Place).usedAt = performance.now();
    this.#mostRunning = Math.max(this.#mostRunning, [...this.#held].filter(({ shared, usedAt }) => shared && usedAt !== null).length);
  }

  releaseSlot({ permit }: { readonly permit: SlotPermit }): void {
    const place = permit as Place;
    this.#held.delete(place);
    const took = place.usedAt === null ? null : performance.now() - place.usedAt;
    if (took !== null) this.#longest = Math.max(this.#longest, took);
    if (took !== null && took > rule.longMs) this.#places = this.#floor;
    else if (took !== null && took <= rule.shortMs && place.shared) this.#places = Math.min(this.#most, this.#places * 2);
    this.#serve();
  }

  /** What the supplier saw since it was asked last, in words for a line of the measurement. */
  summary(): string {
    const said = `at most ${String(this.#mostRunning)} Tasks of the shared queue at a time, the longest ${(this.#longest / 1_000).toFixed(2)} s, now ${String(this.#places)} places`;
    this.#mostRunning = this.#longest = 0;
    return said;
  }

  #take(shared: boolean): Place {
    const place: Place = { shared, usedAt: null };
    this.#held.add(place);
    return place;
  }

  /** Time alone only takes places away, so whoever waits is looked at when one is given back. */
  #serve(): void {
    for (const waiting of this.#waiting) {
      const [held, now] = [[...this.#held], performance.now()];
      if (held.some(({ usedAt }) => usedAt !== null && now - usedAt > rule.longMs)) this.#places = this.#floor;
      if (held.filter(({ shared }) => shared).length >= this.#places) return;
      this.#waiting.delete(waiting);
      waiting.take(this.#take(true));
    }
  }
}

/** The SDK takes suppliers for all kinds of Tasks or for none; the others are its own defaults (1.27.0, `worker-options.js`). */
export const tunerOf = (places: Places): TunerHolder => ({
  workflowTaskSlotSupplier: places,
  activityTaskSlotSupplier: { type: "fixed-size", numSlots: 100 },
  localActivityTaskSlotSupplier: { type: "fixed-size", numSlots: 100 },
  nexusTaskSlotSupplier: { type: "fixed-size", numSlots: 100 },
});
