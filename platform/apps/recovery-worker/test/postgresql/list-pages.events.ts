/** How long it took from what happened to an instance until a reading of it was stored that began after it. */
import type { Stored } from "./list-pages.worker.ts";

/**
 * `done`: somebody completed a task. `started`: a program started it. `told`: Temporal's list shows a step that the engine made by itself, and the time before that is not
 * in it. `ended`: it ended by itself, and only the near look at ends and the whole look tell that.
 */
export type EventKind = "done" | "started" | "told" | "ended";
/** `at` is from just before it happened, by the clock of the computer. */
export type Event = Readonly<{ id: string; kind: EventKind; at: number }>;

/** The wait of each event between `from` and `to`, in milliseconds and `Infinity` where no such reading was stored, and how many readings were the first one of no event. */
export function firstReadings(events: readonly Event[], stored: readonly Stored[], from: number, to: number): Readonly<{ waits: Readonly<Record<EventKind, readonly number[]>>; repeats: number }> {
  const readings = Map.groupBy(stored, ({ id }) => id);
  for (const own of readings.values()) own.sort((one, other) => one.storedAt - other.storedAt);
  const waits: Record<EventKind, number[]> = { done: [], started: [], told: [], ended: [] };
  const firsts = new Set<Stored>();
  for (const { id, kind, at } of events) {
    const first = readings.get(id)?.find(({ beganAt }) => beganAt >= at);
    if (first !== undefined) firsts.add(first);
    if (at >= from && at < to) waits[kind].push(first === undefined ? Infinity : first.storedAt - at);
  }
  return { waits, repeats: stored.filter((one) => one.storedAt >= from && one.storedAt < to && !firsts.has(one)).length };
}
