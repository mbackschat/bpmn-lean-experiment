/**
 * How a scan's page outlasts one attempt of its Activity
 * ([population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress)). A page ends by its count and its
 * bytes, never by a clock, so that what the ingress's history records of a scan, and whether that fits its budget, is the
 * same on every computer. What a page asks may take longer than the minute an attempt has, though, where the Worker must
 * replay the Workflows first. So an attempt leaves its place, what it gathered and where it stands, in its heartbeat, ends
 * itself while it still has time, and the next goes on there. A heartbeat is no Event.
 */

/** Where an earlier attempt stood, if it left a word this one can read, and how this one leaves its own. */
export interface Attempt<Place> {
  readonly left: Place | null;
  /**
   * Called between two steps, never while a question is under way. It does not return when the attempt ends there. Nothing
   * may change `place` afterwards, since the SDK may encode a heartbeat only while the page already goes on.
   */
  readonly leave: (place: Place) => void;
}

/** An attempt that has all the time it needs, as a reader without an Activity has. */
export const unhurried = <Place>(): Attempt<Place> => ({ left: null, leave: () => undefined });

/**
 * The Workflows one step asks side by side. The Worker's native connection ends a call after 30 s
 * (`OTHER_CALL_TIMEOUT`, `client/src/lib.rs` of the Core in SDK 1.27.0), and one Worker replays them one after another: a
 * registry shard whose Run took 702 Updates needed 908 ms (measured 2026-12-27 on a GitHub runner), 16 of them 15 s.
 */
export const askedTogether = 16;

export const isRecord = (value: unknown): value is Readonly<Record<string, unknown>> => typeof value === "object" && value !== null && !Array.isArray(value);

export const isCount = (value: unknown): value is number => Number.isSafeInteger(value) && (value as number) >= 0;

export const areRecords = (value: unknown): boolean => Array.isArray(value) && value.every(isRecord);
