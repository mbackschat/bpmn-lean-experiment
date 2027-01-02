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

/** An attempt that also leaves its place at once and goes on, for what the next must know though this one is cut off. */
export interface NotingAttempt<Place> extends Attempt<Place> {
  readonly note: (place: Place) => void;
}

/** An attempt that has all the time it needs, as a reader without an Activity has. */
export const unhurried = <Place>(): NotingAttempt<Place> => ({ left: null, leave: () => undefined, note: () => undefined });

/**
 * The Workflows one step asks side by side. The Worker's native connection ends a call after 30 s
 * (`OTHER_CALL_TIMEOUT`, `client/src/lib.rs` of the Core in SDK 1.27.0), and one Worker replays them one after another: a
 * registry shard whose Run took 702 Updates needed 908 ms (measured 2026-12-27 on a GitHub runner), 16 of them 15 s.
 */
export const askedTogether = 16;

/**
 * The first of `questions` with what `ask`, which puts them side by side, answers each, up to the first that failed: what
 * was answered before it is kept, and it stands first in the next group, where it fails as what it is if it fails again.
 * When the first itself failed, it is asked once more alone, since the others may have taken the time it had, in whatever
 * order the Worker took them. So a group answers at least one question or fails. `failed` is told each time the first fails.
 *
 * A page therefore ends as long as, again and again, some attempt has its next question answered in the half minute left
 * to it after the group that question stood in failed, the lookup that names an instance included where the page has yet
 * to make it; how many others are answered, and in which order, does not matter.
 */
export async function answeredFirst<Q, A>(questions: readonly Q[], ask: (question: Q) => Promise<A>,
  failed: (question: Q) => void = () => undefined): Promise<readonly (readonly [Q, A])[]> {
  const settled = await Promise.allSettled(questions.map(ask));
  const answered: (readonly [Q, A])[] = [];
  for (const [index, outcome] of settled.entries()) {
    if (outcome.status === "fulfilled") {
      answered.push([questions[index]!, outcome.value]);
      continue;
    }
    if (index > 0) break;
    failed(questions[0]!);
    if (questions.length === 1) throw outcome.reason;
    return [[questions[0]!, await ask(questions[0]!)]];
  }
  return answered;
}

export const isRecord = (value: unknown): value is Readonly<Record<string, unknown>> => typeof value === "object" && value !== null && !Array.isArray(value);

export const isCount = (value: unknown): value is number => Number.isSafeInteger(value) && (value as number) >= 0;

export const areRecords = (value: unknown): boolean => Array.isArray(value) && value.every(isRecord);
