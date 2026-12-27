/**
 * What blocks an item may be repaired, and a user may wait for it: an engine that was away for an hour is asked again
 * this soon after its return. Shorter, a few items a silent engine never answers would fill a family's one slot.
 */
const longestBackoffMs = 300_000;

/**
 * The delay before the next attempt of an undecided item: the family's retry delay, doubled with every earlier lease the
 * item counts (`RecoveryHandlerOutcomeKind`).
 */
export function recoveryBackoffMs(retryDelayMs: number, attempt: number): number {
  const doubled = retryDelayMs * 2 ** Math.min(attempt - 1, 30);
  return Math.max(retryDelayMs, Math.min(doubled, longestBackoffMs));
}
