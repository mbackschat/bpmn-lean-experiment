/**
 * What blocks an item may be repaired, and a user may wait for it: an engine that was away for an hour is asked again
 * this soon after its return. Shorter, a few items a silent engine never answers would fill a family's one slot. A family can
 * set a shorter one (`longestItemPauseMs`).
 */
export const longestBackoffMs = 300_000;

/**
 * The longest pause of a family that could not list or claim its items. It holds no slot of another, and every item of it
 * waits. In the delivered deployment Temporal's list is looked at every 5 s and a state counts as current up to an age of 30 s, so with
 * 5 s more a fault of up to about 15 s stays unseen, and after a longer one the family goes on within one such look.
 */
export const longestFamilyPauseMs = 5_000;

/**
 * How far ahead the time of a lease row can be at most: the longest pause of its item, or the lease where that is longer. One further ahead was
 * written before the clock of the database was put back (`leaseDueAtSql`). Workers whose settings have leases of more than five minutes have to
 * agree on them, or one of them takes what another one holds.
 */
export function longestLeaseWaitMs(
  { leaseDurationMs, retryDelayMs = 0, longestItemPauseMs = 0 }: Readonly<{ leaseDurationMs: number; retryDelayMs?: number; longestItemPauseMs?: number }>,
): number {
  return Math.max(longestBackoffMs, longestItemPauseMs, retryDelayMs, leaseDurationMs);
}

/**
 * The delay before the next attempt of an item that was not settled: the family's retry delay, doubled with every earlier lease the
 * item counts (`RecoveryHandlerOutcomeKind`).
 */
export function recoveryBackoffMs(retryDelayMs: number, attempt: number, longestMs: number = longestBackoffMs): number {
  const doubled = retryDelayMs * 2 ** Math.min(attempt - 1, 30);
  return Math.max(retryDelayMs, Math.min(doubled, longestMs));
}
