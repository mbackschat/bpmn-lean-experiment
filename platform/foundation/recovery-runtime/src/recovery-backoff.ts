/** An item nobody can decide is still asked about four times an hour, since what blocks it may be repaired. */
const longestBackoffMs = 900_000;

/**
 * The delay before the next attempt of an item that stays open: the family's retry delay, doubled with every attempt of
 * its lease. A handler that instead completes the lease of an open item starts the count again and polls it without pause.
 */
export function recoveryBackoffMs(retryDelayMs: number, attempt: number): number {
  const doubled = retryDelayMs * 2 ** Math.min(attempt - 1, 30);
  return Math.max(retryDelayMs, Math.min(doubled, longestBackoffMs));
}
