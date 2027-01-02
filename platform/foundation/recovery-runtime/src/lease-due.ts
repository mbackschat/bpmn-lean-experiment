/**
 * Since when the item of the lease row `lease` is due, or from when on it will be, as an expression; `NULL` for one that was given up.
 *
 * The clock of the database may be put back. A time that was written before would then hold its item up for as long as that, so one further ahead
 * than `longestWait` counts as long over (`longestLeaseWaitMs`). An item that had no attempt is due from its listing on, so for it any time to come
 * is one of before. Somebody may still hold a lease that counts as over so. Its token then tells him that he lost it, as after any lease that ran out.
 */
export function leaseDueAtSql(lease: string, longestWait: string, now: string): string {
  const at = `coalesce(${lease}.next_attempt_at, ${lease}.lease_expires_at)`;
  return `CASE WHEN ${at} > ${now} AND (${lease}.attempt_count = 0 OR ${at} > ${now} + ${longestWait}) THEN to_timestamp(0) ELSE ${at} END`;
}
