import { longestBackoffMs } from "./recovery-backoff.js";

/**
 * How many items whose last attempt had no answer a family's list of them finds in one look (`RecoveryShares.listUnsettled`). After an outage of the
 * engine they fill all places, and looks are 250 ms apart.
 */
export const unansweredAtOnce = 32;

/**
 * What `text` finds as `candidate_key`, without the items that `family` has an attempt at under way, or that the last one of settled nothing of: those
 * wait for their pause in their lease, and `unansweredItemsSql` has them.
 */
export function withoutAttemptSql(text: string, family: string): string {
  return `SELECT candidate_key FROM (${text}) AS found WHERE (
    SELECT lease.item_key FROM bpmn_platform.recovery_leases AS lease WHERE lease.family = '${family}' AND lease.item_key = found.candidate_key AND lease.attempt_count > 0
  ) IS NULL`;
}

export const milliseconds = (ms: number): string => `interval '${String(ms)} milliseconds'`;

/**
 * The items of `family` whose last attempt settled nothing and whose pause, or the lease of a Worker that ended, is over, the longest first.
 * `isOpen` is a condition over the row `lease`: only an item that meets it is still to be settled. The limit is `$1`. `longestWaitMs` is how far
 * ahead the time of a lease row can be (`longestLeaseWaitMs`).
 */
export function unansweredItemsSql(family: string, isOpen: string, longestWaitMs: number = longestBackoffMs): string {
  // Each part follows `recovery_leases_tried_idx`, which holds none of those that were listed and never tried: while the engine answers nobody, they
  // gather by the thousand. In that index a row has only one of the two times. Sorted by one of them alone, a part would not follow it:
  // PostgreSQL does not see that an index is in the order of its next column where this one is NULL.
  // The family is given as a list. PostgreSQL then takes it to have more rows than one state of it has, also while the table was last
  // analyzed almost empty, as it mostly is, and so follows that index and not the primary key, by which it would read every lease of the family.
  // What is from before the clock was put back stands at the other end of the index, so it is looked for by itself (`leaseDueAtSql`).
  const part = (name: string, state: string, at: string, other: string, since: string, isOver: string): string => `SELECT candidate_key, since FROM (
    SELECT lease.item_key AS candidate_key, ${since} AS since FROM bpmn_platform.recovery_leases AS lease
    WHERE lease.family = ANY ((SELECT ARRAY['${family}'])::text[]) AND lease.state = '${state}' AND lease.${other} IS NULL AND lease.${at} ${isOver} AND lease.attempt_count > 0 AND ${isOpen}
    ORDER BY lease.family, lease.state, lease.next_attempt_at, lease.lease_expires_at LIMIT $1
  ) AS ${name}`;
  const parts = ([["ready", "next_attempt_at", "lease_expires_at"], ["leased", "lease_expires_at", "next_attempt_at"]] as const).flatMap(([state, at, other]) => [
    part(state, state, at, other, `lease.${at}`, "<= statement_timestamp()"),
    part(`${state}_before`, state, at, other, "to_timestamp(0)", `> statement_timestamp() + ${milliseconds(longestWaitMs)}`),
  ]);
  return `SELECT candidate_key FROM (${parts.reduce((all, each) => `${all} UNION ALL ${each}`)}) AS unsettled ORDER BY since LIMIT $1`;
}
