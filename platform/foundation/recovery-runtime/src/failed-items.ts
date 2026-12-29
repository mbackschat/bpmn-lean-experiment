import { recoveryBounds } from "./recovery-contracts.js";
import { unrecoverableKeyMark } from "./unrecoverable-key.js";

/**
 * A SELECT of the `item_key` of the items of `family` that were given up for good, at most `limit` of them, over the index
 * that finds them. `family` is a constant of the module that owns it and never comes from outside.
 */
export function failedItemsSql(family: string, limit: number): string {
  return `${failed(family)} LIMIT ${limit}`;
}

/** A condition that holds where the item with the key `itemKey`, an expression in SQL, was given up for good. */
export function isFailedItemSql(family: string, itemKey: string): string {
  return `EXISTS (${failed(family)} AND item_key = ${itemKey})`;
}

/**
 * A condition that holds where an attempt at the item with the key `itemKey` settled nothing and is over: it was given up or
 * put back, or more than one has ended with its Worker. Such an item may never be settled, so nothing else may wait for it.
 * One Worker that ended says nothing of its item, which another one takes as soon as the lease has run out.
 *
 * It holds too, without any attempt, for a key that names no lease (`RecoveryCandidatePager`): the item is given up under
 * another key, so no lease here would ever tell it. `itemKey` is never empty, for the tables of the items refuse that.
 */
export function isUnsettledItemSql(family: string, itemKey: string): string {
  return `(get_byte(${itemKey}, 0) = ${String(unrecoverableKeyMark)} OR octet_length(${itemKey}) > ${String(recoveryBounds.itemKeyBytes)} OR EXISTS (
    SELECT 1 FROM bpmn_platform.recovery_leases AS attempted
    WHERE attempted.family = '${family}' AND attempted.item_key = ${itemKey} AND (
      attempted.state = 'failed'
      OR (attempted.state = 'ready' AND attempted.attempt_count > 0)
      OR (attempted.lease_expires_at <= clock_timestamp() AND attempted.attempt_count > 1)
    )
  ))`;
}

function failed(family: string): string {
  return `SELECT item_key FROM bpmn_platform.recovery_leases WHERE family = '${family}' AND state = 'failed'`;
}
