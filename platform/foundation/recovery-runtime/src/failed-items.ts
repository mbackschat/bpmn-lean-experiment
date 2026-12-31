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

function failed(family: string): string {
  return `SELECT item_key FROM bpmn_platform.recovery_leases WHERE family = '${family}' AND state = 'failed'`;
}
