import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";

/**
 * Runs `remove`, which takes the item's own row away and answers whether it did, and then deletes the item's lease row.
 * Nobody else would: one given up for good stays, and an item that has the same key later would never be claimed. A Worker
 * that holds the lease finds it lost.
 *
 * The lease row is locked first, as a Worker locks it before the item's own row, so where there is one the two never wait for each
 * other. An item that no Worker claimed yet has none, and one that claims it just then can still meet the removal in a deadlock,
 * which PostgreSQL ends by failing one of the two: the Worker asks again, and a removal that failed changed nothing and can be repeated.
 */
export async function removeRecoveryItem(
  session: PostgresqlSession,
  { family, itemKey }: Readonly<{ family: string; itemKey: Uint8Array }>,
  remove: () => Promise<boolean>,
): Promise<boolean> {
  const values = [family, Buffer.from(itemKey)];
  await session.query({
    text: "SELECT state FROM bpmn_platform.recovery_leases WHERE family = $1 AND item_key = $2 FOR UPDATE",
    values,
  });
  if (!await remove()) return false;
  await session.query({ text: "DELETE FROM bpmn_platform.recovery_leases WHERE family = $1 AND item_key = $2", values });
  return true;
}
