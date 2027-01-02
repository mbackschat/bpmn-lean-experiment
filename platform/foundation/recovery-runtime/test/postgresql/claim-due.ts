import { RecoveryQueue } from "@bpmn-lean/platform-recovery-runtime";
import type { RecoveryLease, RecoveryLeaseStore, RecoveryQueueOptions } from "@bpmn-lean/platform-recovery-runtime";

/** Leases at most `batchSize` of the due candidates one after the other, as one batch of a recovery loop does. */
export async function claimDue(
  store: RecoveryLeaseStore,
  { candidateKeys, batchSize, ...options }: RecoveryQueueOptions & Readonly<{ candidateKeys: readonly Uint8Array[]; batchSize: number }>,
): Promise<readonly RecoveryLease[]> {
  const queue = await RecoveryQueue.open(store, { ...options, workerId: Uint8Array.from(options.workerId) }, candidateKeys);
  const leases: RecoveryLease[] = [];
  for (let lease = await queue.claim(); lease !== null; lease = leases.length < batchSize ? await queue.claim() : null) leases.push(lease);
  return leases;
}
