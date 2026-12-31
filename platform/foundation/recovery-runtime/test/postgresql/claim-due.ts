import { RecoveryQueue } from "@bpmn-lean/platform-recovery-runtime";
import type { RecoveryLease, RecoveryLeaseStore, RecoveryQueueOptions } from "@bpmn-lean/platform-recovery-runtime";

/** Leases at most `batchSize` of the due candidates one after the other, as one batch of a recovery loop does. */
export async function claimDue(
  store: RecoveryLeaseStore,
  { candidateKeys, batchSize, backlog, turn = false, ...options }: RecoveryQueueOptions & Readonly<{
    candidateKeys: readonly Uint8Array[]; batchSize: number; backlog?: readonly Uint8Array[]; turn?: boolean;
  }>,
): Promise<readonly RecoveryLease[]> {
  const queue = await RecoveryQueue.open(store, { ...options, workerId: Uint8Array.from(options.workerId) },
    { keys: candidateKeys, ...(backlog === undefined ? {} : { backlog }) });
  const leases: RecoveryLease[] = [];
  for (let claimed = await queue.claim(turn); claimed !== null; claimed = leases.length < batchSize ? await queue.claim(turn) : null) leases.push(claimed.lease);
  return leases;
}
