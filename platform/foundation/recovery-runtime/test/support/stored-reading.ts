/** Readings of single instances as a recovery Worker stores them, for the tests of the modules whose parts they have. */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";

import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { foundInstance, PostgresqlInstanceLookRepository, PostgresqlRecoveryLeaseStore, storeReading } from "@bpmn-lean/platform-recovery-runtime";
import type { InstancePart } from "@bpmn-lean/platform-recovery-runtime";

import { recordLook } from "./record-look.ts";

/** Empties the readings with everything that hangs on them, and the looks at the engine's list. */
export const emptyReadings = "TRUNCATE bpmn_platform.instance_look, bpmn_platform.instance_readings, bpmn_platform.engine_silence CASCADE";

const family = "test.reading";

/**
 * Begins a reading of the instance with the parts that `prepare` makes, and returns what stores it, which a test may do later. As in a
 * Worker the reading is under a lease, which the next one takes over as if its time had passed, and without its lease it stores nothing.
 */
export async function beginReading(runtime: PostgresqlRuntime, processInstanceId: string, prepare: () => Promise<readonly InstancePart[]>): Promise<() => Promise<void>> {
  const leases = new PostgresqlRecoveryLeaseStore(runtime);
  const itemKey = Buffer.from(processInstanceId);
  await leases.enqueueCandidates({ family, candidateKeys: [itemKey], sparesAbandoned: true });
  await runtime.query({
    text: "UPDATE bpmn_platform.recovery_leases SET lease_expires_at = clock_timestamp() - interval '1 second' WHERE family = $1 AND item_key = $2 AND state = 'leased'",
    values: [family, itemKey],
  });
  const lease = await leases.claimFirst({
    family, itemKeys: [itemKey], firstAttempt: false, leaseToken: randomUUID(), workerId: Buffer.from("test"), leaseDurationMs: 60_000,
  });
  if (lease === null) return assert.fail(`${processInstanceId} is under no lease`);
  const { nowEpochMs, listedMark, actionHeads } = await foundInstance(runtime, processInstanceId);
  const parts = await prepare();
  return async () => {
    await leases.complete(lease, async (session) => {
      await storeReading(session, { processInstanceId, readAtEpochMs: nowEpochMs, mark: "run:1", listedMark, lookAgainAtEpochMs: null, actionHeads }, parts, parts.every(({ isWhole }) => isWhole));
    });
  };
}

/** A look at a list that shows every instance as it was read last. */
export async function lookAtList(runtime: PostgresqlRuntime): Promise<void> {
  const { rows } = await runtime.query({ text: "SELECT process_instance_id, read_mark FROM bpmn_platform.instance_readings WHERE read_mark IS NOT NULL" });
  const { beganAtEpochMs, nowEpochMs } = await new PostgresqlInstanceLookRepository(runtime).read();
  assert.equal(await recordLook(runtime, beganAtEpochMs, {
    beganAtEpochMs: nowEpochMs, endedAtEpochMs: nowEpochMs, restsUntilEpochMs: nowEpochMs + 5_000,
    listed: rows.map(({ process_instance_id: id, read_mark: mark }) => ({ processInstanceId: Buffer.from(id as Uint8Array).toString(), mark: String(mark), listedAtEpochMs: nowEpochMs })),
  }), true);
}
