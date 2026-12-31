/** Readings of single instances as a recovery Worker stores them, for the tests of the modules whose parts they have. */
import assert from "node:assert/strict";

import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { foundInstance, PostgresqlInstanceLookRepository, storeReading } from "@bpmn-lean/platform-recovery-runtime";
import type { InstancePart } from "@bpmn-lean/platform-recovery-runtime";

/** Empties the readings with everything that hangs on them, and the looks at the engine's list. */
export const emptyReadings = "TRUNCATE bpmn_platform.instance_look, bpmn_platform.instance_readings, bpmn_platform.engine_silence CASCADE";

/** Begins a reading of the instance with the parts that `prepare` makes, and returns what stores it, which a test may do later. */
export async function beginReading(runtime: PostgresqlRuntime, processInstanceId: string, prepare: () => Promise<readonly InstancePart[]>): Promise<() => Promise<void>> {
  const { nowEpochMs, listedMark, actionHeads } = await foundInstance(runtime, processInstanceId);
  const parts = await prepare();
  return async () => {
    await runtime.transaction(async (session) => {
      await storeReading(session, { processInstanceId, readAtEpochMs: nowEpochMs, mark: "run:1", listedMark, lookAgainAtEpochMs: null, actionHeads }, parts, parts.every(({ isWhole }) => isWhole));
    });
  };
}

/** A look at a list that shows every instance as it was read last. */
export async function lookAtList(runtime: PostgresqlRuntime): Promise<void> {
  const { rows } = await runtime.query({ text: "SELECT process_instance_id, read_mark FROM bpmn_platform.instance_readings WHERE read_mark IS NOT NULL" });
  const looks = new PostgresqlInstanceLookRepository(runtime);
  const { beganAtEpochMs, nowEpochMs } = await looks.read();
  assert.equal(await looks.write(beganAtEpochMs, {
    beganAtEpochMs: nowEpochMs, endedAtEpochMs: nowEpochMs, restsUntilEpochMs: nowEpochMs + 5_000,
    listed: rows.map(({ process_instance_id: id, read_mark: mark }) => ({ processInstanceId: Buffer.from(id as Uint8Array).toString(), mark: String(mark), listedAtEpochMs: nowEpochMs })),
  }), true);
}
