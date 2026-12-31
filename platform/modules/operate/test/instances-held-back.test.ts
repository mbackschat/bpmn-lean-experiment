/** Instances that the start of the local server holds back, in every list that names instances by itself: the record can be read there and is not the one to trust. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import type { DiagnosedFailure } from "@bpmn-lean/platform-contracts";
import { ProcessInstanceIdentityIntegrityError, SqliteStepStatisticsRepository } from "@bpmn-lean/platform-operate";

import { mistake } from "../../../contracts/test/support/mistaken-decoder.ts";
import { knownEngine } from "./support/engine-population-repository-contract.ts";
import { day, hour, write } from "./support/instance-release-repository-contract.ts";
import { sqliteInstanceReleaseStore } from "./support/sqlite-instance-release-store.ts";

const told = (failures: readonly DiagnosedFailure[] | undefined) => failures?.map(({ diagnosis, processInstanceId }) => [diagnosis, processInstanceId]).toSorted();
const names = (instances: readonly Readonly<{ processInstanceId: string }>[]) => instances.map(({ processInstanceId }) => processInstanceId).toSorted();

test("an instance held back at the start is counted without its name in the lists of releases, gaps and stops, and no release takes it", async (t) => {
  const { store, databaseFile, instances, occurrences, ask } = sqliteInstanceReleaseStore();
  const statistics = new SqliteStepStatisticsRepository(databaseFile, 5_000, instances);
  t.after(() => { statistics.close(); });
  const { repository } = store;
  const now = await store.now();
  await store.engine({ ...knownEngine, sameSinceEpochMs: now - 2 * hour });
  for (const id of ["sound", "contradicts", "mistaken"]) {
    await store.register(id);
    await store.unknown(id, now - 2 * hour, null);
  }
  instances.refuse("contradicts", new ProcessInstanceIdentityIntegrityError("contradicts"));
  instances.refuse("mistaken", mistake);
  const leftOut = (damaged: FailureDiagnosis) => [[damaged, "contradicts"], [FailureDiagnosis.RecordNotUnderstood, "mistaken"]].toSorted();

  const { unknown, instances: offered, unreadable } = await repository.read(day);
  assert.deepEqual([unknown, names(offered.map(({ instance }) => instance)), told(unreadable)], [3, ["sound"], leftOut(FailureDiagnosis.InstanceIdentityUnreadable)]);
  for (const id of ["contradicts", "mistaken"]) {
    assert.deepEqual([...(await repository.held([id])).readings], [[id, { kind: "unreadable" }]]);
    assert.deepEqual(await repository.release(write(["sound", id])), { kind: "refused", refused: { reason: "unknownInstancesChanged", changed: [{ processInstanceId: id, why: "unreadable" }] } });
  }
  assert.equal((await repository.release(write(["sound"]))).kind, "released");

  const [release] = ask("SELECT release_id FROM released_instances");
  for (const id of ["contradicts", "mistaken"]) ask("INSERT INTO released_instances VALUES (?, ?, 'expected', 1, NULL, 1, NULL)", id, release!.release_id!);
  ask("UPDATE released_instances SET running_since_epoch_ms = 1");
  for (const id of ["sound", "contradicts", "mistaken"]) {
    ask("INSERT INTO execution_history_gaps VALUES (?, 0, 1, 1, 0)", id);
    ask("INSERT INTO noticed_stops VALUES (?, 1)", id);
    ask("INSERT OR IGNORE INTO execution_publications (process_instance_id, identity_json, status, head_revision) VALUES (?, '{}', 'healthy', 0)", id);
  }
  const { runningAgain } = await repository.read(day);
  for (const { count, first, damaged } of [runningAgain, await occurrences.listWithGap()]) {
    assert.deepEqual([count, names(first), told(damaged)], [3, ["sound"], leftOut(FailureDiagnosis.InstanceRecordDamaged)]);
  }
  const { count, named, damaged } = await statistics.stoppedInstances();
  assert.deepEqual([count, names(named.map(({ instance }) => instance)), told(damaged)], [3, ["sound"], leftOut(FailureDiagnosis.InstanceRecordDamaged)]);
});
