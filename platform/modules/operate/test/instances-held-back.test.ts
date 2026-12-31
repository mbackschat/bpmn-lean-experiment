/** Instances that the start of the local server holds back, in every list that names instances by itself: the record can be read there and is not the one to trust. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import type { DiagnosedFailure } from "@bpmn-lean/platform-contracts";
import { ProcessInstanceIdentityIntegrityError, SqliteStepStatisticsRepository } from "@bpmn-lean/platform-operate";

import { mistake } from "../../../contracts/test/support/mistaken-decoder.ts";
import { knownEngine } from "./support/engine-population-repository-contract.ts";
import { registration } from "./execution-publication-fixture.ts";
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

test("the step metrics of each version that a held-back instance may belong to are refused with its reason, and those of the others are not", async (t) => {
  const { store, databaseFile, instances, ask } = sqliteInstanceReleaseStore();
  const statistics = new SqliteStepStatisticsRepository(databaseFile, 5_000, instances);
  t.after(() => { statistics.close(); });
  const version = (number: number) => ({ ...registration.instance.definition, version: number });
  const counted = async (number: number) => {
    const { totals, open } = await statistics.cut(version(number));
    return [totals.instances, names(open.map(({ instance }) => instance))];
  };
  for (const [id, number] of [["first", 1], ["second", 1], ["moved", 2], ["other", 3], ["waiting", 4]] as const) await store.register(id, number);
  for (const id of ["first", "second"]) await store.observe(id, "finished");
  const contradicts = new ProcessInstanceIdentityIntegrityError("contradicts");
  instances.refuse("first", contradicts, [version(1), version(1)]);
  assert.deepEqual([await counted(1), await counted(2), await counted(3)], [[2, []], [0, ["moved"]], [0, ["other"]]], "all name one version for the first, and it is counted there");

  instances.refuse("moved", contradicts, [version(1), version(2)]);
  for (const number of [1, 2]) await assert.rejects(statistics.cut(version(number)), ({ cause }: Error) => cause === contradicts);
  assert.deepEqual(await counted(3), [0, ["other"]]);

  await store.register("cut", 7);
  ask("UPDATE process_instances SET public_identity_json = '{' WHERE process_instance_id = ?", "cut");
  assert.deepEqual(await counted(8), [0, []], "the record itself names no version but in its columns");
  instances.refuse("cut", contradicts, [version(8)]);
  for (const number of [7, 8]) await assert.rejects(statistics.cut(version(number)), ({ cause }: Error) => cause === contradicts);

  instances.refuse("never recorded", mistake, [version(3)]);
  await assert.rejects(statistics.cut(version(3)), mistake);

  await store.close("waiting");
  ask("UPDATE process_instances SET public_identity_json = replace(public_identity_json, '\"version\":4', '\"version\":5')");
  for (const number of [4, 5]) await assert.rejects(statistics.cut(version(number)), { name: "ProcessInstanceStoredValueError" }, "its record names two versions");
  assert.deepEqual(await counted(6), [0, []]);
});

test("a held-back instance that ended is not added to the step metrics of its version", async (t) => {
  const { store, databaseFile, instances, ask } = sqliteInstanceReleaseStore();
  const statistics = new SqliteStepStatisticsRepository(databaseFile, 5_000, instances);
  t.after(() => { statistics.close(); });
  const { definition } = registration.instance;
  await store.register("held");
  await store.observe("held", "finished");
  await store.close("held");
  for (const table of ["step_contributions", "step_population_totals", "step_totals"]) ask(`DELETE FROM ${table}`);
  instances.refuse("held", mistake, [definition]);
  await assert.rejects(statistics.cut(definition), mistake);
});
