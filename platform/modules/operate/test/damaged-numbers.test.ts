/** Stored numbers and times that nobody can use, some of them larger than any number that SQLite's driver gives: each leaves out its own entry of a local list and no other. */
import assert from "node:assert/strict";
import type { SQLInputValue } from "node:sqlite";
import { test } from "node:test";

import { FailureDiagnosis, maximumNamedStoppedInstances } from "@bpmn-lean/platform-contracts";
import type { DiagnosedFailure } from "@bpmn-lean/platform-contracts";
import { readPostgresqlStoppedInstances, SqliteStepStatisticsRepository, stoppedInstancesPosition } from "@bpmn-lean/platform-operate";

import { registration } from "./execution-publication-fixture.ts";
import { day, hour, releaseId } from "./support/instance-release-repository-contract.ts";
import { sqliteInstanceReleaseStore } from "./support/sqlite-instance-release-store.ts";

const noNumber = 2n ** 60n;
const noDate = Date.UTC(9999, 11, 31, 23, 59, 59, 999) + 1;
const releases = { damaged: releaseId(1), sound: releaseId(2) };
const told = (failures: readonly DiagnosedFailure[] | undefined) => failures?.map(({ diagnosis, processInstanceId, entry }) => [diagnosis, processInstanceId ?? entry?.releaseId]);

async function population() {
  const local = sqliteInstanceReleaseStore();
  const { store, databaseFile, ask, instances } = local;
  const statistics = new SqliteStepStatisticsRepository(databaseFile);
  const now = await store.now();
  for (const id of ["damaged", "sound"] as const) {
    await store.register(id);
    await store.unknown(id, now - 2 * hour, null);
    ask("INSERT INTO noticed_stops VALUES (?, 1)", id);
    ask("INSERT INTO execution_publications (process_instance_id, identity_json, status, head_revision) VALUES (?, '{}', 'healthy', 0)", id);
    ask("INSERT INTO instance_releases VALUES (?, 'operator', 1, 'run-1', 0, 1)", releases[id]);
  }
  const set = (table: string, column: string, value: SQLInputValue) => {
    if (table === "instance_releases") ask(`UPDATE instance_releases SET ${column} = ? WHERE release_id = ?`, value, releases.damaged);
    else ask(`UPDATE ${table} SET ${column} = ? WHERE process_instance_id = 'damaged'`, value);
  };
  return { ...local, statistics, set, instances, repository: store.repository };
}

test("a version that no number holds leaves out its instance in the lists of instances and among the unknown ones", async () => {
  const { instances, repository, statistics, set } = await population();
  set("process_instances", "definition_version", noNumber);
  assert.deepEqual((await instances.listNonclosed(10)).map(({ instance }) => instance.processInstanceId), ["sound"]);
  assert.deepEqual((await instances.listUnreadable()).map(({ processInstanceId }) => processInstanceId), ["damaged"]);
  assert.deepEqual(instances.listOpenOrBegunAfter(0).map(({ instance }) => instance.processInstanceId), ["sound"]);
  assert.ok((await instances.replayConfirmed({ instance: { ...registration.instance, processInstanceId: "damaged" }, locator: registration.locator }))?.damage, "the start goes on");
  const passedOver: string[] = [];
  const { processId, version } = registration.instance.definition;
  for (const query of [{}, { processId, version }]) {
    assert.deepEqual((await instances.search({ ...query, limit: 10 }, ({ processInstanceId }) => { passedOver.push(processInstanceId); })).map(({ instance }) => instance.processInstanceId), ["sound"]);
  }
  assert.deepEqual(passedOver, ["damaged", "damaged"]);
  const { instances: unknown, unreadable } = await repository.read(day);
  assert.deepEqual([unknown.map(({ instance }) => instance.processInstanceId), told(unreadable)], [["sound"], [[FailureDiagnosis.InstanceIdentityUnreadable, "damaged"]]]);
  assert.deepEqual([...(await repository.held(["damaged"])).readings], [["damaged", { kind: "unreadable" }]]);
  statistics.close();
});

test("a time that is none leaves out its stop, its unknown instance or its release", async () => {
  const { repository, statistics, set } = await population();
  for (const value of [noNumber, noDate]) {
    set("noticed_stops", "noticed_at_epoch_ms", value);
    set("engine_readings", "unknown_since_epoch_ms", value);
    set("instance_releases", "recorded_at_epoch_ms", value);
    const { count, named, damaged } = await statistics.stoppedInstances();
    assert.deepEqual([count, named.map(({ instance }) => instance.processInstanceId), told(damaged)], [2, ["sound"], [[FailureDiagnosis.InstanceRecordDamaged, "damaged"]]], String(value));
    const { instances, unreadable, releases: readable, unreadableReleases } = await repository.read(day);
    assert.deepEqual([instances.map(({ instance }) => instance.processInstanceId), told(unreadable)], [["sound"], [[FailureDiagnosis.InstanceIdentityUnreadable, "damaged"]]], String(value));
    assert.deepEqual([readable.map(({ releaseId: id }) => id), told(unreadableReleases)], [[releases.sound], [[FailureDiagnosis.InstanceReleaseDamaged, releases.damaged]]], String(value));
  }
  statistics.close();
});

test("PostgreSQL's stop at a time that is none leaves out itself, and the next answer goes on behind the last sound one", async () => {
  const row = (id: string, noticed_at: string) => ({
    stopped_count: "300", process_instance_id: Buffer.from(id), public_identity_json: JSON.stringify({ ...registration.instance, processInstanceId: id }), stopped: "endedOutsideEngine", stop_reason: null, noticed_at,
  });
  const read = async (...rows: readonly object[]) => await readPostgresqlStoppedInstances({ query: async () => ({ rows, rowCount: rows.length }) } as never);
  for (const time of ["-1", String(noNumber), String(noDate)]) {
    const { named, damaged } = await read(row("damaged", time), row("sound", "5"));
    assert.deepEqual([named.map(({ instance }) => instance.processInstanceId), told(damaged)], [["sound"], [[FailureDiagnosis.InstanceRecordDamaged, "damaged"]]], time);
  }
  const sound = Array.from({ length: maximumNamedStoppedInstances }, (_, index) => row(`sound-${String(index)}`, "5"));
  const { nextCursor } = await read(...sound.slice(1), row("damaged", "-1"), row("behind", "-1"));
  assert.deepEqual(stoppedInstancesPosition(nextCursor!), { noticedAtEpochMs: 5, processInstanceId: `sound-${String(maximumNamedStoppedInstances - 1)}` });
});
