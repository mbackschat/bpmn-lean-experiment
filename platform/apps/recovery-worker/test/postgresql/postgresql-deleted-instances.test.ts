/** Deleted instances as `deleted-instances-contract.ts` asks, over the real database, and in the numbers of the page Incidents. */
import assert from "node:assert/strict";
import { after, before, beforeEach, test } from "node:test";

import { PostgresqlInstanceReleaseRepository, readPostgresqlHistoryLosses, readPostgresqlStoppedInstances } from "@bpmn-lean/platform-operate";

import { migratedDatabase } from "../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { deletedInstancesContract } from "../support/deleted-instances-contract.ts";
import { emptyTables, openLists } from "../support/open-lists.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;

if (baseUrl === undefined) {
  test("the deleted instances require the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const database = migratedDatabase(baseUrl, "deleted-instances");
  const { runtime } = database;
  before(async () => { await database.createMigrated(); });
  after(async () => { await database.drop(); });
  beforeEach(async () => { await runtime.query({ text: emptyTables }); });
  for (const [name, exercise] of Object.entries(deletedInstancesContract)) test(name, async () => { await exercise(runtime, ", deleted_at_epoch_ms = 1"); });

  test("a deleted instance counts neither among the stopped ones nor among the lost histories, and nobody can release it", async () => {
    const p = openLists(runtime);
    await p.start("gone", "kept");
    for (const id of ["gone", "kept"]) {
      p.engine.histories.set(id, "late");
      p.engine.stepsMade(id, 4);
    }
    await p.turn();
    await runtime.query({ text: "UPDATE bpmn_platform.operate_execution_publications SET current_stopped = 'stoppedByEngine', stop_noticed_at_epoch_ms = 1" });
    await runtime.query({ text: "INSERT INTO bpmn_platform.operate_history_faults (process_instance_id, part, code, evidence) SELECT process_instance_id, 'steps', 'test', 'test'::bytea FROM bpmn_platform.operate_process_instances" });
    const releases = new PostgresqlInstanceReleaseRepository(runtime);
    const numbers = async () => {
      const { withGap, recovery } = await readPostgresqlHistoryLosses(runtime, 60_000);
      const stopped = await readPostgresqlStoppedInstances(runtime);
      const { readings } = await releases.held(["gone", "kept"]);
      return [withGap.count, withGap.first.length, recovery.givenUp.count, recovery.givenUp.first.length, stopped.count, stopped.named.length, [...readings.keys()].toSorted()];
    };
    assert.deepEqual(await numbers(), [2, 2, 2, 2, 2, 2, ["gone", "kept"]]);
    await runtime.query({ text: "UPDATE bpmn_platform.operate_process_instances SET observation = 'deleted', deleted_at_epoch_ms = 1 WHERE process_instance_id = 'gone'::bytea" });
    assert.deepEqual(await numbers(), [1, 1, 1, 1, 1, 1, ["kept"]]);
    assert.deepEqual((await p.operate.search({ limit: 10 })).map(({ instance }) => instance.processInstanceId), ["kept"]);
    assert.deepEqual(await p.operate.search({ limit: 10, processInstanceId: "gone" }), []);
    await releases.noteUnknown(["gone"]);
    assert.deepEqual(await releases.givenUp(10), []);
  });
}
