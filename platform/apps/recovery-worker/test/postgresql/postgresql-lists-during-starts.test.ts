/** What both shared lists tell while instances start: they stay readable, name what they lack, and grow old as before. */
import assert from "node:assert/strict";
import { after, before, beforeEach, test } from "node:test";

import { migratedDatabase } from "../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { snapshotLists } from "./support/snapshot-lists.ts";
import type { SnapshotList as List } from "./support/snapshot-lists.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;

if (baseUrl === undefined) {
  test("the lists during starts require the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const { runtime, create, migrate, drop } = migratedDatabase(baseUrl, "lists-during-starts");
  const { start, lists, turn } = snapshotLists(runtime);

  before(async () => {
    await create();
    await migrate();
  });
  after(drop);
  beforeEach(async () => {
    await runtime.query({
      text: `
        TRUNCATE bpmn_platform.operate_process_instances, bpmn_platform.operate_incident_snapshot_control,
          bpmn_platform.operate_incident_snapshot_generations, bpmn_platform.work_processes, bpmn_platform.work_snapshot_control,
          bpmn_platform.work_snapshot_generations, bpmn_platform.recovery_leases CASCADE;
        INSERT INTO bpmn_platform.operate_incident_snapshot_control (singleton, population_head, next_generation) VALUES (true, 0, 1);
        INSERT INTO bpmn_platform.work_snapshot_control (singleton, population_head, next_generation) VALUES (true, 0, 1)
      `,
    });
  });

  const answer = async (list: List, keys: readonly Uint8Array[]) => {
    for (const key of keys) {
      const result = await list.prepare(key);
      assert.ok("apply" in result && result.apply !== undefined);
      await runtime.transaction(result.apply);
    }
  };
  /** The instances with an entry, and those that the list lacks, each of which must be one that was not read yet. */
  const read = async (list: List) => {
    const { told, unread, from } = await list.read();
    for (const { cause, sinceEpochMs } of unread) assert.deepEqual([cause, sinceEpochMs], ["notReadYet", from], list.name);
    return { told: told.toSorted(), missing: unread.map(({ hostingInstance }) => hostingInstance.processInstanceId).toSorted(), from };
  };
  const names = async (list: List) => {
    const { told, missing } = await read(list);
    return [told, missing];
  };
  /** Moves every stored time of the list back, which is what its statement sees when time passes. */
  const pass = async ({ tables }: List, milliseconds: number) => {
    await runtime.query({
      text: `UPDATE ${tables.generations} SET completed_at = completed_at - ($1::bigint * interval '1 millisecond'), observed_after_at = observed_after_at - ($1::bigint * interval '1 millisecond')`,
      values: [milliseconds],
    });
    await runtime.query({ text: `UPDATE ${tables.items} SET observed_at = observed_at - ($1::bigint * interval '1 millisecond')`, values: [milliseconds] });
  };

  for (const index of [0, 1] as const) {
    const list = lists()[index];

    test(`${list.name}: whoever starts while the list is read or after it is named until it is read, and one that ended by then is not`, async () => {
      await start("old");
      await turn(list);
      assert.deepEqual(await names(list), [["old"], []]);
      await start("during");
      assert.deepEqual(await names(list), [["old"], ["during"]]);
      const asked = await list.list();
      assert.equal(asked.length, 2);
      await start("after", "ended");
      await list.end("ended");
      assert.deepEqual(await names(list), [["old"], ["after", "during"]]);
      await answer(list, asked);
      assert.deepEqual(await names(list), [["during", "old"], ["after"]]);
      await turn(list);
      assert.deepEqual(await names(list), [["after", "during", "old"], []]);
    });

    test(`${list.name}: a reading that never ends leaves the list, which says from its age on how old it is, and further starts do not renew it`, async () => {
      await start("old");
      await turn(list);
      await start("new");
      assert.equal((await list.list()).length, 2);
      await pass(list, 30_000);
      assert.deepEqual(await names(list), [["old"], ["new"]]);
      await pass(list, 31_000);
      const { from, aged } = await list.read();
      assert.deepEqual([aged?.processInstances, aged?.ofProcessInstances, aged?.oldestEpochMs], [1, 2, from]);
      await start("newer");
      assert.deepEqual(await names(list), [["old"], ["new", "newer"]]);
      const later = await list.read();
      assert.deepEqual([later.aged?.oldestEpochMs, later.aged?.ofProcessInstances], [from, 3]);
    });

    test(`${list.name}: where nothing was open for long, the first start leaves the list readable, and its age counts from then`, async () => {
      await start("ended");
      await list.end("ended");
      await turn(list);
      await pass(list, 3_600_000);
      assert.deepEqual(await names(list), [[], []]);
      await start("first");
      const { missing, from } = await read(list);
      assert.deepEqual(missing, ["first"]);
      await start("second");
      const again = await read(list);
      assert.deepEqual([again.missing, again.from], [["first", "second"], from]);
      await pass(list, 61_000);
      assert.equal((await read(list)).from, from - 61_000);
      await turn(list);
      assert.deepEqual(await names(list), [["first", "second"], []]);
    });

    test(`${list.name}: starts that come faster than they are read leave the list readable, and its age moves on`, async () => {
      await start("old");
      await turn(list);
      let { from } = await read(list);
      for (let round = 1; round <= 5; round += 1) {
        await runtime.query({ text: "SELECT pg_sleep(0.005)" });
        await start(`early-${String(round)}`);
        const asked = await list.list();
        await start(`late-${String(round)}`);
        for (const key of asked) {
          await read(list);
          await answer(list, [key]);
        }
        const now = await read(list);
        assert.deepEqual(now.missing, [`late-${String(round)}`]);
        assert.equal(now.told.length, 2 * round);
        assert.ok(now.from > from, "a list that is read again is younger");
        from = now.from;
      }
    });
  }
}
