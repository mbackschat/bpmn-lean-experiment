/** The life of the snapshot rows of both lists over many rounds: which are written, which are deleted, and what a reader sees of it. */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { after, afterEach, before, beforeEach, test } from "node:test";
import { setTimeout as delay } from "node:timers/promises";

import { unansweredGraceMs } from "@bpmn-lean/platform-operate";
import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import {
  deleteReplacedSnapshots,
  PostgresqlRecoveryLeaseStore,
  RecoveryLoop,
  replacedSnapshotRows,
} from "@bpmn-lean/platform-recovery-runtime";

import { seedInPortions } from "../../../../foundation/postgresql-runtime/test/support/seed-in-portions.ts";
import { migratedDatabase } from "../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { snapshotLists } from "./support/snapshot-lists.ts";
import type { SnapshotList as List } from "./support/snapshot-lists.ts";
import { claimDue } from "../../../../foundation/recovery-runtime/test/postgresql/claim-due.ts";

const { handleReplacedSnapshots } = await import(new URL("../../dist/family-loops.js", import.meta.url).href) as
  typeof import("../../src/family-loops.ts");

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;

if (baseUrl === undefined) {
  test("replaced snapshots require the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const { runtime, create, migrate, drop } = migratedDatabase(baseUrl, "replaced-snapshots");
  const { start, lists, turn, round, rounds } = snapshotLists(runtime);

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

  const failures: unknown[] = [];
  afterEach(() => { assert.deepEqual(failures.splice(0), [], "no attempt of a cleaner failed"); });

  const clean = async ({ tables }: List, rows?: number) =>
    await runtime.transaction(async (session) => await deleteReplacedSnapshots(session, tables, rows));
  const cleanUp = async (list: List) => {
    let portions = 0;
    while (await clean(list) > 0) portions += 1;
    return portions;
  };
  /** The columns of a table but for `others`, as a SELECT lists them. */
  const columns = async (table: string, others: readonly string[]) => String((await runtime.query({
    text: "SELECT string_agg(quote_ident(column_name), ', ') AS names FROM information_schema.columns WHERE table_schema || '.' || table_name = $1 AND column_name <> ALL ($2::text[])",
    values: [table, others],
  })).rows[0]?.names);
  /** The worker's own loop over the family of one list. */
  const cleaner = (list: List, leaseDurationMs = 30_000) => new RecoveryLoop(new PostgresqlRecoveryLeaseStore(runtime), {
    family: `${list.name}.replaced`, workerId: Uint8Array.of(1), batchSize: 10, leaseDurationMs, itemDeadlineMs: leaseDurationMs - 1, retryDelayMs: 0,
    concurrency: 1, pollingDelayMs: 1, createLeaseToken: randomUUID, listCandidateKeys: list.replaced,
    handle: async (_lease, context) => await handleReplacedSnapshots(list.tables, context),
    reportFailure: (error) => { failures.push(error); },
  });

  test("a round has rows for the open instances alone, and once replaced it goes; the list stays the same", async () => {
    await start("a", "b", "c", "ended-1", "ended-2");
    for (const list of lists()) {
      for (const id of ["ended-1", "ended-2"]) await list.end(id);
      await turn(list);
      assert.deepEqual(await rounds(list), [{ generation: 1, state: "completed", closed: 2, items: 3, contents: 3 }], list.name);
      assert.deepEqual(await list.replaced(), [], "the first round replaced nothing");
      assert.deepEqual((await list.read()).told, ["a", "b", "c"]);

      await list.end("b");
      await round(list);
      await round(list);
      for (const table of ["contents", "items", "rounds"]) {
        assert.equal((await list.replaced()).length, 1, table);
        assert.deepEqual(await cleaner(list).runOnce(), { claimed: 1, completed: 1, retried: 0, permanentlyFailed: 0, leaseLost: 0, errors: 0 });
      }
      assert.deepEqual(await rounds(list), [{ generation: 3, state: "completed", closed: 3, items: 2, contents: 2 }], list.name);
      assert.deepEqual(await list.replaced(), []);
      assert.deepEqual((await list.read()).told, ["a", "c"]);
    }
  });

  test("the round being built and the marks of the complete one outlive the clean-up", async () => {
    await start("good", "silent");
    for (const list of lists()) {
      const since = async () => (await runtime.query({
        text: `SELECT generation::int AS generation, unread_cause, unread_since_at FROM ${list.tables.items} WHERE unread_cause IS NOT NULL ORDER BY generation`,
      })).rows;
      await round(list);
      await runtime.query({
        text: `UPDATE ${list.tables.items} SET unread_since_at = unread_since_at - ($1::bigint * interval '1 millisecond')`,
        values: [unansweredGraceMs + 1],
      });
      await list.list();
      assert.equal((await list.read()).unread.length, 1, list.name);
      const [first] = await since();
      assert.equal(first?.unread_cause, "unanswered");

      await round(list);
      await list.list();
      await runtime.query({ text: "SELECT pg_sleep(0.003)" });
      assert.equal((await list.list(1)).length, 2);
      assert.deepEqual((await rounds(list)).map(({ state }) => state), ["completed", "completed", "building"]);
      assert.equal(await cleanUp(list), 3);
      assert.deepEqual((await rounds(list)).map(({ generation, state }) => [generation, state]), [[2, "completed"], [3, "building"]]);
      assert.deepEqual((await since()).map((row) => row.unread_since_at), [first?.unread_since_at, first?.unread_since_at]);
      assert.deepEqual((await list.read()).told, ["good"]);
    }
  });

  test("an instance's silence that is noted after its round was replaced writes nothing there", async () => {
    await start("good", "silent");
    for (const list of lists()) {
      const places = async () => (await runtime.query({ text: `SELECT ctid::text AS place FROM ${list.tables.items} WHERE generation = 1 ORDER BY population_ordinal` })).rows;
      await round(list);
      await runtime.query({
        text: `UPDATE ${list.tables.items} SET unread_since_at = unread_since_at - ($1::bigint * interval '1 millisecond')`,
        values: [unansweredGraceMs + 1],
      });
      const asked = await list.list();
      assert.deepEqual([asked.length, (await rounds(list)).map(({ state }) => state)], [1, ["completed"]], list.name);
      const late = await list.prepare(asked[0]!);
      const written = await places();

      await round(list);
      await list.list();
      assert.deepEqual((await rounds(list)).map(({ state }) => state), ["completed", "completed"]);
      assert.ok("apply" in late && late.apply !== undefined);
      await runtime.transaction(late.apply);
      assert.deepEqual(await places(), written);
      await cleanUp(list);
      assert.deepEqual((await rounds(list)).map(({ generation }) => generation), [2]);
      assert.equal((await list.read()).unread.length, 1);
    }
  });

  test("two cleaners at once, one that dies in the middle of a portion and one that dies with its lease leave nothing behind and no list wrong", async () => {
    await start(...Array.from({ length: 20 }, (_, index) => `host-${String(index).padStart(2, "0")}`));
    for (const list of lists()) {
      for (let count = 0; count < 5; count += 1) await round(list);
      const whole = await rounds(list);
      await assert.rejects(runtime.transaction(async (session: PostgresqlSession) => {
        assert.equal(await deleteReplacedSnapshots(session, list.tables, 50), 50);
        throw new Error("the worker died");
      }), /the worker died/u);
      assert.deepEqual(await rounds(list), whole, "a portion goes whole or not at all");
      assert.equal(await clean(list, 50), 50);
      assert.equal((await list.read()).told.length, 20);

      const store = new PostgresqlRecoveryLeaseStore(runtime);
      const [dead] = await claimDue(store, {
        family: `${list.name}.replaced`, candidateKeys: await list.replaced(), batchSize: 1, leaseDurationMs: 30_000, workerId: Uint8Array.of(9), createLeaseToken: randomUUID,
      });
      assert.ok(dead !== undefined);
      assert.equal((await cleaner(list).runOnce()).claimed, 0, "another worker waits for the lease");
      await runtime.query({ text: "UPDATE bpmn_platform.recovery_leases SET lease_expires_at = clock_timestamp() - interval '1 second'" });
      await Promise.all([cleaner(list).runOnce(), cleaner(list).runOnce(), clean(list), clean(list, 7)]);
      while ((await list.replaced()).length > 0) await cleaner(list).runOnce();
      assert.deepEqual((await rounds(list)).map(({ generation, items }) => [generation, items]), [[5, 20]]);
      assert.equal((await list.read()).told.length, 20);
    }
  });

  test("readers see a whole list while rounds are replaced and deleted under them", async (context) => {
    await start(...Array.from({ length: 10 }, (_, index) => `host-${String(index)}`));
    // Without a pause the five keep the database so busy that the rounds they are to meet hardly get their turn.
    const breath = async () => await delay(5);
    for (const list of lists()) {
      await turn(list);
      let over = false;
      const readers = Array.from({ length: 3 }, async () => {
        let reads = 0;
        for (; !over; reads += 1) {
          assert.equal((await list.read()).told.length, 10, list.name);
          await breath();
        }
        return reads;
      });
      const cleaners = Array.from({ length: 2 }, async () => {
        while (!over) {
          await clean(list, 13);
          await breath();
        }
      });
      try {
        for (let count = 0; count < 25; count += 1) await round(list);
      } finally {
        over = true;
      }
      const reads = await Promise.all(readers);
      for (const own of reads) assert.ok(own > 0);
      context.diagnostic(`${list.name}: ${reads.join(", ")} reads`);
      await Promise.all(cleaners);
      await cleanUp(list);
      assert.equal((await rounds(list)).length, 1);
    }
  });

  test("an installation with many old rounds catches up in portions, each within the time of a statement", async (context) => {
    const ids = Array.from({ length: 200 }, (_, index) => `host-${String(index).padStart(3, "0")}`);
    await start(...ids);
    for (const list of lists()) {
      await turn(list);
      // The complete round becomes number 252, and 250 copies of it stand before it.
      for (const table of [list.tables.generations, list.tables.items, list.tables.contents]) {
        const names = await columns(table, ["generation"]);
        await seedInPortions({ first: 2, last: 252, rowsEach: ids.length }, async (first, last) => await runtime.query({
          text: `
            INSERT INTO ${table} (generation, ${names})
            SELECT number, ${names} FROM ${table} CROSS JOIN generate_series($1::bigint, $2::bigint) AS number WHERE generation = 1
          `,
          values: [first, last],
        }));
      }
      await runtime.query({ text: `UPDATE ${list.tables.control} SET completed_generation = 252, next_generation = 253` });
      const startedAt = performance.now();
      let slowest = 0;
      let portions = 0;
      for (; (await list.replaced()).length > 0; portions += 1) {
        const from = performance.now();
        await cleaner(list).runOnce();
        slowest = Math.max(slowest, performance.now() - from);
        if (portions % 10 === 0) assert.equal((await list.read()).told.length, 200);
      }
      // The contents, the items and the rounds go one kind after the other, and no portion holds two.
      const replaced = [251 * 200, 251 * 200, 251];
      const rows = replaced.reduce((sum, count) => sum + count, 0);
      assert.equal(portions, replaced.reduce((sum, count) => sum + Math.ceil(count / replacedSnapshotRows), 0));
      assert.deepEqual((await rounds(list)).map(({ generation, items }) => [generation, items]), [[252, 200]]);
      assert.equal((await list.read()).told.length, 200);
      context.diagnostic(JSON.stringify({
        evidence: "replaced-snapshots-catch-up", list: list.name, rows, portions, slowestPortionMs: Math.ceil(slowest), wallTimeMs: Math.ceil(performance.now() - startedAt),
      }));
    }
  });

  test("a round of before the closed instances were passed over still covers its population, and the next one passes them over", async () => {
    await start("a", "ended");
    for (const list of lists()) {
      await list.end("ended");
      await turn(list);
      const names = await columns(list.tables.items, [
        "population_ordinal", "process_instance_id", "expected_observation", "observed_at",
        "unsupported_incidents_json", "held_steps_json", "untaken_steps_json", "unsupported_tasks_json",
      ]);
      await runtime.query({
        text: `
          INSERT INTO ${list.tables.items} (population_ordinal, process_instance_id, expected_observation, observed_at, ${names})
          SELECT 2, convert_to('ended', 'UTF8'), 'closed', NULL, ${names} FROM ${list.tables.items};
          UPDATE ${list.tables.generations} SET closed_count = 0
        `,
      });
      assert.deepEqual((await list.read()).told, ["a"], list.name);
      await round(list);
      await cleanUp(list);
      assert.deepEqual((await rounds(list)).map(({ items, closed }) => [items, closed]), [[1, 1]]);
      assert.deepEqual((await list.read()).told, ["a"]);
    }
  });

  test("a step looks through 50,000 instances at most, and the next one goes on behind them", async () => {
    await start("first");
    for (const { registrations, tables } of lists()) {
      const names = await columns(registrations, ["ordinal", "population_ordinal", "process_instance_id", "observation"]);
      await seedInPortions({ first: 2, last: 50_001 }, async (first, last) => await runtime.query({
        text: `
          INSERT INTO ${registrations} (population_ordinal, process_instance_id, observation, ${names})
          SELECT number, convert_to('ended-' || number, 'UTF8'), 'closed', ${names}
          FROM ${registrations} CROSS JOIN generate_series($1::bigint, $2::bigint) AS number WHERE population_ordinal = 1
        `,
        values: [first, last],
      }));
      await runtime.query({ text: `UPDATE ${tables.control} SET population_head = 50001` });
    }
    await start("last");
    for (const list of lists()) {
      assert.equal((await list.list()).length, 1, list.name);
      assert.deepEqual(await rounds(list), [{ generation: 1, state: "building", closed: 49_999, items: 1, contents: 0 }], list.name);
      await turn(list);
      assert.deepEqual(await rounds(list), [{ generation: 1, state: "completed", closed: 50_000, items: 2, contents: 2 }], list.name);
      assert.deepEqual((await list.read()).told, ["first", "last"]);
    }
  });

  test("a list that lacks rows of its own is unavailable, and one that lacks an instance tells that, never short without a word", async () => {
    const lostItem = ({ tables }: List) => `DELETE FROM ${tables.contents}; DELETE FROM ${tables.items} WHERE population_ordinal = 1`;
    for (const [damage, told] of [
      [lostItem, null],
      [({ tables }: List) => `UPDATE ${tables.generations} SET closed_count = 0`, null],
      // The numbers are made to fit, as if the instance had been closed: its registration still says that it is open.
      [(list: List) => `${lostItem(list)}; UPDATE ${list.tables.generations} SET closed_count = closed_count + 1, observed_after_at = (SELECT min(observed_at) FROM ${list.tables.items})`, [[], ["notReadYet"], 0]],
      [({ registrations }: List) => `DELETE FROM ${registrations} WHERE population_ordinal = 3`, [["a", "b"], [], 1]],
    ] as const) {
      await runtime.query({ text: "TRUNCATE bpmn_platform.operate_process_instances, bpmn_platform.operate_incident_snapshot_generations, bpmn_platform.work_processes, bpmn_platform.work_snapshot_generations CASCADE; INSERT INTO bpmn_platform.operate_incident_snapshot_control (singleton, population_head, next_generation) VALUES (true, 0, 1); INSERT INTO bpmn_platform.work_snapshot_control (singleton, population_head, next_generation) VALUES (true, 0, 1)" });
      await start("a", "b", "ended");
      for (const list of lists()) {
        await list.end("ended");
        await turn(list);
        assert.deepEqual((await list.read()).told, ["a", "b"]);
        await runtime.query({ text: damage(list) });
        if (told === null) {
          await assert.rejects(list.read(), /unavailable/iu, `${list.name}: ${damage(list)}`);
          continue;
        }
        const read = await list.read();
        assert.deepEqual([read.told, read.unread.map(({ cause }) => cause), read.lost], told, `${list.name}: ${damage(list)}`);
      }
    }
  });

  test("a round goes on without a registration that is lost, and the list counts it", async () => {
    await start("a", "lost", "b");
    for (const list of lists()) {
      await runtime.query({ text: `DELETE FROM ${list.registrations} WHERE population_ordinal = 2` });
      await turn(list);
      assert.deepEqual(await rounds(list), [{ generation: 1, state: "completed", closed: 1, items: 2, contents: 2 }], list.name);
      const read = await list.read();
      assert.deepEqual([read.told, read.unread, read.lost], [["a", "b"], [], 1]);
    }
  });
}
