/** Which instances are due to be read (`due-readings-contract.ts`), over the real database, and what two transactions at once do to that. */
import assert from "node:assert/strict";
import { after, before, beforeEach, test } from "node:test";

import { PostgresqlProcessInstanceRepository } from "@bpmn-lean/platform-operate";
import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { PostgresqlWorkRepository } from "@bpmn-lean/platform-work";

import { migratedDatabase } from "../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { processPublication } from "../../../../modules/operate/test/support/process-instance-repository-contract.ts";
import { dueReadingsContract, walkWithTheJudge } from "../support/due-readings-contract.ts";
import { completeReview, emptyTables, openLists } from "../support/open-lists.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;

if (baseUrl === undefined) {
  test("the instances that are due require the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const database = migratedDatabase(baseUrl, "due-readings");
  const { runtime } = database;
  before(async () => { await database.createMigrated(); });
  after(async () => { await database.drop(); });
  beforeEach(async () => { await runtime.query({ text: `${emptyTables}; TRUNCATE bpmn_platform.operate_engine_population` }); });

  const putBack = async (since: number) => {
    await runtime.query({ text: "DELETE FROM bpmn_platform.operate_engine_population" });
    await runtime.query({
      text: `
        INSERT INTO bpmn_platform.operate_engine_population (
          revision, looked_at_epoch_ms, first_run_id, recorded_at_epoch_ms, seen_run_started_at_epoch_ms, seen_history_length, seen_at_epoch_ms, older_since_epoch_ms
        ) VALUES (1, 1, 'run', 1, 1, 1, 1, $1)
      `,
      values: [since],
    });
  };
  for (const [name, exercise] of Object.entries(dueReadingsContract)) test(name, async () => { await exercise(runtime, putBack); });
  for (const seed of [1, 2, 3, 4, 5]) {
    test(`whatever happens to the instances, those are due that a walk through all of them finds, after the seed ${String(seed)}`, { timeout: 120_000 }, async () => {
      await walkWithTheJudge(runtime, putBack, seed, 300);
    });
  }

  test("after migration 0056 every open instance is read anew once, and nothing of an ended one or of an earlier action is left over", async () => {
    const before = openLists(runtime);
    await before.start("acted", "ended", "open");
    await before.turn();
    before.engine.states.set("ended", "closed");
    before.engine.step("ended");
    await before.look();
    await before.turn();
    await completeReview(runtime, "acted", "committed");
    const earlier = migratedDatabase(baseUrl, "due-readings-upgrade");
    try {
      await earlier.create();
      await earlier.migrate(55);
      await earlier.runtime.transaction(async (session) => {
        // A stored row is copied as it is, without the triggers that would count it again.
        await session.query({ text: "SET LOCAL session_replication_role = replica" });
        for (const table of ["operate_process_instances", "work_processes", "operate_incident_snapshot_control", "work_snapshot_control", "instance_readings", "operate_instance_readings",
          "work_instance_readings", "work_audit_outbox", "work_audit_source_head"]) {
          const { rows } = await runtime.query({ text: `SELECT to_jsonb(stored)::text AS row FROM bpmn_platform.${table} AS stored` });
          assert.ok(rows.length > 0, table);
          await session.query({ text: `DELETE FROM bpmn_platform.${table}` });
          for (const { row } of rows) {
            await session.query({ text: `INSERT INTO bpmn_platform.${table} OVERRIDING SYSTEM VALUE SELECT * FROM jsonb_populate_record(NULL::bpmn_platform.${table}, $1::jsonb)`, values: [row] });
          }
        }
        await session.query({ text: "UPDATE bpmn_platform.instance_readings SET schema_epoch = 55" });
      });
      await earlier.migrate();
      assert.deepEqual((await earlier.runtime.query({ text: "SELECT count(*)::int AS owed FROM bpmn_platform.work_audit_outbox WHERE reading_owed" })).rows, [{ owed: 0 }]);
      const after = openLists(earlier.runtime);
      const keys = async () => (await after.due()).map((key) => Buffer.from(key).toString()).toSorted();
      assert.deepEqual(await keys(), ["acted", "open"]);
      assert.deepEqual(await after.turn(), ["acted", "open"]);
      assert.deepEqual(await keys(), []);
      await completeReview(earlier.runtime, "open", "committed");
      assert.deepEqual(await keys(), ["open"], "an action from here on owes a reading");
    } finally { await earlier.drop(); }
  });

  const due = async () => (await openLists(runtime).due()).map((key) => Buffer.from(key).toString());
  /** The same database, whose transactions end only once `mayEnd` has; `isWritten` is called before that. */
  const heldOpen = (isWritten: () => void, mayEnd: Promise<void>) => ({
    query: runtime.query.bind(runtime),
    transaction: async <Result>(run: Parameters<PostgresqlRuntime["transaction"]>[0]) => await runtime.transaction(async (session) => {
      const result = await run(session);
      isWritten();
      await mayEnd;
      return result as Result;
    }),
  }) as unknown as PostgresqlRuntime;

  for (const first of ["operate", "work"] as const) {
    const other = first === "operate" ? "work" : "operate";
    const register = async (module: "operate" | "work", over: PostgresqlRuntime) => {
      if (module === "operate") await new PostgresqlProcessInstanceRepository(over).recordConfirmed(processPublication("a"));
      else await new PostgresqlWorkRepository(over).recordConfirmedProcessInstance(processPublication("a"));
    };

    test(`the registration of ${other} that is stored while a reading of the other one is being stored has the instance read again`, async () => {
      const p = openLists(runtime);
      await register(first, runtime);
      const reading = await p.prepare(Buffer.from("a"));
      const [stored, registered] = [Promise.withResolvers<void>(), Promise.withResolvers<void>()];
      const storing = runtime.transaction(async (session) => {
        assert.ok("apply" in reading && reading.apply !== undefined);
        await reading.apply(session);
        stored.resolve();
        await registered.promise;
      });
      await stored.promise;
      await register(other, runtime);
      registered.resolve();
      await storing;
      assert.deepEqual(await due(), ["a"]);
      await p.turn();
      assert.deepEqual(await due(), []);
    });

    test(`the registration of ${other} that is there only once a reading of the other one is stored has the instance read again`, async () => {
      const p = openLists(runtime);
      await register(first, runtime);
      const [written, mayEnd] = [Promise.withResolvers<void>(), Promise.withResolvers<void>()];
      const registering = register(other, heldOpen(written.resolve, mayEnd.promise));
      await written.promise;
      assert.deepEqual(await p.turn(), ["a"]);
      assert.deepEqual(await due(), []);
      mayEnd.resolve();
      await registering;
      assert.deepEqual(await due(), ["a"]);
      await p.turn();
      assert.deepEqual(await due(), []);
    });
  }
}
