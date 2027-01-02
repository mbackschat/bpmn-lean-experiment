/**
 * What a recovery Worker asks the database again and again reads no more when more instances are open. The Worker itself runs here with all its
 * families, so a statement that is added later is held to this as soon as a family sends it.
 */
import assert from "node:assert/strict";
import { after, before, test } from "node:test";
import { setTimeout as pause } from "node:timers/promises";

import { OperatePostgresqlRecoveryFamily } from "@bpmn-lean/platform-operate";
import type { PostgresqlQuery, PostgresqlRow, PostgresqlRuntime, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { longestUnreadSql, withActivitiesSql } from "@bpmn-lean/platform-recovery-runtime";

import { migratedDatabase } from "../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { seedInPortions } from "../../../../foundation/postgresql-runtime/test/support/seed-in-portions.ts";
import { openLists, readingFamily } from "../support/open-lists.ts";
import { copyInstance, tablesOfOne } from "../support/statement-plans.ts";

const { createRecoveryWorker } = await import(new URL("../../dist/composition.js", import.meta.url).href) as typeof import("../../src/composition.ts");
const { readRecoveryWorkerConfig } = await import(new URL("../../dist/config.js", import.meta.url).href) as typeof import("../../src/config.ts");
const { recoveryWorkerFamilies } = await import(new URL("../../dist/family-loops.js", import.meta.url).href) as typeof import("../../src/family-loops.ts");

/** More than the 5,000 that one statement of a whole look at the engine's list takes. */
const sizes = process.argv.slice(2).map(Number);
const label = process.env.ARM ?? '';
const times = new Map<string, number>();
const tell = (text: string) => { console.log(`READING ${label}${text}`); };
/**
 * PostgreSQL goes through a whole table where that is cheaper than some hundred lookups by key, which it is up to about 100,000 instances, and does
 * no harm. So it plans here as beside this many: it takes the tables to have so many rows, a page read in order costs as much more as there
 * would be more of them, and no page counts as kept in memory. What it then reads is counted beside the instances that there are.
 */
const planned = 450_000;
const p = "bpmn_platform";
const tables = [...tablesOfOne, "operate_execution_publications", "operate_flow_node_occurrence_publications", "operate_step_contributions"];

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
if (baseUrl === undefined) {
  test("what a recovery Worker asks again and again requires the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const { runtime, createMigrated, drop } = migratedDatabase(baseUrl, "recurring");
  const lists = openLists(runtime);
  before(async () => {
    await createMigrated();
    await lists.start("open-0");
    await lists.turn();
    await lists.look();
    assert.deepEqual(await lists.turn(), [], "the instance that is copied has to be at rest");
    // The turn passes over what was read in the last half minute.
    await lists.pass(3_600_000);
    lists.engine.activities = true;
    // Whoever takes statistics meanwhile would undo what the tables are taken to have.
    for (const table of tables) await runtime.query({ text: `ALTER TABLE ${p}.${table} SET (autovacuum_enabled = false)` });
  });
  after(drop);

  const pagesOf = async (session: PostgresqlSession, query: PostgresqlQuery, open: number): Promise<number> => {
    await session.query({ text: `SAVEPOINT explained` });
    const { rows: [row] } = await session.query({ ...query, text: `EXPLAIN (ANALYZE, BUFFERS, FORMAT JSON) ${query.text}` });
    await session.query({ text: "ROLLBACK TO SAVEPOINT explained" });
    const [{ Plan: plan }] = row!["QUERY PLAN"] as [{ Plan: Readonly<Record<string, number>>; "Execution Time": number }];
    times.set(query.text, Math.max(times.get(query.text) ?? 0, (row!["QUERY PLAN"] as [{ "Execution Time": number }])[0]["Execution Time"]));
    return ["Shared Hit Blocks", "Shared Read Blocks", "Temp Read Blocks", "Temp Written Blocks"].reduce((pages, kind) => pages + plan[kind]!, 0);
  };

  /** The turn goes by when an instance was read. It must not come to the one that is copied, or the next copies would be due soon after. */
  const moveSource = async (byMs: number): Promise<void> => {
    await runtime.query({ text: `UPDATE ${p}.instance_readings SET read_at_epoch_ms = read_at_epoch_ms + ${String(byMs)} WHERE process_instance_id = 'open-0'` });
  };

  /** Runs the Worker until each family has asked twice, and returns the most pages that each of its statements read. */
  const pagesRead = async (action: number, open: number): Promise<ReadonlyMap<string, number>> => {
    await moveSource(3_600_000);
    await runtime.transaction(async (session) => {
      for (const text of [
        "SET LOCAL session_replication_role = replica",
        // One page is open, and somebody has just acted on another instance.
        `INSERT INTO ${p}.operate_reading_wishes VALUES ('open-1', floor(extract(epoch FROM clock_timestamp()) * 1000)::bigint)
          ON CONFLICT (process_instance_id) DO UPDATE SET asked_at_epoch_ms = excluded.asked_at_epoch_ms`,
        `INSERT INTO ${p}.work_audit_outbox (ordinal, event_id, action_id, action_outcome, event_json, delivered, hosting_process_instance_id, reading_owed)
          VALUES (${String(action)}, 'event-${String(action)}', 'action-${String(action)}', 'committed', '{}', true, 'open-2', true)`,
        `INSERT INTO ${p}.work_audit_source_head (singleton, head) VALUES (true, ${String(action)}) ON CONFLICT (singleton) DO UPDATE SET head = excluded.head`,
        `TRUNCATE ${p}.recovery_leases`,
      ]) await session.query({ text });
    });
    for (const table of [...tables, "recovery_leases", "operate_reading_wishes", "work_audit_outbox"]) for (const text of ["VACUUM", "ANALYZE"]) await runtime.query({ text: `${text} ${p}.${table}` });
    assert.equal((await lists.candidates.listCandidateKeys(OperatePostgresqlRecoveryFamily.StepStatistics, 1_000)).length, 0, "the steps of the copies are not counted");

    const most = new Map<string, number>();
    const asked = new Map<string, number>();
    const watched = (session: PostgresqlSession): PostgresqlSession => ({
      query: async <Row extends PostgresqlRow>(query: PostgresqlQuery) => {
        const times = (asked.get(query.text) ?? 0) + 1;
        asked.set(query.text, times);
        // Explaining takes as long as the statement, and the turn would never rest if each of its readings took so much longer.
        if (times <= 5 && !/^\s*(?:SET|LOCK)\b/u.test(query.text)) most.set(query.text, Math.max(most.get(query.text) ?? 0, await pagesOf(session, query, open)));
        return await session.query<Row>(query);
      },
    });
    const transaction: PostgresqlRuntime["transaction"] = async (run) => await runtime.transaction(async (session) => await run(watched(session)));
    const database: PostgresqlRuntime = {
      transaction, query: async <Row extends PostgresqlRow>(query: PostgresqlQuery) => await transaction(async (session) => await session.query<Row>(query)),
      withDedicatedSession: async () => assert.fail("no family takes a session of its own"), databaseClockEpochMs: async () => await runtime.databaseClockEpochMs(), close: async () => undefined,
    };
    /** The engine's list, 5,000 on a page. */
    const runningInstances = async (page: string | null) => {
      const [first, next] = [Number(page ?? 0), Number(page ?? 0) + 5_000];
      return { instances: Array.from({ length: Math.min(next, open) - first }, (_, index) => ({ processInstanceId: `open-${String(first + index)}`, mark: "run:1" })), next: next < open ? String(next) : null };
    };
    /** Anything but a reading and that list gets no answer. */
    const silent: unknown = new Proxy(async () => { throw new Error("the engine is silent"); }, { get: (_, name) => name === "then" ? undefined : silent });
    const engine = new Proxy({ processReading: { read: lists.read }, processOperations: new Proxy({ runningInstances }, { get: (own, name) => Reflect.get(own, name) ?? silent }), close: async () => undefined }, { get: (own, name) => Reflect.get(own, name) ?? silent });
    const batches = new Map<string, number>();
    const worker = await createRecoveryWorker(readRecoveryWorkerConfig({
      PLATFORM_POSTGRESQL_RUNTIME_URL: "postgresql://runtime@127.0.0.1/platform", PLATFORM_RECOVERY_WORKER_ID: "watched", PLATFORM_PROJECTION_REFRESH_AFTER_MS: "5000",
      PLATFORM_ENGINE_DEPLOYMENT_JSON: JSON.stringify({ profiles: {}, servedRequirements: { timers: true, messages: true, effects: true, userTasks: true, calls: true } }),
    }), {
      createPostgresqlRuntime: () => database, createEngineRuntime: () => engine as never, checkReadiness: async () => undefined, reportFailure: () => undefined,
      report: ({ family }) => { batches.set(family, (batches.get(family) ?? 0) + 1); },
    });
    let ended: unknown = null;
    worker.run().catch((error: unknown) => { ended = error; });
    for (const until = Date.now() + 600_000; recoveryWorkerFamilies.some((family) => (batches.get(family) ?? 0) < 2);) {
      assert.ok(ended === null && Date.now() < until, `the Worker asked ${JSON.stringify([...batches])} times and ended with ${String(ended)}`);
      await pause(50);
    }
    const asks = batches.get("operate.step-statistics")!;
    await pause(20_000);
    tell(`${String(open)} open: the Worker asked for uncounted instances ${String(batches.get("operate.step-statistics")! - asks)} times in 20 s at rest`);
    await worker.close();
    await moveSource(-3_600_000);
    return most;
  };

  test("recurring statements at full size", async () => {
    const seen: ReadonlyMap<string, number>[] = [];
    let stored = 1;
    for (const [round, open] of sizes.entries()) {
      const began = Date.now();
      await seedInPortions({ first: stored, last: open - 1 }, async (first, last) => { await copyInstance(runtime, "open-0", first, last, 0, tables); });
      stored = open;
      times.clear();
      const filledS = (Date.now() - began) / 1_000;
      seen.push(await pagesRead(round + 1, open));
      const { rows: [counted] } = await runtime.query({ text: "SELECT count(*)::int AS open, (SELECT count(*)::int FROM bpmn_platform.operate_step_contributions) AS counted FROM bpmn_platform.open_instances" });
      assert.deepEqual(counted, { open, counted: open }, "THE FILL IS WRONG, nothing was measured");
      tell(`${String(open)} open, counted by the database: filled in ${filledS.toFixed(0)} s, all of it ${((Date.now() - began) / 1_000).toFixed(0)} s, ${String(seen.at(-1)!.size)} statements`);
      for (const [name, ask] of Object.entries({
        uncounted: async () => await lists.candidates.listCandidateKeys(OperatePostgresqlRecoveryFamily.StepStatistics, 1_000), wished: async () => await lists.candidates.listWished(),
        turn: async () => (await runtime.query({ text: longestUnreadSql(readingFamily), values: [8] })).rows, activities: async () => (await runtime.query({ text: withActivitiesSql })).rows,
      })) {
        const took: number[] = [];
        for (let turn = 0; turn < 20; turn += 1) { const from = performance.now(); await ask(); took.push(performance.now() - from); }
        took.sort((a, b) => a - b);
        tell(`${String(open)} open: ${name}: half under ${took[10]!.toFixed(1)} ms, longest ${took[19]!.toFixed(1)} ms (20)`);
      }
    }
    const last = seen.at(-1)!;
    for (const [text, pages] of last) {
      const all = seen.map((each) => each.get(text) ?? null);
      const grew = all.slice(0, -1).some((each) => pages > (each ?? 0) * 1.5 + 20) || all.some((each) => (each ?? 0) > 1_000);
      if (grew || times.get(text)! > 20) tell(`pages beside ${sizes.join(" / ")}: ${all.join(" / ")}, ${times.get(text)!.toFixed(1)} ms at the last: ${text.replaceAll(/\s+/gu, " ").slice(0, 260)}`);
    }
  });
}
