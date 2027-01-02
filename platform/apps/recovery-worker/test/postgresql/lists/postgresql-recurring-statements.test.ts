/**
 * What a recovery Worker asks the database again and again reads no more when more instances are open. The Worker itself runs here with all its
 * families, so a statement that is added later is held to this as soon as a family sends it.
 */
import assert from "node:assert/strict";
import { after, before, test } from "node:test";
import { setTimeout as pause } from "node:timers/promises";

import type { PostgresqlQuery, PostgresqlRow, PostgresqlRuntime, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { longestUnreadSql } from "@bpmn-lean/platform-recovery-runtime";

import { migratedDatabase } from "../../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { seedInPortions } from "../../../../../foundation/postgresql-runtime/test/support/seed-in-portions.ts";
import { openLists, readingFamily } from "../../support/open-lists.ts";
import { copyInstance, tablesOfOne } from "../../support/statement-plans.ts";

const { createRecoveryWorker } = await import(new URL("../../../dist/composition.js", import.meta.url).href) as typeof import("../../../src/composition.ts");
const { readRecoveryWorkerConfig } = await import(new URL("../../../dist/config.js", import.meta.url).href) as typeof import("../../../src/config.ts");
const { recoveryWorkerFamilies } = await import(new URL("../../../dist/family-loops.js", import.meta.url).href) as typeof import("../../../src/family-loops.ts");

/** A part of each statement that may read more, with the reason why that does no harm. */
const mayReadMore: Readonly<Record<string, string>> = {};
const [few, many] = [2_000, 8_000];
const p = "bpmn_platform";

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
  });
  after(drop);

  const pagesOf = async (session: PostgresqlSession, query: PostgresqlQuery): Promise<number> => {
    await session.query({ text: "SAVEPOINT explained" });
    const { rows: [row] } = await session.query({ ...query, text: `EXPLAIN (ANALYZE, BUFFERS, FORMAT JSON) ${query.text}` });
    await session.query({ text: "ROLLBACK TO SAVEPOINT explained" });
    const [{ Plan: plan }] = row!["QUERY PLAN"] as [{ Plan: Readonly<Record<string, number>> }];
    return ["Shared Hit Blocks", "Shared Read Blocks", "Temp Read Blocks", "Temp Written Blocks"].reduce((pages, kind) => pages + plan[kind]!, 0);
  };

  /** Runs the Worker until each family has asked twice, and returns the most pages that each of its statements read. */
  const pagesRead = async (action: number): Promise<ReadonlyMap<string, number>> => {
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
    for (const table of [...tablesOfOne, "recovery_leases"]) await runtime.query({ text: `VACUUM (ANALYZE) ${p}.${table}` });

    const most = new Map<string, number>();
    const asked = new Map<string, number>();
    const watched = (session: PostgresqlSession): PostgresqlSession => ({
      query: async <Row extends PostgresqlRow>(query: PostgresqlQuery) => {
        const times = (asked.get(query.text) ?? 0) + 1;
        asked.set(query.text, times);
        // Explaining takes as long as the statement, and the turn would never rest if each of its readings took so much longer.
        if (times <= 5 && !/^\s*(?:SET|LOCK)\b/u.test(query.text)) most.set(query.text, Math.max(most.get(query.text) ?? 0, await pagesOf(session, query)));
        return await session.query<Row>(query);
      },
    });
    const transaction: PostgresqlRuntime["transaction"] = async (run) => await runtime.transaction(async (session) => await run(watched(session)));
    const database: PostgresqlRuntime = {
      transaction, query: async <Row extends PostgresqlRow>(query: PostgresqlQuery) => await transaction(async (session) => await session.query<Row>(query)),
      withDedicatedSession: async () => assert.fail("no family takes a session of its own"), databaseClockEpochMs: async () => await runtime.databaseClockEpochMs(), close: async () => undefined,
    };
    /** Anything but a reading gets no answer. */
    const silent: unknown = new Proxy(async () => { throw new Error("the engine is silent"); }, { get: (_, name) => name === "then" ? undefined : silent });
    const engine = new Proxy({ processReading: { read: lists.read }, close: async () => undefined }, { get: (own, name) => Reflect.get(own, name) ?? silent });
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
    for (const until = Date.now() + 60_000; recoveryWorkerFamilies.some((family) => (batches.get(family) ?? 0) < 2);) {
      assert.ok(ended === null && Date.now() < until, `the Worker asked ${JSON.stringify([...batches])} times and ended with ${String(ended)}`);
      await pause(50);
    }
    await worker.close();
    return most;
  };

  test("no statement that a recovery Worker sends again and again reads more once four times as many instances are open", async (context) => {
    await seedInPortions({ first: 1, last: few - 1 }, async (first, last) => { await copyInstance(runtime, "open-0", first, last); });
    const before = await pagesRead(1);
    await seedInPortions({ first: few, last: many - 1 }, async (first, last) => { await copyInstance(runtime, "open-0", first, last); });
    const after = await pagesRead(2);
    for (const [what, part] of [["the turn", longestUnreadSql(readingFamily)], ["what somebody waits for", "WITH offered"]] as const) {
      for (const pages of [before, after]) assert.ok([...pages.keys()].some((text) => text.includes(part)), `the Worker did not ask for ${what}`);
    }
    const grown = [...after].filter(([text, pages]) => pages > (before.get(text) ?? 0) * 1.5 + 20);
    context.diagnostic(`${String(after.size)} statements; those that read more: ${JSON.stringify(grown.map(([text, pages]) => [before.get(text) ?? null, pages, text.replaceAll(/\s+/gu, " ").slice(0, 300)]))}`);
    const reasons = Object.keys(mayReadMore);
    assert.deepEqual(grown.filter(([text]) => !reasons.some((part) => text.includes(part))).map(([text, pages]) => `${String(before.get(text) ?? "not sent")} pages beside ${String(few)} open instances and ${String(pages)} beside ${String(many)}: ${text}`), []);
    assert.deepEqual(reasons.filter((part) => !grown.some(([text]) => text.includes(part))), [], "a statement that does not read more needs no reason");
  });
}
