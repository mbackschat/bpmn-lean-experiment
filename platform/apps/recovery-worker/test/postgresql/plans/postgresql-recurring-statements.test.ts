/**
 * What a recovery Worker asks the database again and again reads no more when more instances are open, neither with a plan for its values nor with the one for
 * all values, which PostgreSQL may take for it as the Worker's connections keep their plans. The Worker itself runs here with all its
 * families, so a statement that is added later is held to this as soon as a family sends it.
 */
import assert from "node:assert/strict";
import { after, before, test } from "node:test";
import { setTimeout as pause } from "node:timers/promises";

import { historyBacklogSql, OperatePostgresqlRecoveryFamily } from "@bpmn-lean/platform-operate";
import type { PostgresqlQuery, PostgresqlRow, PostgresqlRuntime, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { dueReadingsSql, longestUnreadSql, unsettledReadingsSql, withActivitiesSql, withoutAttemptSql } from "@bpmn-lean/platform-recovery-runtime";

import { migratedDatabase } from "../../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { seedInPortions } from "../../../../../foundation/postgresql-runtime/test/support/seed-in-portions.ts";
import { explainGenerally } from "../../support/general-plan.ts";
import { openLists, readingFamily } from "../../support/open-lists.ts";
import { grownPages, itemsGiven, withItemsOf } from "../../support/statement-pages.ts";
import type { PagesRead } from "../../support/statement-pages.ts";
import { copyInstance, tablesOfOne } from "../../support/statement-plans.ts";

const { createRecoveryWorker } = await import(new URL("../../../dist/composition.js", import.meta.url).href) as typeof import("../../../src/composition.ts");
const { readRecoveryWorkerConfig } = await import(new URL("../../../dist/config.js", import.meta.url).href) as typeof import("../../../src/config.ts");
const { recoveryWorkerFamilies } = await import(new URL("../../../dist/family-loops.js", import.meta.url).href) as typeof import("../../../src/family-loops.ts");

/** Each statement that may read more, by a part of it, with the reason why that does no harm. */
const mayReadMore: Readonly<Record<string, string>> = {
  [withActivitiesSql]: "a Worker that reads instances with Activities counts them once in five seconds at most",
};
/** Each statement of which the Worker keeps no plan (`plannedAnew`), by a part of it, with the reason. Every other one may get the one plan for all values. */
const keepsNoPlan: Readonly<Record<string, string>> = {
  "WITH part AS MATERIALIZED (SELECT": "a count by one index of the action history is planned under settings that leave PostgreSQL no other way, and a plan kept from elsewhere would not have them",
};
/** More than the 5,000 that one statement of a whole look at the engine's list takes. */
const [few, many] = [6_000, 24_000];
/**
 * Beside few instances PostgreSQL may ask by key where it goes through whole tables beside many, so a test of this size would see nothing: the
 * list of what somebody waits for took about 2 ms beside 6,000, 24,000 and 112,500 instances and 345 ms beside 450,000, before it asked by
 * key itself (hosted, 2027-01-02). So it plans here as beside this many: it takes the tables to have so many rows, a page read in order costs as
 * much more as there would be more of them, and no page counts as kept in memory. What it then reads is counted beside the instances that there are.
 */
const planned = 450_000;
/** For which values PostgreSQL plans a statement: each time for its own, or once for all there may be. */
const plannedFor = { ownValues: "a plan for its values", allValues: "the one plan for all values" } as const;
type PlannedFor = typeof plannedFor[keyof typeof plannedFor];
const waysToPlan = [plannedFor.ownValues, plannedFor.allValues] as const;
type PagesByStatement = ReadonlyMap<string, PagesRead>;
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

  const pagesOf = async (session: PostgresqlSession, query: PostgresqlQuery, open: number, way: PlannedFor): Promise<number> => {
    await session.query({ text: `SAVEPOINT explained; SET LOCAL seq_page_cost = ${String(planned / open)}; SET LOCAL effective_cache_size = 1; SET LOCAL jit = off` });
    const explained = way === plannedFor.allValues ? await explainGenerally(session, "ANALYZE, BUFFERS", query)
      : ((await session.query({ ...query, text: `EXPLAIN (ANALYZE, BUFFERS, FORMAT JSON) ${query.text}` })).rows[0]!["QUERY PLAN"] as [unknown])[0];
    await session.query({ text: "ROLLBACK TO SAVEPOINT explained" });
    const { Plan: plan } = explained as { Plan: Readonly<Record<string, number>> };
    return ["Shared Hit Blocks", "Shared Read Blocks", "Temp Read Blocks", "Temp Written Blocks"].reduce((pages, kind) => pages + plan[kind]!, 0);
  };

  /** The statements that the Worker sent and of which it keeps no plan. */
  const withoutPlan = new Set<string>();

  /** The turn goes by when an instance was read. It must not come to the one that is copied, or the next copies would be due soon after. */
  const moveSource = async (byMs: number): Promise<void> => {
    await runtime.query({ text: `UPDATE ${p}.instance_readings SET read_at_epoch_ms = read_at_epoch_ms + ${String(byMs)} WHERE process_instance_id = 'open-0'` });
  };

  /**
   * Runs the Worker until each family has asked twice and each statement of `earlier` has come again, and returns the most pages that each of its
   * statements read with each kind of plan, by how many items it was given, which are as many as `earlier` where it can be. One that did not come again would be held to nothing.
   */
  const pagesRead = async (action: number, open: number, earlier: PagesByStatement = new Map()): Promise<Readonly<Record<PlannedFor, PagesByStatement>>> => {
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
        // The numbers of the ended instances are made again only after ten minutes, and the action history is compared again only after a day.
        `DELETE FROM ${p}.operate_history_deletion_count`,
        `DELETE FROM ${p}.action_history_checks`,
        `DELETE FROM ${p}.action_history_damage`,
        // It has something to compare.
        `UPDATE ${p}.audit_work_sink_head SET head = ${String(action)}`,
        // As many instances as are open had no answer, and wait for almost the longest pause. They are none of these, or the turn would pass over all.
        `INSERT INTO ${p}.recovery_leases (family, item_key, state, next_attempt_at, attempt_count)
          SELECT '${readingFamily}', convert_to('silent-' || number, 'UTF8'), 'ready', clock_timestamp() + interval '280 seconds', 1 FROM generate_series(1, ${String(open)}) AS number`,
        // As many were listed while nobody answered, and never tried.
        `INSERT INTO ${p}.recovery_leases (family, item_key, state, next_attempt_at, attempt_count)
          SELECT '${readingFamily}', convert_to('untried-' || number, 'UTF8'), 'ready', clock_timestamp() - interval '1 hour', 0 FROM generate_series(1, ${String(open)}) AS number`,
      ]) await session.query({ text });
    });
    for (const table of [...tables, "recovery_leases", "operate_reading_wishes", "work_audit_outbox"]) for (const text of ["VACUUM", "ANALYZE"]) await runtime.query({ text: `${text} ${p}.${table}` });
    await runtime.query({ text: `UPDATE pg_class SET reltuples = reltuples * ${String(planned / open)} WHERE relnamespace = '${p}'::regnamespace AND relkind IN ('r', 'i') AND reltuples >= ${String(open / 2)}` });
    assert.equal((await lists.candidates.listCandidateKeys(OperatePostgresqlRecoveryFamily.StepStatistics, 1_000)).length, 0, "the steps of the copies are not counted");

    const most = { [plannedFor.ownValues]: new Map<string, Map<number, number>>(), [plannedFor.allValues]: new Map<string, Map<number, number>>() };
    const asked = new Map<string, number>();
    const watched = (session: PostgresqlSession): PostgresqlSession => ({
      query: async <Row extends PostgresqlRow>(query: PostgresqlQuery) => {
        // Several families send the same statements for their items, each as many as it has.
        const kind = `${String(itemsGiven(query))} ${query.text}`;
        const times = (asked.get(kind) ?? 0) + 1;
        asked.set(kind, times);
        if (query.plannedAnew === true) withoutPlan.add(query.text);
        // Explaining takes as long as the statement, and the turn would never rest if each of its readings took so much longer.
        if (times <= 5 && !/^\s*(?:SET|LOCK)\b/u.test(query.text)) {
          const comparable = withItemsOf(query, earlier.get(query.text));
          const items = itemsGiven(comparable);
          for (const way of waysToPlan) {
            if (way === plannedFor.allValues && (times > 2 || query.plannedAnew === true)) continue;
            const [pages, read] = [await pagesOf(session, comparable, open, way), most[way].get(query.text) ?? new Map<number, number>()];
            most[way].set(query.text, read.set(items, Math.max(read.get(items) ?? 0, pages)));
          }
        }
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
    const missing = (): readonly string[] => [...earlier.keys()].filter((text) => !most[plannedFor.ownValues].has(text));
    worker.run().catch((error: unknown) => { ended = error; });
    // A Worker left running keeps the process of a failed test alive until somebody stops it.
    try {
      for (const until = Date.now() + 60_000; recoveryWorkerFamilies.some((family) => (batches.get(family) ?? 0) < 2) || missing().length > 0;) {
        assert.ok(ended === null && Date.now() < until, `the Worker asked ${JSON.stringify([...batches])} times, ended with ${String(ended)} and did not send again what it sent beside fewer instances:\n${missing().join("\n")}`);
        await pause(50);
      }
    } finally {
      await worker.close();
    }
    await moveSource(-3_600_000);
    return most;
  };

  test("no statement that a recovery Worker sends again and again reads more once four times as many instances are open", async (context) => {
    await seedInPortions({ first: 1, last: few - 1 }, async (first, last) => { await copyInstance(runtime, "open-0", first, last, 0, tables); });
    const before = await pagesRead(1, few);
    await seedInPortions({ first: few, last: many - 1 }, async (first, last) => { await copyInstance(runtime, "open-0", first, last, 0, tables); });
    const after = await pagesRead(2, many, before[plannedFor.ownValues]);
    for (const [what, part] of [
      ["the turn", longestUnreadSql(readingFamily)], ["what somebody waits for", "WITH offered"], ["the news", withoutAttemptSql(dueReadingsSql("news"), readingFamily)],
      ["what is to be read again", withoutAttemptSql(dueReadingsSql("again"), readingFamily)], ["what had no answer", unsettledReadingsSql(readingFamily)], ["the histories", historyBacklogSql()],
      ["ended instances without a time", "WITH undated"], ["the numbers of the ended instances", "ended_version"], ["the entries of the action history", `FROM ${p}.audit_work_events WHERE ordinal BETWEEN`],
    ] as const) {
      for (const pages of [before, after]) assert.ok([...pages[plannedFor.ownValues].keys()].some((text) => text.includes(part)), `the Worker did not ask for ${what}`);
    }
    const short = (text: string): string => text.replaceAll(/\s+/gu, " ").trim().slice(0, 300);
    const reasons = Object.keys(mayReadMore);
    for (const way of waysToPlan) {
      const grown = [...after[way]].flatMap(([text, pages]) => {
        const more = grownPages(before[way].get(text) ?? new Map(), pages);
        return more === null ? [] : [[text, more] as const];
      });
      context.diagnostic(`${way}: ${String(after[way].size)} statements; those that read more: ${JSON.stringify(grown.map(([text, more]) => [more, short(text)]))}`);
      context.diagnostic(`${way}: pages by items given, before and after: ${JSON.stringify([...after[way]].filter(([, pages]) => [...pages.keys()].some((items) => items > 0)).map(([text, pages]) => [short(text).slice(0, 60), [...before[way].get(text) ?? []], [...pages]]))}`);
      assert.deepEqual(grown.filter(([text]) => !reasons.some((part) => text.includes(part))).map(([text, { items, pages, earlier }]) =>
        `${earlier === null ? "not sent" : `${String(earlier[1])} pages for ${String(earlier[0])} items`} beside ${String(few)} open instances and ${String(pages)} for ${String(items)} beside ${String(many)}, with ${way}: ${text}`), []);
      assert.deepEqual(reasons.filter((part) => !grown.some(([text]) => text.includes(part))), [], "a statement that does not read more needs no reason");
    }
    // One that goes through a table beside few instances, too, has not grown and still reads too much.
    const [own, general] = waysToPlan.map((way) => after[way]) as [PagesByStatement, PagesByStatement];
    assert.deepEqual([...own.keys()].filter((text) => !general.has(text) && !withoutPlan.has(text)).map(short), [], "each statement whose plan is kept was asked with the one plan for all values, too");
    const withReason = Object.keys(keepsNoPlan);
    assert.deepEqual([...withoutPlan].filter((text) => general.has(text) || !withReason.some((part) => text.includes(part))).map(short), [], "no plan is kept only where there is a reason");
    assert.deepEqual(withReason.filter((part) => ![...withoutPlan].some((text) => text.includes(part))), [], "a reason belongs to a statement");
    context.diagnostic(`${String(own.size)} statements, of ${String(withoutPlan.size)} of which no plan is kept`);
    assert.deepEqual([...general].flatMap(([text, pages]) => {
      const more = grownPages(own.get(text) ?? new Map(), pages);
      return more === null ? [] : [`${String(more.pages)} pages for ${String(more.items)} items with ${plannedFor.allValues}, and ${String(more.earlier?.[1])} with ${plannedFor.ownValues}: ${text}`];
    }), []);
  });
}
