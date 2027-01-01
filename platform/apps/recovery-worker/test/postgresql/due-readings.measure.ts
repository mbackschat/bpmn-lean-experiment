/**
 * What migration 0056 and whole looks cost with so many open instances: each statement, and how long another Worker waits for the look meanwhile.
 * usage: node due-readings.measure.ts <open instances>. Every line that begins with READING is a result.
 */
import assert from "node:assert/strict";

import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlQuery, PostgresqlRuntime, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { columnKey, dueReadingsSql, PostgresqlInstanceLookRepository, RecoveryCandidatePager } from "@bpmn-lean/platform-recovery-runtime";

import { migratedDatabase } from "../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { seedInPortions } from "../../../../foundation/postgresql-runtime/test/support/seed-in-portions.ts";
import { completeReview, openLists } from "../support/open-lists.ts";
import { copyInstance, copyStored, explain, rowsSeen, tablesOfOne } from "../support/statement-plans.ts";
import type { PlanNode } from "../support/statement-plans.ts";

const open = Number(process.argv[2]);
assert.ok(open >= 1_000);
/** Events of the audit that owe nothing any more, as of a year, and ended instances whose readings still stand. */
const [events, ended] = [200_000, open >= 100_000 ? 200_000 : 45_000];
const baseUrl = process.env.BPMN_TEST_POSTGRES_URL!;
const now = "floor(extract(epoch FROM statement_timestamp()) * 1000)::bigint";

const say = (text: string) => { console.log(`READING ${String(open)} open: ${text}`); };
const timed = async <Result>(what: string, run: () => Promise<Result>): Promise<Result | null> => {
  const began = performance.now();
  try {
    const result = await run();
    say(`${what}: ${(performance.now() - began).toFixed(0)} ms`);
    return result;
  } catch (error) {
    say(`${what}: failed after ${(performance.now() - began).toFixed(0)} ms: ${error instanceof Error ? error.message : String(error)}`);
    return null;
  }
};

const source = migratedDatabase(baseUrl, "due-measure-source");
const target = migratedDatabase(baseUrl, "due-measure");
/** The product ends a statement after 5 seconds. Here it may take 2 minutes, so that there is a time to read. */
const patient: PostgresqlRuntime = createPostgresqlRuntime({
  connectionString: target.connectionString, applicationName: "due-measure-patient", maxConnections: 4, connectionTimeoutMs: 5_000, idleTimeoutMs: 60_000, queryTimeoutMs: 130_000,
  statementTimeoutMs: 120_000, lockTimeoutMs: 120_000, idleInTransactionSessionTimeoutMs: 600_000,
});
const rowsOf = (node: PlanNode): number =>
  (node["Relation Name"] !== undefined || node["Index Name"] !== undefined ? rowsSeen(node) : 0) + (node.Plans ?? []).reduce((sum, each) => sum + rowsOf(each), 0);
const page = (text: string): PostgresqlQuery => ({ text: `SELECT candidate_key FROM (${text}) AS due ORDER BY candidate_key LIMIT 100` });

async function read(what: string, query: PostgresqlQuery): Promise<void> {
  for (const round of [1, 2]) {
    try {
      const { Plan: plan, "Execution Time": ms, "Planning Time": planning } = await explain(patient, "ANALYZE, BUFFERS", query, "SELECT 1");
      say(`${what}, round ${String(round)}: ${ms.toFixed(1)} ms and ${planning.toFixed(1)} ms to plan, ${String(rowsOf(plan))} rows looked at, ${String(plan["Actual Rows"])} found`);
    } catch (error) { say(`${what}, round ${String(round)}: failed: ${error instanceof Error ? error.message : String(error)}`); return; }
  }
}

/** What a recovery Worker sends for its next pages, over the sessions of the product, which end a statement after 5 seconds. */
async function pages(when: string): Promise<void> {
  const pager = new RecoveryCandidatePager();
  const sent: PostgresqlQuery[] = [];
  const over = { query: async (query: PostgresqlQuery) => { sent.push(query); return await target.runtime.query(query); } } as unknown as PostgresqlRuntime;
  for (let number = 1; number <= 4; number += 1) {
    await timed(`the product's page ${String(number)} ${when}, limit of 5 s on`, async () => await pager.page(over, { family: "measure", text: dueReadingsSql(), key: columnKey("candidate_key") }, 1_000));
  }
  // The same page where its second half is made only if the first one is not full, which is no part of the change.
  const last = sent.at(-1)!;
  const spared = last.text.replace("WHERE (candidate_key) <= ($2)", "WHERE (candidate_key) <= ($2) AND (SELECT count(*) FROM ahead) < $1");
  if (spared === last.text) { say(`no page after the first one ${when}`); return; }
  await timed(`the page ${when} with its second half only where it is needed, limit of 5 s on`, async () => await target.runtime.query({ ...last, text: spared }));
}

/** One kind of statement of a look: how often it was sent, how long it took and how many rows it brought or wrote at most. */
type Kind = { sent: number; longestMs: number; allMs: number; mostRows: number };

/** Stores one look over the sessions of the product, which end a statement after 5 seconds, while another Worker writes the row of the look four times a second. */
async function look(what: string, after: number | null, told: Parameters<PostgresqlInstanceLookRepository["store"]>[1]): Promise<boolean> {
  const kinds = new Map<string, Kind>();
  const transactions: number[] = [];
  const measured = (over: Pick<PostgresqlRuntime, "query">) => async (query: PostgresqlQuery) => {
    const text = query.text.trim().replaceAll(/\s+/gu, " ");
    const name = `${/(UPDATE|DELETE FROM|INSERT INTO|SELECT) bpmn_platform\.\w+/u.exec(text)?.[0] ?? ""} | ${text.startsWith("WITH") ? "WITH " : ""}${text.replace(/^WITH .*\) (?=UPDATE|SELECT)/u, "").slice(0, 110)}`;
    const kind = kinds.get(name) ?? { sent: 0, longestMs: 0, allMs: 0, mostRows: 0 };
    kinds.set(name, kind);
    const began = performance.now();
    try {
      const result = await over.query(query);
      kind.mostRows = Math.max(kind.mostRows, result.rowCount ?? 0);
      return result;
    } finally {
      const ms = performance.now() - began;
      [kind.sent, kind.longestMs, kind.allMs] = [kind.sent + 1, Math.max(kind.longestMs, ms), kind.allMs + ms];
    }
  };
  const over = {
    query: measured(target.runtime),
    transaction: async (run: (session: PostgresqlSession) => Promise<unknown>) => {
      const began = performance.now();
      try {
        return await target.runtime.transaction(async (session) => await run({ query: measured(session as PostgresqlRuntime) } as unknown as PostgresqlSession));
      } finally { transactions.push(performance.now() - began); }
    },
  } as unknown as PostgresqlRuntime;
  let [isOver, longestWaitMs, failed, memory] = [false, 0, 0, 0];
  const other = (async () => {
    while (!isOver) {
      const began = performance.now();
      try {
        await target.runtime.query({ text: "INSERT INTO bpmn_platform.instance_look (singleton) VALUES (true) ON CONFLICT (singleton) DO UPDATE SET singleton = true" });
      } catch { failed += 1; }
      longestWaitMs = Math.max(longestWaitMs, performance.now() - began);
      memory = Math.max(memory, process.memoryUsage().rss);
      await new Promise((resolve) => { setTimeout(resolve, 250); });
    }
  })();
  let [attempts, isOldUntilStored] = [0, true];
  const isStored = await timed(what, async () => {
    const begins = performance.now();
    const stored = new PostgresqlInstanceLookRepository(over).store(after, told, () => Math.ceil(performance.now() - begins));
    // An attempt of the product has 10 seconds and begins nothing after half of them.
    for (let isOver = false; !isOver;) {
      attempts += 1;
      const ends = performance.now() + 5_000;
      while (!isOver && performance.now() < ends) isOver = await stored.next();
      const { rows: [row] } = await target.runtime.query({ text: "SELECT began_at_epoch_ms AS began FROM bpmn_platform.instance_look" });
      const began = row?.began === null || row?.began === undefined ? null : Number(row.began);
      isOldUntilStored &&= began === (stored.isStored ? told.beganAtEpochMs : after);
    }
    return stored.isStored;
  });
  isOver = true;
  await other;
  for (const [name, { sent, longestMs, allMs, mostRows }] of [...kinds].toSorted(([, a], [, b]) => b.longestMs - a.longestMs)) {
    say(`  ${String(sent)} times, longest ${longestMs.toFixed(0)} ms, together ${allMs.toFixed(0)} ms, at most ${String(mostRows)} rows: ${name}`);
  }
  say(`  ${String(attempts)} attempts; until the look counted, the lists went by the look before: ${String(isOldUntilStored)}`);
  say(`  LONGEST STATEMENT ${Math.max(...[...kinds.values()].map(({ longestMs }) => longestMs)).toFixed(0)} ms; ${String(transactions.length)} transactions, longest ${Math.max(0, ...transactions).toFixed(0)} ms; another Worker waited ${longestWaitMs.toFixed(0)} ms at most and failed ${String(failed)} times; memory ${(memory / 1_048_576).toFixed(0)} MB`);
  const { rows: [row] } = await patient.query({ text: "SELECT count(*)::int AS count, count(behind_since_epoch_ms)::int AS behind FROM bpmn_platform.instance_readings" });
  say(`  stored: ${String(isStored)}; ${String(Number(row?.count) - open)} readings of ended instances are left, and ${String(row?.behind)} are behind`);
  return isStored === true;
}

try {
  await source.createMigrated();
  const p = openLists(source.runtime);
  await p.start("open-0", "ended-0");
  await completeReview(source.runtime, "open-0", "committed");
  await p.turn();
  await p.look();
  await p.turn();
  p.engine.isBehind = true;
  p.engine.states.set("ended-0", "closed");
  p.engine.step("ended-0");
  await completeReview(source.runtime, "ended-0", "committed");
  await p.turn();
  await source.runtime.query({ text: "UPDATE bpmn_platform.operate_process_instances SET counted = true WHERE observation = 'closed'" });

  await target.create();
  await target.migrate(55);
  await copyStored(source.runtime, patient, [...tablesOfOne, "operate_incident_snapshot_control", "work_snapshot_control", "work_audit_outbox", "work_audit_source_head"]);
  // So they were read by the release of before.
  await patient.query({ text: "UPDATE bpmn_platform.instance_readings SET schema_epoch = 55" });
  await seedInPortions({ first: 1, last: open - 1 }, async (first, last) => { await copyInstance(patient, "open-0", first, last, 1); });
  await seedInPortions({ first: 1, last: ended - 1 }, async (first, last) => { await copyInstance(patient, "ended-0", first, last, open + 1); });
  say("the instances are stored");
  await seedInPortions({ first: 1, last: events }, async (first, last) => {
    await patient.query({
      text: `INSERT INTO bpmn_platform.work_audit_outbox (ordinal, event_id, action_id, action_outcome, event_json, delivered, hosting_process_instance_id)
        SELECT 1000 + number, convert_to('event-' || number, 'UTF8'), convert_to('action-' || number, 'UTF8'), 'committed', '{}', true, convert_to('open-' || (number % $3::bigint), 'UTF8')
        FROM generate_series($1::bigint, $2::bigint) AS number`,
      values: [first, last, open],
    });
  });
  // Every reading knew all of these events.
  await patient.query({ text: "UPDATE bpmn_platform.work_audit_source_head SET head = $1", values: [1_000 + events] });
  await seedInPortions({ first: 0, last: open - 1 }, async (first, last) => {
    await patient.query({
      text: "UPDATE bpmn_platform.instance_readings SET work_action_head = $3 WHERE process_instance_id IN (SELECT convert_to('open-' || number, 'UTF8') FROM generate_series($1::bigint, $2::bigint) AS number)",
      values: [first, last, 1_000 + events],
    });
  });
  for (const table of [...tablesOfOne, "work_audit_outbox"]) await patient.query({ text: `VACUUM (ANALYZE) bpmn_platform.${table}` });
  const sizes = async () => (await patient.query({
    text: "SELECT relname::text AS name, pg_size_pretty(pg_total_relation_size(oid)) AS size FROM pg_class WHERE relnamespace = 'bpmn_platform'::regnamespace AND relkind = 'r' ORDER BY pg_total_relation_size(oid) DESC LIMIT 6",
  })).rows.map(({ name, size }) => `${String(name)} ${String(size)}`).toString();
  say(`before the migration: ${await sizes()}`);

  await timed("migration 0056", async () => { await target.migrate(); });
  say(`after the migration: ${await sizes()}`);
  // Hardly any ended instance has a reading still when an update begins, as each look deletes them.
  await patient.query({ text: "UPDATE bpmn_platform.instance_readings SET schema_epoch = 56 WHERE process_instance_id >= 'ended-'::bytea AND process_instance_id < 'ended.'::bytea" });
  await pages("just after the migration, where every instance is due");

  // As if the instances had been read anew one after the other, by key as a Worker does it, with a look at the pages on the way.
  const readAnew = async (from: number, to: number) => {
    await seedInPortions({ first: from, last: to }, async (first, last) => {
      for (const text of [
        "UPDATE bpmn_platform.instance_readings SET schema_epoch = 56 WHERE process_instance_id IN (SELECT convert_to('open-' || number, 'UTF8') FROM generate_series($1::bigint, $2::bigint) AS number)",
        "UPDATE bpmn_platform.operate_process_instances SET has_part = true WHERE process_instance_id IN (SELECT convert_to('open-' || number, 'UTF8') FROM generate_series($1::bigint, $2::bigint) AS number)",
        "UPDATE bpmn_platform.work_processes SET has_part = true WHERE process_instance_id IN (SELECT convert_to('open-' || number, 'UTF8') FROM generate_series($1::bigint, $2::bigint) AS number)",
      ]) await patient.query({ text, values: [first, last] });
    });
  };
  const half = Math.floor(open / 2);
  await readAnew(0, half - 1);
  await pages("with half of them read anew");
  await readAnew(half, open - 11);
  await pages("with all but ten read anew and nothing cleared up yet");
  await readAnew(open - 10, open - 1);
  await pages("once all are read, nothing cleared up");
  const { rows: [mark] } = await patient.query({ text: "SELECT listed_mark, (SELECT began_at_epoch_ms FROM bpmn_platform.instance_look) AS began FROM bpmn_platform.instance_readings WHERE process_instance_id = 'open-0'::bytea" });
  const read1 = String(mark?.listed_mark);
  let after = mark?.began === null || mark?.began === undefined ? null : Number(mark.began);
  const first = Date.now();
  let number = 0;
  // Every look begins after every reading, so that whatever it tells counts.
  const next = async (what: string, shown: string) => {
    const beganAtEpochMs = first + 10 * (number += 1);
    const listed = Array.from({ length: open }, (_, index) => ({ processInstanceId: `open-${String(index)}`, mark: shown, listedAtEpochMs: beganAtEpochMs }));
    if (await look(`look ${String(number)}, ${what}`, after, { beganAtEpochMs, endedAtEpochMs: beganAtEpochMs + 1, restsUntilEpochMs: beganAtEpochMs + 5_000, listed })) after = beganAtEpochMs;
  };
  const clearUp = async () => { for (const table of tablesOfOne) await patient.query({ text: `VACUUM (ANALYZE) bpmn_platform.${table}` }); };
  await next(`after every instance was read anew, nothing cleared up, with ${String(ended)} readings of ended instances to delete`, read1);
  await next("the next one, nothing new and nothing cleared up", read1);
  await clearUp();
  await next("at rest", read1);
  await next("every instance has moved on, as after a restore of Temporal", "moved:2");
  await next("the same again, so that every reading is behind", "moved:2");
  await pages("while every reading is behind");
  await next("every instance shows the step that was read", read1);
  await next("nothing new, nothing cleared up after three rounds of changes", read1);
  await clearUp();
  await next("at rest again", read1);
  await read("the due list at rest", page(dueReadingsSql(now)));
  say("measured to its end");
} finally {
  await patient.close();
  await target.drop();
  await source.drop();
}
