/**
 * What migration 0056, the due list, the histories and the whole look cost with so many open instances, and the due list of before beside them.
 * usage: node due-readings.measure.ts <open instances>. Every line that begins with READING is a result.
 */
import assert from "node:assert/strict";

import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlQuery, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { columnKey, dueReadingsSql, PostgresqlInstanceLookRepository, RecoveryCandidatePager } from "@bpmn-lean/platform-recovery-runtime";

import { migratedDatabase } from "../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { seedInPortions } from "../../../../foundation/postgresql-runtime/test/support/seed-in-portions.ts";
import { completeReview, openLists } from "../support/open-lists.ts";
import { oldDueReadingsSql } from "../support/old-due-readings.ts";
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
  await read("the due list once all are read, nothing cleared up by us and the statistics of the migration", page(dueReadingsSql(now)));
  const waited = performance.now();
  const analyzed = async () => Number((await patient.query({
    text: "SELECT count(*)::int AS tables FROM pg_stat_user_tables WHERE schemaname = 'bpmn_platform' AND relname IN ('instance_readings', 'operate_process_instances', 'work_processes') AND last_autoanalyze IS NOT NULL AND last_autovacuum IS NOT NULL",
  })).rows[0]?.tables);
  let tables = await analyzed();
  while (tables < 3 && performance.now() - waited < 240_000) {
    await new Promise((resolve) => { setTimeout(resolve, 5_000); });
    tables = await analyzed();
  }
  say(`PostgreSQL by itself cleared up and analyzed ${String(tables)} of the three tables within ${((performance.now() - waited) / 1_000).toFixed(0)} s after the last change (3 is wanted)`);
  await read("the due list after that", page(dueReadingsSql(now)));
  for (const table of tablesOfOne) await patient.query({ text: `VACUUM (ANALYZE) bpmn_platform.${table}` });
  await read("the due list at rest", page(dueReadingsSql(now)));
  await pages("at rest");
  await read("the due list at rest, as it was before the change", page(oldDueReadingsSql(now)));

  // 100,000 changes, such as of 20 minutes at 5,000 a minute, while another session, as a backup does, still holds the state of before.
  const changes = Math.min(100_000, open);
  await patient.withDedicatedSession(async (backup) => {
    await backup.query({ text: "BEGIN ISOLATION LEVEL REPEATABLE READ" });
    await backup.query({ text: "SELECT count(*) FROM bpmn_platform.instance_look" });
    await seedInPortions({ first: 0, last: changes - 1 }, async (first, last) => {
      for (const due of ["1", "NULL"]) {
        await patient.query({
          text: `UPDATE bpmn_platform.instance_readings SET look_again_at_epoch_ms = ${due} WHERE process_instance_id IN (SELECT convert_to('open-' || number, 'UTF8') FROM generate_series($1::bigint, $2::bigint) AS number)`,
          values: [first, last],
        });
      }
    });
    await patient.query({ text: "VACUUM bpmn_platform.instance_readings" });
    await read(`the due list after ${String(changes)} changes while a backup runs, new`, page(dueReadingsSql(now)));
    await backup.query({ text: "ROLLBACK" });
  });
  await patient.query({ text: "VACUUM bpmn_platform.instance_readings" });
  await read(`the due list after ${String(changes)} changes once the backup ended, new`, page(dueReadingsSql(now)));

  // The whole look, which lists every open instance and no ended one.
  const { rows: [mark] } = await patient.query({ text: "SELECT listed_mark, listed_at_epoch_ms FROM bpmn_platform.instance_readings WHERE process_instance_id = 'open-0'::bytea" });
  const beganAtEpochMs = Date.now();
  const listed = Array.from({ length: open }, (_, number) => ({ processInstanceId: `open-${String(number)}`, mark: String(mark?.listed_mark), listedAtEpochMs: beganAtEpochMs }));
  const looks = new PostgresqlInstanceLookRepository(target.runtime);
  const { beganAtEpochMs: after } = await looks.read();
  const look = { beganAtEpochMs, endedAtEpochMs: beganAtEpochMs + 1, restsUntilEpochMs: beganAtEpochMs + 5_000, listed };
  const statements: string[] = [];
  const watched = new PostgresqlInstanceLookRepository({
    query: target.runtime.query.bind(target.runtime),
    transaction: async (run) => await target.runtime.transaction(async (session) => await run({
      query: async (query: PostgresqlQuery) => {
        const began = performance.now();
        const result = await session.query(query);
        statements.push(`${query.text.trim().replaceAll(/\s+/gu, " ").slice(0, 60)} ${(performance.now() - began).toFixed(0)} ms, ${String(result.rowCount)} rows`);
        return result;
      },
    } as typeof session)),
  });
  say(`${String(ended)} ended instances have a reading that no look has deleted; each look runs with the product's limit of 5 s for a statement`);
  let at = after;
  for (let number = 1; number <= Math.ceil(ended / 20_000) + 1; number += 1) {
    const next = beganAtEpochMs + number * 10;
    await timed(`whole look ${String(number)}`, async () => {
      const told = { ...look, beganAtEpochMs: next, endedAtEpochMs: next + 1, listed: listed.map((each) => ({ ...each, listedAtEpochMs: next })) };
      assert.equal(await watched.write(at, told), true);
      at = next;
    });
    if (number === 1) for (const statement of statements) say(`  ${statement}`);
    statements.length = 0;
    const { rows: [row] } = await patient.query({ text: "SELECT count(*)::int AS count FROM bpmn_platform.instance_readings" });
    say(`  ${String(Number(row?.count) - open)} readings of ended instances are left`);
  }
  say("measured to its end");
} finally {
  await patient.close();
  await target.drop();
  await source.drop();
}
