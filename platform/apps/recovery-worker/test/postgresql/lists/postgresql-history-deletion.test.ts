/** When ended instances ended, the setting for their deletion and what would go, over PostgreSQL, and that none of it goes through all instances. */
import assert from "node:assert/strict";
import { after, before, beforeEach, test } from "node:test";

import { HistoryDeletionService, OperatePostgresqlRecoveryFamily, PostgresqlHistoryDeletionRepository, PostgresqlHistoryDeletionStep, PostgresqlOperateRecoveryCandidateSource } from "@bpmn-lean/platform-operate";
import type { PostgresqlQuery, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { untilOneWaits } from "../../../../../foundation/postgresql-runtime/test/support/lock-waits.ts";
import { migratedDatabase } from "../../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { seedInPortions } from "../../../../../foundation/postgresql-runtime/test/support/seed-in-portions.ts";
import { explain, planSettings, rowsSeen } from "../../support/statement-plans.ts";
import type { PlanNode } from "../../support/statement-plans.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
const day = 86_400_000;
const instances = "bpmn_platform.operate_process_instances";

if (baseUrl === undefined) {
  test("the deletion of ended instances requires the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const database = migratedDatabase(baseUrl, "history-deletion");
  const { runtime } = database;
  const repository = new PostgresqlHistoryDeletionRepository(runtime);
  const ask = async (text: string, ...values: unknown[]) => (await runtime.query({ text, values })).rows;
  before(async () => { await database.createMigrated(); });
  after(async () => { await database.drop(); });
  beforeEach(async () => {
    await runtime.transaction(async (session) => {
      await session.query({ text: "SET LOCAL session_replication_role = replica" });
      for (const table of ["operate_process_instances", "definition_history_days", "operate_history_deletion_changes", "operate_history_deletion_count"]) await session.query({ text: `DELETE FROM bpmn_platform.${table}` });
    });
    numbered = 0;
  });

  const none = { instances: 0, versions: [] };
  let numbered = 0;
  /** Stores `count` instances of a version, `age` days after their end, or `null` where nobody noted it; `wholeness` says what their history is. */
  const store = async (processId: string, version: number, count: number, age: number | null, wholeness: "ended" | "open" | "notWhole" = "ended") => {
    const begin = numbered;
    numbered += count;
    await seedInPortions({ first: begin + 1, last: begin + count }, async (first, last) => {
      await ask(`
        INSERT INTO ${instances} (process_instance_id, process_id, definition_version, source_sha256, public_identity_json, process_locator, observation, population_ordinal, counted, ended_at_epoch_ms)
        SELECT convert_to('order-' || number, 'UTF8'), convert_to($3, 'UTF8'), $4, repeat('0', 64), '{}', convert_to('order-' || number, 'UTF8'),
          CASE WHEN $6 = 'open' THEN 'active' ELSE 'closed' END, number, $6 = 'ended', floor(extract(epoch FROM clock_timestamp()) * 1000)::bigint - ($5::float8 * ${String(day)})::bigint
        FROM generate_series($1::bigint, $2::bigint) AS number
      `, first, last, processId, version, age, wholeness);
    });
  };
  const keep = async (processId: string, version: number, kind: string, days: number | null = null) => {
    await runtime.transaction(async (session) => {
      // The stored version itself plays no part.
      await session.query({ text: "SET LOCAL session_replication_role = replica" });
      await session.query({
        text: "INSERT INTO bpmn_platform.definition_history_days (process_id, version, kind, days, stated, read_again_at_epoch_ms) VALUES (convert_to($1, 'UTF8'), $2, $3, $4, $5, $6)",
        values: [processId, version, kind, days, kind === "notUnderstood" ? "a year" : null, kind === "notRead" ? 0 : null],
      });
    });
  };
  const isDue = async () => (await new PostgresqlOperateRecoveryCandidateSource(runtime).listCandidateKeys(OperatePostgresqlRecoveryFamily.HistoryDeletion, 10)).map((key) => Buffer.from(key).toString()).length === 1;
  /** One item of a recovery Worker. */
  const turn = async (over: Pick<PostgresqlRuntime, "query"> = runtime) => { await runtime.transaction((await new PostgresqlHistoryDeletionStep(over).step()).apply); };
  const numbers = async () => {
    const counted = await repository.counted();
    if (counted === null) return null;
    const { countedAtEpochMs, ...others } = counted;
    assert.ok(Math.abs(countedAtEpochMs - await runtime.databaseClockEpochMs()) < 5_000);
    return others;
  };
  const undated = async () => Number((await ask(`SELECT count(*) AS count FROM ${instances} WHERE counted AND ended_at_epoch_ms IS NULL`))[0]?.count);

  test("ended instances of which nobody noted the end get the time at which they are found, a thousand at a time, and count only then", async () => {
    await keep("Order", 1, "days", 0);
    await store("Order", 1, 2_500, null);
    await store("Order", 1, 1, 400);
    const earlier = await runtime.databaseClockEpochMs();
    for (const left of [1_500, 500, 0]) {
      assert.equal(await isDue(), true);
      await turn();
      assert.deepEqual([await undated(), await numbers()], [left, null]);
    }
    await turn();
    assert.deepEqual(await numbers(), { revision: 0, due: 2_501, dueSoon: 0, withoutDays: 0, notUnderstood: none, notRead: none, notWhole: 0 });
    assert.equal(await isDue(), false);
    const ages = await ask(`SELECT count(*)::int AS count, ended_at_epoch_ms >= $1 AS now FROM ${instances} GROUP BY 2 ORDER BY 1`, earlier);
    assert.deepEqual(ages, [{ count: 1, now: false }, { count: 2_500, now: true }], "a time that is there stays");
  });

  test("a Worker from before the migration notes an end without a time and takes one back, and neither fails nor ends a history early", async () => {
    await keep("Order", 1, "days", 0);
    await store("Order", 1, 1, 400);
    await ask(`UPDATE ${instances} SET counted = false`);
    await turn();
    assert.deepEqual([(await numbers())?.due, (await numbers())?.notWhole], [0, 1], "its history is not whole, whatever time stands there");
    await store("Order", 1, 1, null);
    assert.equal(await isDue(), true);
    await turn();
    await turn();
    assert.equal((await numbers())?.due, 1);
  });

  test("an instance that another transaction holds does not keep the others waiting", async () => {
    await store("Order", 1, 3, null);
    await runtime.transaction(async (session) => {
      await session.query({ text: `SELECT 1 FROM ${instances} WHERE process_instance_id = 'order-2'::bytea FOR UPDATE` });
      await turn();
      assert.equal(await undated(), 1);
    });
    await turn();
    assert.equal(await undated(), 0);
  });

  test("what would go is told by the days of each version, and the default stands in where the model names none and nowhere else", async () => {
    await keep("Order", 1, "days", 90);
    await keep("Order", 2, "none");
    await keep("Order", 3, "notUnderstood");
    await keep("Order", 4, "notRead");
    await keep("Bill", 7, "notUnderstood");
    await keep("Bill", 8, "notUnderstood");
    await keep("Bill", 9, "days", 2_147_483_647);
    for (const [age, count] of [[91, 1], [89, 2], [61, 4], [59, 8]] as const) for (const version of [1, 2]) await store("Order", version, count, age);
    await store("Order", 3, 3, 9_000);
    await store("Bill", 7, 2, 9_000);
    await store("Bill", 9, 1, 9_000);
    await store("Order", 4, 5, 9_000);
    // A server from before the days were read stored this version.
    await store("Order", 5, 6, 9_000);
    await store("Order", 1, 7, 9_000, "notWhole");
    await store("Order", 1, 9, 9_000, "open");
    await turn();
    const kept = { notUnderstood: { instances: 5, versions: [{ processId: "Bill", version: 7 }, { processId: "Order", version: 3 }] }, notRead: { instances: 11, versions: [{ processId: "Order", version: 4 }, { processId: "Order", version: 5 }] }, notWhole: 7 };
    assert.deepEqual(await numbers(), { revision: 0, due: 1, dueSoon: 6, withoutDays: 15, ...kept });
    assert.equal(await isDue(), false);

    const switchOf = new HistoryDeletionService({ repository, canBeTurnedOn: false });
    assert.equal((await switchOf.change("anna", 1, { isOn: false, defaultDays: 60 })).kind, "changed");
    assert.equal(await isDue(), true, "the numbers were made for the setting before");
    await turn();
    assert.deepEqual(await numbers(), { revision: 1, due: 8, dueSoon: 14, withoutDays: 0, ...kept });
  });

  test("a version without a record of its days lets no instance go, whatever the default is", async () => {
    await keep("Order", 2, "none");
    await store("Order", 1, 3, 9_000);
    await store("Order", 2, 1, 9_000);
    assert.equal((await new HistoryDeletionService({ repository, canBeTurnedOn: false }).change("anna", 1, { isOn: false, defaultDays: 0 })).kind, "changed");
    await turn();
    assert.deepEqual(await numbers(), { revision: 1, due: 1, dueSoon: 0, withoutDays: 0, notUnderstood: none, notRead: { instances: 3, versions: [{ processId: "Order", version: 1 }] }, notWhole: 0 });
  });

  test("the numbers are made anew after ten minutes, and where the clock was set back", async () => {
    await turn();
    for (const [by, expected] of [[-590_000, false], [-610_000, true], [60_000, true]] as const) {
      await ask("UPDATE bpmn_platform.operate_history_deletion_count SET counted_at_epoch_ms = floor(extract(epoch FROM clock_timestamp()) * 1000)::bigint + $1::bigint", by);
      assert.equal(await isDue(), expected, String(by));
    }
  });

  test("of two servers that change the same setting at once one is told that it came second", async () => {
    // Each query has a session of its own, as those of two servers have.
    const services = [0, 1].map(() => new HistoryDeletionService({ repository: new PostgresqlHistoryDeletionRepository(runtime), canBeTurnedOn: false }));
    let second: Promise<unknown> | undefined;
    await runtime.transaction(async (session) => {
      await session.query({ text: "INSERT INTO bpmn_platform.operate_history_deletion_changes VALUES (1, 'anna'::bytea, 1, false, 90, NULL)" });
      second = services[1]!.change("ben", 1, { isOn: false, defaultDays: 30 });
      await untilOneWaits(runtime);
    });
    assert.deepEqual(await second, { kind: "conflict" });
    const both = await Promise.all(services.map(async (service, index) => await service.change(`person-${String(index)}`, 2, { isOn: false, defaultDays: index })));
    assert.deepEqual(both.map(({ kind }) => kind).toSorted(), ["changed", "conflict"]);
    assert.deepEqual((await repository.changes(20)).changes.map(({ revision }) => revision), [2, 1]);
    for (let revision = 3; revision <= 11; revision += 1) assert.equal((await services[0]!.change("anna", revision, { isOn: false, defaultDays: revision })).kind, "changed");
    const last = (await repository.changes(3)).changes;
    assert.deepEqual(last.map(({ revision, defaultDays }) => [revision, defaultDays]), [[11, 11], [10, 10], [9, 9]]);
  });

  test("nobody can turn the deletion on, not even past the server, as long as no release deletes", async () => {
    const wish = { isOn: true, defaultDays: null };
    assert.deepEqual(await new HistoryDeletionService({ repository, canBeTurnedOn: false }).change("anna", 1, wish), { kind: "notAvailable" });
    await assert.rejects(new HistoryDeletionService({ repository, canBeTurnedOn: true }).change("anna", 1, wish), { code: "23514" });
    assert.deepEqual((await repository.changes(20)).changes, []);
  });

  test("no number goes beyond ten thousand, and a damaged name takes no other number away", async () => {
    await keep("Order", 1, "days", 1);
    await keep("Bad", 1, "notUnderstood");
    await keep("Order", 4, "none");
    for (const [version, count] of [[1, 10_100], [2, 10_100], [4, 10_100]] as const) await store("Order", version, count, 2);
    for (let version = 10; version <= 20; version += 1) await store("Order", version, 1, 2);
    await store("Order", 3, 10_100, 2, "notWhole");
    await store("Bad", 1, 1, 2);
    await runtime.transaction(async (session) => {
      await session.query({ text: "SET LOCAL session_replication_role = replica" });
      for (const table of ["operate_process_instances", "definition_history_days"]) await session.query({ text: `UPDATE bpmn_platform.${table} SET process_id = '\\xff'::bytea WHERE process_id = 'Bad'::bytea` });
    });
    await turn();
    assert.deepEqual(await numbers(), { revision: 0, due: 10_000, dueSoon: 0, withoutDays: 10_000, notUnderstood: { instances: 1, versions: [] }, notRead: { instances: 10_000, versions: [2, ...Array.from({ length: 9 }, (_, index) => index + 10)].map((version) => ({ processId: "Order", version })) }, notWhole: 10_000 });
  });

  /** The rows that the steps of a plan looked at in the instances, and the steps that did. */
  function rowsOf(node: PlanNode): Readonly<{ rows: number; steps: string }> {
    const isScan = node["Relation Name"] === "operate_process_instances" || (node["Index Name"] ?? "").startsWith("operate_process_instances");
    const own = isScan ? { rows: rowsSeen(node), steps: `${node["Node Type"]} ${node["Index Name"] ?? ""} ${String(rowsSeen(node))}; ` } : { rows: 0, steps: "" };
    return (node.Plans ?? []).map(rowsOf).reduce((all, { rows, steps }) => ({ rows: all.rows + rows, steps: all.steps + steps }), own);
  }

  test("neither open instances nor ended ones within their days cost anything, whatever PostgreSQL knows of the table", async (context) => {
    // Ten versions, each with one instance past its days, one that soon is, and many that are neither.
    for (let version = 1; version <= 10; version += 1) {
      await keep("Order", version, "days", 90);
      await store("Order", version, 1, 91);
      await store("Order", version, 1, 70);
    }
    const sent: PostgresqlQuery[] = [];
    const over = { query: async (query: PostgresqlQuery) => { sent.push(query); return await runtime.query(query); } } as unknown as PostgresqlRuntime;
    await turn(over);
    await new PostgresqlOperateRecoveryCandidateSource(over).listCandidateKeys(OperatePostgresqlRecoveryFamily.HistoryDeletion, 10);
    assert.equal(sent.length, 3, "the search for an end without a time, the count, and the look for what is due");
    const seen = async (note: string) => {
      const all: Record<string, number> = {};
      for (const [index, query] of sent.entries()) for (const [setting, statement] of Object.entries(planSettings(["operate_process_instances"]))) {
        const { Plan: plan, "Execution Time": ms } = await explain(runtime, "ANALYZE, BUFFERS", query, statement);
        const { rows, steps } = rowsOf(plan);
        all[`statement ${String(index + 1)}, ${setting}`] = rows;
        context.diagnostic(`${note}, statement ${String(index + 1)}, ${setting}: ${String(rows)} rows, ${String(ms)} ms: ${steps}`);
      }
      return all;
    };
    await ask(`VACUUM (ANALYZE) ${instances}`);
    const before = await seen("few");
    for (let version = 1; version <= 10; version += 1) {
      await store("Order", version, 2_000, 10);
      await store("Order", version, 2_000, null, "open");
    }
    await ask(`VACUUM (ANALYZE) ${instances}`);
    const after = await seen("many");
    assert.deepEqual(Object.entries(after).filter(([name, rows]) => rows > 200 || rows > before[name]! + 20), []);
  });
}
