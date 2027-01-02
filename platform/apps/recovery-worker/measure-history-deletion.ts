/** Only on a measuring branch: what the end of instances, the count of what would go and the look of the page cost beside many instances. Called with the ended and the open instances and the versions. */
import { setTimeout as pause } from "node:timers/promises";

import { HistoryDeletionService, OperatePostgresqlRecoveryFamily, PostgresqlHistoryDeletionRepository, PostgresqlHistoryDeletionStep, PostgresqlOperateRecoveryCandidateSource } from "@bpmn-lean/platform-operate";
import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlQuery, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { migratedDatabase } from "../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { rowsSeen } from "./test/support/statement-plans.ts";
import type { PlanNode } from "./test/support/statement-plans.ts";

const [ended, open, versions] = process.argv.slice(2, 5).map(Number) as [number, number, number];
const day = 86_400_000;
const instances = "bpmn_platform.operate_process_instances";
const tell = (text: string): void => { console.log(`READING ${String(ended)} ended: ${text}`); };
let missed = 0;
const bar = (name: string, isMet: boolean, text: string): void => { if (!isMet) missed += 1; tell(`${isMet ? "met" : "MISSED"} ${name}: ${text}`); };
const at = (values: readonly number[], share: number): number => { const sorted = values.toSorted((one, other) => one - other); return sorted[Math.min(sorted.length - 1, Math.floor(sorted.length * share))] ?? Number.NaN; };
const spread = (values: readonly number[]): string => `${String(values.length)} values, half below ${at(values, 0.5).toFixed(1)} ms, 99 % below ${at(values, 0.99).toFixed(1)} ms, longest ${at(values, 1).toFixed(1)} ms`;
const timed = async (work: () => Promise<unknown>): Promise<number> => { const from = performance.now(); await work(); return performance.now() - from; };

const store = migratedDatabase(process.env["BPMN_TEST_POSTGRES_URL"]!, "history-deletion-cost");
await store.create();
await store.migrate(63);
/** Not the Worker's, whose time limits it keeps: it fills and looks. */
const own = createPostgresqlRuntime({
  connectionString: store.connectionString, applicationName: "measure", maxConnections: 4, connectionTimeoutMs: 5_000, idleTimeoutMs: 30_000, queryTimeoutMs: 1_800_000,
  statementTimeoutMs: 1_800_000, lockTimeoutMs: 60_000, idleInTransactionSessionTimeoutMs: 60_000,
});
const number = async (text: string): Promise<number> => Number((await own.query({ text })).rows[0]!["n"]);
const logNow = async (): Promise<number> => await number("SELECT (pg_current_wal_lsn() - '0/0'::pg_lsn)::float8 AS n");
const sizes = async (): Promise<string> => {
  const { rows: [row] } = await own.query({ text: `SELECT pg_table_size('${instances}')::text AS rows, pg_indexes_size('${instances}')::text AS indexes, pg_current_wal_lsn() - '0/0'::pg_lsn AS log` });
  const mb = (bytes: unknown): string => `${(Number(bytes) / 1_048_576).toFixed(0)} MB`;
  return `table ${mb(row!["rows"])}, indexes ${mb(row!["indexes"])}, log so far ${mb(row!["log"])}`;
};

// Half of the ended instances are of the first version, the others of all versions alike. Of ten versions six name days, two none, one days that were not understood, and one was not read.
await own.transaction(async (session) => {
  await session.query({ text: "SET LOCAL session_replication_role = replica" });
  await session.query({
    text: `INSERT INTO bpmn_platform.definition_history_days (process_id, version, kind, days, stated, read_again_at_epoch_ms)
      SELECT convert_to('P' || (n / 50), 'UTF8'), n % 50 + 1, CASE WHEN n % 10 < 6 THEN 'days' WHEN n % 10 < 8 THEN 'none' WHEN n % 10 = 8 THEN 'notUnderstood' ELSE 'notRead' END,
        CASE WHEN n % 10 < 6 THEN 90 * (n % 3 + 1) END, CASE WHEN n % 10 = 8 THEN 'P1Y'::bytea END, CASE WHEN n % 10 = 9 THEN 9000000000000 END
      FROM generate_series(0, $1::int - 1) AS n`, values: [versions],
  });
});
for (let from = 1; from <= ended + open; from += 50_000) {
  await own.query({
    text: `INSERT INTO ${instances} (process_instance_id, process_id, definition_version, source_sha256, public_identity_json, process_locator, observation, population_ordinal, counted, has_part)
      SELECT convert_to('order-' || md5(n::text), 'UTF8'), convert_to('P' || (v / 50), 'UTF8'), v % 50 + 1, repeat('0', 64), json_build_object('processInstanceId', 'order-' || md5(n::text), 'filled', repeat('x', 400))::text,
        convert_to('order-' || md5(n::text), 'UTF8'), CASE WHEN n <= $3 THEN 'closed' ELSE 'active' END, n, n <= $3, true
      FROM (SELECT n, CASE WHEN n <= $3 AND n % 2 = 0 THEN 0 WHEN n <= $3 THEN (n / 2) % $4::int ELSE n % $4::int END AS v FROM generate_series($1::int, $2::int) AS n) AS one`,
    values: [from, Math.min(ended + open, from + 49_999), ended, versions],
  });
}
await own.query({ text: `VACUUM (ANALYZE) ${instances}` });
const filled = [await number(`SELECT count(*)::int AS n FROM ${instances} WHERE counted`), await number(`SELECT count(*)::int AS n FROM ${instances} WHERE NOT counted`), await number("SELECT count(*)::int AS n FROM bpmn_platform.definition_history_days")];
bar("filled", JSON.stringify(filled) === JSON.stringify([ended, open, versions]), `${filled.join(", ")} ended, open and versions; ${await sizes()}`);

const migratedIn = await timed(async () => { await store.migrate(); });
bar("migration 0064", migratedIn <= 120_000, `${(migratedIn / 1_000).toFixed(1)} s for it and the check of all before; ${await sizes()}`);

const step = new PostgresqlHistoryDeletionStep(store.runtime);
const repository = new PostgresqlHistoryDeletionRepository(store.runtime);
const candidates = new PostgresqlOperateRecoveryCandidateSource(store.runtime);
const isDue = async (): Promise<boolean> => (await candidates.listCandidateKeys(OperatePostgresqlRecoveryFamily.HistoryDeletion, 1_000)).length > 0;
const turn = async (): Promise<void> => { await store.runtime.transaction((await step.step()).apply); };

// While the Worker gives the times, an open instance makes a step every 50 ms, and now and then one ends.
const [turns, questions, others]: [number[], number[], number[]] = [[], [], []];
let goesOn = true;
const beside = (async () => {
  for (let index = 1; goesOn; index += 1) {
    const place = ended + 1 + index % open;
    others.push(await timed(async () => { await own.query({ text: `UPDATE ${instances} SET has_part = true WHERE process_instance_id = convert_to('order-' || md5($1::int::text), 'UTF8')`, values: [place] }); }));
    await pause(50);
  }
})();
const logBefore = await logNow();
const datedFrom = performance.now();
let isOver = false;
while (!isOver) {
  questions.push(await timed(isDue));
  turns.push(await timed(turn));
  isOver = await repository.counted() !== null;
  if (!isOver) await pause(250);
}
const datedIn = performance.now() - datedFrom;
goesOn = false;
await beside;
const undated = await number(`SELECT count(*)::int AS n FROM ${instances} WHERE counted AND ended_at_epoch_ms IS NULL`);
bar("times given", undated === 0 && datedIn <= 3_600_000, `${String(undated)} instances without a time after ${(datedIn / 60_000).toFixed(1)} minutes in ${String(turns.length)} turns; ${await sizes()}`);
const logOf = (await logNow() - logBefore) / ended / 1_024;
bar("log of the database for each time given", logOf <= 20, `${logOf.toFixed(1)} KB, which were 27 in the order of the instances' names`);
bar("one turn", at(turns, 0.99) <= 2_500, `${spread(turns)}; the last hundred: ${spread(turns.slice(-100))}`);
bar("question meanwhile", at(questions, 0.99) <= 250, `${spread(questions)}; the last hundred: ${spread(questions.slice(-100))}`);
bar("steps of other instances meanwhile", at(others, 0.99) <= 250, spread(others));

/** The numbers of the last count, and the same ones from a plain look at every ended instance. */
async function numbers(name: string): Promise<void> {
  const counted = (await repository.counted())!;
  const { rows: [plain] } = await own.query({
    text: `WITH setting AS (SELECT default_days FROM bpmn_platform.operate_history_deletion_changes ORDER BY revision DESC LIMIT 1), one AS (
        SELECT version.kind, ${String(counted.countedAtEpochMs)} - process.ended_at_epoch_ms AS age, CASE version.kind WHEN 'days' THEN version.days WHEN 'none' THEN (SELECT default_days FROM setting) END AS days
        FROM ${instances} AS process JOIN bpmn_platform.definition_history_days AS version ON version.process_id = process.process_id AND version.version = process.definition_version WHERE process.counted
      ) SELECT count(*) FILTER (WHERE age >= days::bigint * ${String(day)})::int AS due, count(*) FILTER (WHERE age < days::bigint * ${String(day)} AND age >= (days::bigint - 30) * ${String(day)})::int AS due_soon,
        count(*) FILTER (WHERE kind = 'none' AND days IS NULL)::int AS without_days, count(*) FILTER (WHERE kind = 'notUnderstood')::int AS not_understood, count(*) FILTER (WHERE kind = 'notRead')::int AS not_read FROM one`,
  });
  const expected = ["due", "due_soon", "without_days", "not_understood", "not_read"].map((key) => Math.min(Number(plain![key]), 10_000));
  const told = [counted.due, counted.dueSoon, counted.withoutDays, counted.notUnderstood.instances, counted.notRead.instances];
  bar(`numbers ${name}`, JSON.stringify(told) === JSON.stringify(expected) && counted.notWhole === 0, `due, soon, without days, not understood, not read: ${told.join(", ")}; by a plain look ${expected.join(", ")}`);
}

/** The rows that a plan looked at in the instances. */
const rowsOf = (node: PlanNode): number => ((node["Index Name"] ?? node["Relation Name"] ?? "").startsWith("operate_process_instances") ? rowsSeen(node) : 0) + (node.Plans ?? []).map(rowsOf).reduce((sum, rows) => sum + rows, 0);
async function costs(name: string, mostMs: number, mostRows: number): Promise<void> {
  const sent: PostgresqlQuery[] = [];
  const over = { query: async (query: PostgresqlQuery) => { sent.push(query); return await store.runtime.query(query); } } as unknown as PostgresqlRuntime;
  const counting: number[] = [];
  for (let round = 0; round < 10; round += 1) counting.push(await timed(async () => { await store.runtime.transaction((await new PostgresqlHistoryDeletionStep(over).step()).apply); }));
  bar(`count ${name}`, at(counting, 1) <= mostMs, spread(counting));
  for (const [index, query] of sent.slice(0, 2).entries()) {
    const { rows: [row] } = await own.query({ text: `EXPLAIN (ANALYZE, BUFFERS, FORMAT JSON) ${query.text}`, values: query.values ?? [] });
    const [{ Plan: plan }] = (row as { "QUERY PLAN": [{ Plan: PlanNode & Record<string, number> }] })["QUERY PLAN"];
    bar(`rows ${name}, statement ${String(index + 1)}`, rowsOf(plan) <= mostRows, `${String(rowsOf(plan))} rows of the instances, ${String(plan["Shared Hit Blocks"])} pages from memory and ${String(plan["Shared Read Blocks"])} from the disk`);
  }
  const asked: number[] = [];
  for (let round = 0; round < 100; round += 1) asked.push(await timed(isDue));
  bar(`question at rest ${name}`, at(asked, 0.5) <= 5, spread(asked));
  const service = new HistoryDeletionService({ repository, canBeTurnedOn: false });
  const looks: number[] = [];
  for (let round = 0; round < 100; round += 1) looks.push(await timed(async () => { await service.read(); }));
  bar(`look of a page ${name}`, at(looks, 0.99) <= 50, spread(looks));
  tell(`${name}: ${JSON.stringify(await repository.counted())}`);
  await numbers(name);
}
// One step from each version to the next, at most 10,000 entries for each of six numbers, and as many again that a plan may look at once more.
const mostRows = versions * 6 + 130_000;
await costs("right after the times were given", 2_500, mostRows);

await own.query({ text: `UPDATE ${instances} SET ended_at_epoch_ms = ended_at_epoch_ms - ((population_ordinal * 7919) % 400) * ${String(day)} WHERE counted` });
await own.query({ text: `VACUUM (ANALYZE) ${instances}` });
await costs("with ends over 400 days", 2_500, mostRows);
const answer = await new HistoryDeletionService({ repository, canBeTurnedOn: false }).change("measure", 1, { isOn: false, defaultDays: 365 });
bar("due after a change", answer.kind === "changed" && await isDue(), answer.kind);
await costs("with a default", 2_500, mostRows);
await own.query({ text: `UPDATE bpmn_platform.definition_history_days SET days = 2000000000 WHERE kind = 'days'` });
await costs("with only the default letting instances go", 2_500, mostRows);
const longest = await new HistoryDeletionService({ repository, canBeTurnedOn: false }).change("measure", 2, { isOn: false, defaultDays: 2_000_000_000 });
bar("due after the next change", longest.kind === "changed" && await isDue(), longest.kind);
await costs("with nothing past its days", 2_500, mostRows);

tell(missed === 0 ? "all bars met" : `${String(missed)} bars MISSED`);
await own.close();
await store.drop();
process.exitCode = missed === 0 ? 0 : 1;
