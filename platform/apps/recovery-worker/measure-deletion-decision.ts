/** Only on a measuring branch: what migration 0065 and the decision to delete cost beside many instances, and what a start notices of it. Called with the ended and the open instances and the versions. */
import { setTimeout as pause } from "node:timers/promises";

import { PostgresqlProcessInstanceRepository } from "@bpmn-lean/platform-operate";
import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { PostgresqlWorkRepository } from "@bpmn-lean/platform-work";

import { migratedDatabase } from "../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { processPublication } from "../../modules/operate/test/support/process-instance-repository-contract.ts";
import { decideDeletions } from "./dist/deletion-decision.js";

const [ended, open, versions] = process.argv.slice(2, 5).map(Number) as [number, number, number];
const instances = "bpmn_platform.operate_process_instances";
const tell = (text: string): void => { console.log(`READING ${String(ended)} ended: ${text}`); };
let missed = 0;
const bar = (name: string, isMet: boolean, text: string): void => { if (!isMet) missed += 1; tell(`${isMet ? "met" : "MISSED"} ${name}: ${text}`); };
const at = (values: readonly number[], share: number): number => { const sorted = values.toSorted((one, other) => one - other); return sorted[Math.min(sorted.length - 1, Math.floor(sorted.length * share))] ?? Number.NaN; };
const spread = (values: readonly number[]): string => `${String(values.length)} values, half below ${at(values, 0.5).toFixed(1)} ms, 95 % below ${at(values, 0.95).toFixed(1)} ms, 99 % below ${at(values, 0.99).toFixed(1)} ms, longest ${at(values, 1).toFixed(1)} ms`;
const timed = async (work: () => Promise<unknown>): Promise<number> => { const from = performance.now(); await work(); return performance.now() - from; };

const store = migratedDatabase(process.env["BPMN_TEST_POSTGRES_URL"]!, "deletion-decision-cost");
await store.create();
await store.migrate(64);
/** Not the Worker's, whose time limits it keeps: it fills and looks. */
const own = createPostgresqlRuntime({
  connectionString: store.connectionString, applicationName: "measure", maxConnections: 4, connectionTimeoutMs: 5_000, idleTimeoutMs: 30_000, queryTimeoutMs: 1_800_000,
  statementTimeoutMs: 1_800_000, lockTimeoutMs: 60_000, idleInTransactionSessionTimeoutMs: 60_000,
});
const number = async (text: string): Promise<number> => Number((await own.query({ text })).rows[0]!["n"]);
/** Stores rows without those that they refer to. */
const fill = async (text: string, ...values: unknown[]): Promise<void> => {
  await own.transaction(async (session) => {
    await session.query({ text: "SET LOCAL session_replication_role = replica" });
    await session.query({ text, values });
  });
};
await fill("INSERT INTO bpmn_platform.definition_history_days (process_id, version, kind, days) SELECT convert_to('P' || (n / 50), 'UTF8'), n % 50 + 1, 'days', 30 FROM generate_series(0, $1::int - 1) AS n", versions);
const id = "convert_to('order-' || md5(n::text), 'UTF8')";
// Half of the ended instances are of the first version, the others of all alike. Every second one is past its days. Each has three entries of the action history.
for (let from = 1; from <= ended + open; from += 50_000) {
  const range = [from, Math.min(ended + open, from + 49_999), ended];
  await fill(`INSERT INTO ${instances} (process_instance_id, process_id, definition_version, source_sha256, public_identity_json, process_locator, observation, population_ordinal, counted, has_part, ended_at_epoch_ms)
    SELECT ${id}, convert_to('P' || (v / 50), 'UTF8'), v % 50 + 1, repeat('0', 64), json_build_object('processInstanceId', 'order-' || md5(n::text), 'filled', repeat('x', 400))::text, ${id},
      CASE WHEN n <= $3 THEN 'closed' ELSE 'active' END, n, n <= $3, true, CASE WHEN n <= $3 THEN floor(extract(epoch FROM clock_timestamp()) * 1000)::bigint - (CASE WHEN n % 4 < 2 THEN 31 ELSE 1 END)::bigint * 86400000 - n END
    FROM (SELECT n, CASE WHEN n <= $3 AND n % 2 = 0 THEN 0 WHEN n <= $3 THEN (n / 2) % $4::int ELSE n % $4::int END AS v FROM generate_series($1::int, $2::int) AS n) AS one`, ...range, versions);
  await fill(`INSERT INTO bpmn_platform.work_processes (process_instance_id, public_instance_json, work_locator, observation, population_ordinal, has_part)
    SELECT ${id}, repeat('x', 400), ${id}, CASE WHEN n <= $3 THEN 'closed' ELSE 'active' END, n, true FROM generate_series($1::int, $2::int) AS n`, ...range);
  await fill(`INSERT INTO bpmn_platform.confirmed_process_instances (process_instance_id, public_instance_json, work_locator, state, operate_pending, work_pending)
    SELECT ${id}, repeat('x', 400), ${id}, 'confirmed', false, false FROM generate_series($1::int, $2::int) AS n WHERE $3::int > 0`, ...range);
  if (from <= ended) await fill(`INSERT INTO bpmn_platform.work_audit_outbox (ordinal, event_id, action_id, action_outcome, event_json, delivered, hosting_process_instance_id, reading_owed)
    SELECT (n - 1) * 3::bigint + e, convert_to('e' || n || '-' || e, 'UTF8'), convert_to('a' || n || '-' || e, 'UTF8'), 'committed', repeat('x', 300), true, ${id}, false
    FROM generate_series($1::int, LEAST($2::int, $3::int)) AS n, generate_series(1, 3) AS e`, ...range);
}
for (const control of ["operate_incident_snapshot_control", "work_snapshot_control"]) await own.query({ text: `UPDATE bpmn_platform.${control} SET population_head = $1`, values: [ended + open] });
for (const table of ["operate_process_instances", "work_processes", "confirmed_process_instances", "work_audit_outbox"]) await own.query({ text: `VACUUM (ANALYZE, PARALLEL 0) bpmn_platform.${table}` });
const past = await number(`SELECT count(*)::int AS n FROM ${instances} WHERE counted AND ended_at_epoch_ms < floor(extract(epoch FROM clock_timestamp()) * 1000)::bigint - 30 * 86400000::bigint`);
const filled = [
  await number(`SELECT count(*)::int AS n FROM ${instances} WHERE counted`), await number(`SELECT count(*)::int AS n FROM ${instances} WHERE NOT counted`), await number("SELECT count(*)::int AS n FROM bpmn_platform.work_processes"),
  await number("SELECT count(*)::int AS n FROM bpmn_platform.confirmed_process_instances"), await number("SELECT count(*)::int AS n FROM bpmn_platform.work_audit_outbox"),
];
bar("filled", JSON.stringify(filled) === JSON.stringify([ended, open, ended + open, ended + open, ended * 3]) && Math.abs(past - ended / 2) <= 2, `${filled.join(", ")} ended, open, work registrations, starts and entries; ${String(past)} past their days`);

const migratedIn = await timed(async () => { await store.migrate(); });
bar("migration 0065", migratedIn <= 120_000, `${(migratedIn / 1_000).toFixed(1)} s for it and the check of all before`);

await own.query({ text: "ALTER TABLE bpmn_platform.operate_history_deletion_changes DROP CONSTRAINT operate_history_deletion_changes_not_yet_check" });
const decide = async () => await store.runtime.transaction(decideDeletions);
const off: number[] = [];
for (let round = 0; round < 100; round += 1) off.push(await timed(decide));
bar("turned off", at(off, 0.5) <= 5, spread(off));

const operate = new PostgresqlProcessInstanceRepository(store.runtime);
const work = new PostgresqlWorkRepository(store.runtime);
let begun = 0;
const start = async (): Promise<void> => {
  begun += 1;
  const publication = processPublication(`new-${String(begun)}`);
  await operate.recordConfirmed(publication);
  await work.recordConfirmedProcessInstance(publication);
};
const alone: number[] = [];
for (let round = 0; round < 300; round += 1) { alone.push(await timed(start)); await pause(20); }
tell(`a start without decisions: ${spread(alone)}`);

await own.query({ text: "INSERT INTO bpmn_platform.operate_history_deletion_changes (revision, actor_id, changed_at_epoch_ms, is_on, default_days, deletes_from_epoch_ms) VALUES (1, 'measure'::bytea, 1, true, NULL, 1)" });
// At full speed, which is far more than the pace of the product will be, with starts beside it.
const [decisions, beside]: [number[], number[]] = [[], []];
let [deleted, heldBack, goesOn] = [0, 0, true];
const starting = (async () => { while (goesOn) { beside.push(await timed(start)); await pause(20); } })();
const from = performance.now();
for (let round = 0; round < 1_000 && performance.now() - from < 600_000; round += 1) {
  let told = { deleted: 0, heldBack: 0 };
  decisions.push(await timed(async () => { told = await decide(); }));
  deleted += told.deleted;
  heldBack += told.heldBack;
  if (told.deleted === 0) break;
}
const seconds = (performance.now() - from) / 1_000;
goesOn = false;
await starting;
const expected = Math.min(past, 50_000);
bar("decided", deleted === expected && heldBack === 0, `${String(deleted)} deleted of ${String(expected)}, ${String(heldBack)} held back, in ${seconds.toFixed(1)} s`);
bar("one decision of 50", at(decisions, 0.99) <= 250, `${spread(decisions)}; the last hundred: ${spread(decisions.slice(-100))}`);
bar("a start beside it", at(beside, 0.95) <= Math.max(2 * at(alone, 0.95), at(alone, 0.95) + 50), spread(beside));
const marks = [
  await number(`SELECT count(*)::int AS n FROM ${instances} WHERE observation = 'deleted'`), await number("SELECT count(*)::int AS n FROM bpmn_platform.work_processes WHERE observation = 'deleted'"),
  await number("SELECT count(*)::int AS n FROM bpmn_platform.confirmed_process_instances WHERE state = 'deleted'"),
];
const wrong = await number(`SELECT count(*)::int AS n FROM ${instances} AS one JOIN bpmn_platform.confirmed_process_instances AS start USING (process_instance_id) JOIN bpmn_platform.work_processes AS work USING (process_instance_id)
  WHERE (one.observation = 'deleted') <> (start.state = 'deleted') OR (one.observation = 'deleted') <> (work.observation = 'deleted')
    OR (one.observation = 'deleted' AND one.ended_at_epoch_ms > start.deleted_at_epoch_ms - 30 * 86400000::bigint)`);
const { rows: [lost] } = await own.query({ text: "SELECT work_records::int AS work, operate_records::int AS operate FROM bpmn_platform.lost_instance_records" });
bar("counts", marks.every((count) => count === deleted) && wrong === 0 && lost!["work"] === 0 && lost!["operate"] === 0, `${marks.join(", ")} marked in the three records, ${String(wrong)} that differ or were too young, lost ${JSON.stringify(lost)}`);
// No instance is past its days now.
await own.query({ text: "UPDATE bpmn_platform.definition_history_days SET days = 2000000000" });
const idle: number[] = [];
for (let round = 0; round < 20; round += 1) idle.push(await timed(decide));
bar("nothing due", at(idle, 1) <= 2_500, spread(idle));

tell(missed === 0 ? "all bars met" : `${String(missed)} bars MISSED`);
await own.close();
await store.drop();
process.exitCode = missed === 0 ? 0 : 1;
