/**
 * How long a reading takes in the checkout that this file lies in, as a process of its own with a database of its own. It lies in two: the one with the pages and the
 * one of the release before them, whose parent asks both in turns. It tells the times of each round that it is asked for.
 */
import assert from "node:assert/strict";

import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { PostgresqlInstanceLookRepository } from "@bpmn-lean/platform-recovery-runtime";

import { migratedDatabase } from "../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { seedInPortions } from "../../../../foundation/postgresql-runtime/test/support/seed-in-portions.ts";
import { copyInstance, tablesOfOne } from "../support/statement-plans.ts";
import { readingOver } from "./list-pages.engine.ts";
import type { ToldTask } from "./list-pages.engine.ts";

/** How many tasks each instance of a kind has, and how many instances there are of it. */
export const kinds = { one: [1, 300], three: [3, 300], hundred: [100, 30] } as const;
export type Kind = keyof typeof kinds;
/** `next`: one task of each instance is done and another one comes. `same`: nothing of the tasks is another than before. `many`: as `next`, and eight at once. */
export type How = "next" | "same" | "many";
export type Round = Readonly<{ kind: Kind; how: How }>;
/** So many instances made a step, and the engine's list tells it. */
export type Told = Readonly<{ instances: number; steps: number }>;
export type RoundReport = Readonly<{ isReady?: true; connectionString?: string; filled?: number; times: readonly number[]; tookMs: number; cpuMs: number; failure?: string }>;

const [label, openText] = process.argv.slice(2);
const open = Number(openText);
const database = migratedDatabase(process.env.BPMN_TEST_POSTGRES_URL!, label!);
const steps = new Map<string, number>();
const tasksOf = (id: string): readonly ToldTask[] => {
  const many = id.startsWith("open") ? 1 : kinds[id.split("-")[0] as Kind][0];
  // The task that was there longest is done at each step.
  return Array.from({ length: many }, (_, index) => ({ activation: (steps.get(id) ?? 1) + index, group: "group-0" }));
};
const tell = (report: Partial<RoundReport>): void => { process.send!({ times: [], tookMs: 0, cpuMs: 0, ...report } satisfies RoundReport); };

await database.createMigrated();
// As the product's recovery Worker has it (`config.ts`), but for the time of a statement, as filling in may take longer.
const runtime = createPostgresqlRuntime({
  connectionString: database.connectionString, applicationName: label!, maxConnections: 16, connectionTimeoutMs: 5_000, idleTimeoutMs: 60_000, queryTimeoutMs: 610_000, statementTimeoutMs: 600_000,
  lockTimeoutMs: 120_000, idleInTransactionSessionTimeoutMs: 600_000,
});
const { lists, readOnce } = readingOver(runtime, tasksOf);
/** Pages of the engine's list that show each of them with this number of steps. */
async function show(ids: readonly string[], made: number): Promise<void> {
  const beganAt = Date.now() - 500;
  await runtime.query({
    text: `INSERT INTO bpmn_platform.instance_look AS stored (began_at_epoch_ms, rests_until_epoch_ms) VALUES ($1::bigint, $1::bigint + 600000)
      ON CONFLICT (singleton) DO UPDATE SET began_at_epoch_ms = excluded.began_at_epoch_ms, rests_until_epoch_ms = excluded.rests_until_epoch_ms, unshown_since_epoch_ms = NULL`,
    values: [beganAt],
  });
  const look = new PostgresqlInstanceLookRepository(runtime);
  for (let first = 0; first < ids.length; first += 1_000) {
    const now = Date.now();
    await look.writePage(beganAt, {
      beganAtEpochMs: now, endedAtEpochMs: now + 1, listed: ids.slice(first, first + 1_000).map((processInstanceId) => ({ processInstanceId, mark: `run:${String(made)}`, listedAtEpochMs: now })),
    });
  }
}
const due = async (): Promise<number> => Number((await runtime.query({ text: "SELECT count(*) AS count FROM bpmn_platform.instance_readings WHERE due_at_epoch_ms IS NOT NULL" })).rows[0]!.count);
/** Starts them and brings them to rest. One that the list never showed is read again after a while, and so would be each of its copies. */
async function startAtRest(ids: readonly string[]): Promise<void> {
  await lists.start(...ids);
  for (const id of ids) await readOnce(id);
  await show(ids, 1);
  for (const id of ids) await readOnce(id);
}
await startAtRest(["open-0"]);
await seedInPortions({ first: 1, last: open - 1 }, async (first, last) => { await copyInstance(runtime, "open-0", first, last); });
await runtime.query({ text: "UPDATE bpmn_platform.work_snapshot_control SET population_head = $1", values: [open] });
await runtime.query({ text: "UPDATE bpmn_platform.operate_incident_snapshot_control SET population_head = $1", values: [open] });
const idsOf = (kind: Kind): readonly string[] => Array.from({ length: kinds[kind][1] }, (_, index) => `${kind}-${String(index)}`);
for (const kind of Object.keys(kinds) as Kind[]) {
  await startAtRest(idsOf(kind));
}
for (const table of tablesOfOne) await runtime.query({ text: `VACUUM (ANALYZE) bpmn_platform.${table}` });
const wanted = open + Object.values(kinds).reduce((sum, [, many]) => sum + many, 0);
const { rows: [counted] } = await runtime.query({ text: "SELECT (SELECT count(*) FROM bpmn_platform.open_instances) AS open_ones, (SELECT count(*) FROM bpmn_platform.work_open_tasks) AS tasks" });
assert.deepEqual([Number(counted!.open_ones), Number(counted!.tasks), await due()], [wanted, open + Object.values(kinds).reduce((sum, [tasks, many]) => sum + tasks * many, 0), 0], "THE FILL IS WRONG, nothing was measured");
assert.deepEqual(lists.reported, []);

async function tellOfSteps({ instances, steps: made }: Told): Promise<void> {
  // The list also shows by now what the instances of the rounds did, of which each of a kind made the same steps.
  for (const kind of Object.keys(kinds) as Kind[]) await show(idsOf(kind), steps.get(idsOf(kind)[0]!) ?? 1);
  await show(Array.from({ length: instances }, (_, index) => `open-${String(index + 1)}`), made);
  assert.equal(await due(), instances, "other instances are due than those of which the list told");
}

process.on("message", (message: Round | Told | Readonly<{ stop: true }>) => {
  void (async () => {
    if ("stop" in message) {
      await runtime.close();
      await database.drop();
      process.exit(0);
    }
    const times: number[] = [];
    try {
      if ("instances" in message) {
        await tellOfSteps(message);
        tell({});
        return;
      }
      const ids = [...idsOf(message.kind)];
      if (message.how !== "same") for (const id of ids) steps.set(id, (steps.get(id) ?? 1) + 1);
      for (const id of ids) lists.engine.stepsMade(id, steps.get(id) ?? 1);
      const [began, cpu] = [performance.now(), process.cpuUsage()];
      await Promise.all(Array.from({ length: message.how === "many" ? 8 : 1 }, async () => {
        for (let id = ids.pop(); id !== undefined; id = ids.pop()) {
          const before = performance.now();
          await readOnce(id);
          times.push(performance.now() - before);
        }
      }));
      const { user, system } = process.cpuUsage(cpu);
      tell({ times, tookMs: performance.now() - began, cpuMs: (user + system) / 1_000, ...(lists.reported.length === 0 ? {} : { failure: String(lists.reported[0]) }) });
    } catch (error: unknown) {
      tell({ failure: error instanceof Error ? error.stack ?? error.message : String(error) });
    }
  })();
});
tell({ isReady: true, filled: wanted, connectionString: database.connectionString });
