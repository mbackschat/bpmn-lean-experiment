/** The life of the snapshot rows of both lists over many rounds: which are written, which are deleted, and what a reader sees of it. */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { after, afterEach, before, beforeEach, test } from "node:test";
import { fileURLToPath } from "node:url";

import {
  incidentSnapshotTables,
  OperatePostgresqlRecoveryFamily,
  PostgresqlIncidentSnapshotReader,
  PostgresqlIncidentSnapshotRecoveryStep,
  PostgresqlOperateRecoveryCandidateSource,
  PostgresqlProcessInstanceRepository,
  unansweredGraceMs,
} from "@bpmn-lean/platform-operate";
import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { runPostgresqlMigrations } from "@bpmn-lean/platform-postgresql-runtime/migrations";
import {
  deleteReplacedSnapshots,
  PostgresqlRecoveryLeaseStore,
  RecoveryLoop,
  replacedSnapshotRows,
} from "@bpmn-lean/platform-recovery-runtime";
import {
  PostgresqlWorkRecoveryCandidateSource,
  PostgresqlWorkRepository,
  PostgresqlWorkSnapshotReader,
  PostgresqlWorkSnapshotRecoveryStep,
  WorkPostgresqlRecoveryFamily,
  workSnapshotTables,
} from "@bpmn-lean/platform-work";

import { processPublication } from "../../../../modules/operate/test/support/process-instance-repository-contract.ts";
import { handleReplacedSnapshots } from "../../dist/family-loops.js";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
const migrationDirectories = ["foundation/artifact-store", "modules/definitions", "modules/operate", "modules/work", "foundation/audit", "foundation/recovery-runtime"]
  .map((owner) => fileURLToPath(new URL(`../../../../${owner}/migrations`, import.meta.url)));
const maxAgeMs = 60_000;
const attempt = { get deadlineEpochMs() { return Date.now() + 10_000; } };

if (baseUrl === undefined) {
  test("replaced snapshots require the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const databaseName = `bpmn_replaced_snapshots_${randomUUID().replaceAll("-", "")}`;
  const databaseUrl = new URL(baseUrl);
  databaseUrl.pathname = `/${databaseName}`;
  const connectionString = databaseUrl.toString();
  const connect = (target: string, applicationName: string, maxConnections: number) => createPostgresqlRuntime({
    connectionString: target, applicationName, maxConnections, connectionTimeoutMs: 2_000, idleTimeoutMs: 2_000, queryTimeoutMs: 5_000,
    statementTimeoutMs: 5_000, lockTimeoutMs: 2_000, idleInTransactionSessionTimeoutMs: 5_000,
  });
  const admin = connect(baseUrl, "replaced-snapshots-admin", 1);
  const runtime = connect(connectionString, "replaced-snapshots", 12);

  before(async () => {
    await admin.query({ text: `CREATE DATABASE "${databaseName}"` });
    await runPostgresqlMigrations({ connectionString, migrationDirectories });
  });
  after(async () => {
    try { await runtime.close(); } finally {
      try { await admin.query({ text: `DROP DATABASE IF EXISTS "${databaseName}" WITH (FORCE)` }); }
      finally { await admin.close(); }
    }
  });
  beforeEach(async () => {
    await runtime.query({
      text: `
        TRUNCATE bpmn_platform.operate_process_instances, bpmn_platform.operate_incident_snapshot_control,
          bpmn_platform.operate_incident_snapshot_generations, bpmn_platform.work_processes, bpmn_platform.work_snapshot_control,
          bpmn_platform.work_snapshot_generations, bpmn_platform.recovery_leases CASCADE;
        INSERT INTO bpmn_platform.operate_incident_snapshot_control (singleton, population_head, next_generation) VALUES (true, 0, 1);
        INSERT INTO bpmn_platform.work_snapshot_control (singleton, population_head, next_generation) VALUES (true, 0, 1)
      `,
    });
  });

  const failures: unknown[] = [];
  afterEach(() => { assert.deepEqual(failures.splice(0), [], "no attempt of a cleaner failed"); });

  const operate = new PostgresqlProcessInstanceRepository(runtime);
  const work = new PostgresqlWorkRepository(runtime);
  const start = async (...ids: readonly string[]) => {
    for (const id of ids) {
      await operate.recordConfirmed(processPublication(id));
      await work.recordConfirmedProcessInstance(processPublication(id));
    }
  };

  /** Each list as its Workers and its reader have it. The engine answers for every instance but the ones named `silent…`. */
  function lists() {
    const incidents = new PostgresqlOperateRecoveryCandidateSource(runtime);
    const incidentStep = new PostgresqlIncidentSnapshotRecoveryStep({
      runtime, maxIncidentsPerProcess: 10,
      gateway: {
        observeIncidents: async ({ hostingProcessInstanceId: id }) => id.startsWith("silent") ? { status: "unavailable" } : {
          status: "observed", incidents: [], heldSteps: [], untakenSteps: { known: true, untaken: [] },
          unsupportedIncidents: [{ processInstanceId: id, elementId: "Timer", reason: "timer" }],
        },
      },
    });
    const tasks = new PostgresqlWorkRecoveryCandidateSource(runtime);
    const workStep = new PostgresqlWorkSnapshotRecoveryStep({
      runtime, maxTasks: 10, ends: { hasKnownEnd: async () => false }, catalogs: { readHumanTaskCatalog: async () => null },
      gateway: {
        observeOpenWork: async ({ hostingProcessInstanceId: id }) => id.startsWith("silent") ? { status: "unavailable" } : {
          status: "open", unsupportedTasks: [],
          openUserTasks: [{ id: { processInstanceId: id, elementId: "Review", activation: 1 }, name: "Review", state: "active",
            metadata: { assignment: { candidates: [{ kind: "group", id: "reviewers" }] } } }],
        },
      },
    });
    const incidentReader = new PostgresqlIncidentSnapshotReader({ runtime, maxAgeMs, maxProcesses: 1_000, maxIncidentsPerProcess: 10, maxIncidents: 1_000 });
    const workReader = new PostgresqlWorkSnapshotReader({ runtime, maxAgeMs, maxProcesses: 1_000, maxTasks: 1_000 });
    return [{
      name: "incidents", tables: incidentSnapshotTables, registrations: "bpmn_platform.operate_process_instances",
      list: async (refreshAfterMs = maxAgeMs) => await incidents.listCandidateKeys(OperatePostgresqlRecoveryFamily.IncidentSnapshot, 1_000, refreshAfterMs),
      prepare: async (key: Uint8Array) => await incidentStep.prepare(key, attempt),
      replaced: async () => await incidents.listCandidateKeys(OperatePostgresqlRecoveryFamily.ReplacedSnapshots, 1_000),
      end: async (id: string) => { await operate.recordObservation(id, "closed"); },
      read: async () => {
        const { value } = await incidentReader.read();
        return { told: value.unsupportedIncidents?.map(({ hostingInstance }) => hostingInstance.processInstanceId) ?? [], unread: value.unread?.causes ?? [] };
      },
    }, {
      name: "work", tables: workSnapshotTables, registrations: "bpmn_platform.work_processes",
      list: async (refreshAfterMs = maxAgeMs) => await tasks.listCandidateKeys(WorkPostgresqlRecoveryFamily.WorkSnapshot, 1_000, refreshAfterMs),
      prepare: async (key: Uint8Array) => await workStep.prepare(key, attempt),
      replaced: async () => await tasks.listCandidateKeys(WorkPostgresqlRecoveryFamily.ReplacedSnapshots, 1_000),
      end: async (id: string) => { await work.recordObservation(id, "closed"); },
      read: async () => {
        const { value } = await workReader.read();
        return { told: value.tasks.map(({ registration }) => registration.instance.processInstanceId), unread: value.unread };
      },
    }];
  }
  type List = ReturnType<typeof lists>[number];

  /** Asks every candidate once, in a new round when the last one is older than `refreshAfterMs`. */
  async function turn({ list, prepare }: List, refreshAfterMs = maxAgeMs): Promise<void> {
    for (const key of await list(refreshAfterMs)) {
      const result = await prepare(key);
      if ("apply" in result && result.apply !== undefined) await runtime.transaction(result.apply);
    }
  }
  /** A round of its own, since the one before is older than a millisecond. */
  async function round(list: List): Promise<void> {
    await runtime.query({ text: "SELECT pg_sleep(0.003)" });
    await turn(list, 1);
  }
  const rounds = async ({ tables }: List) => (await runtime.query({
    text: `
      SELECT generation::int AS generation, state, closed_count::int AS closed,
        (SELECT count(*)::int FROM ${tables.items} AS item WHERE item.generation = header.generation) AS items,
        (SELECT count(*)::int FROM ${tables.contents} AS content WHERE content.generation = header.generation) AS contents
      FROM ${tables.generations} AS header ORDER BY generation
    `,
  })).rows;
  const clean = async ({ tables }: List, rows?: number) =>
    await runtime.transaction(async (session) => await deleteReplacedSnapshots(session, tables, rows));
  /** The worker's own loop over the family of one list. */
  const cleaner = (list: List, leaseDurationMs = 30_000) => new RecoveryLoop(new PostgresqlRecoveryLeaseStore(runtime), {
    family: `${list.name}.replaced`, workerId: Uint8Array.of(1), batchSize: 10, leaseDurationMs, itemDeadlineMs: leaseDurationMs - 1, retryDelayMs: 0,
    concurrency: 1, pollingDelayMs: 1, createLeaseToken: randomUUID, listCandidateKeys: list.replaced,
    handle: async (_lease, context) => await handleReplacedSnapshots(list.tables, context),
    reportFailure: (error) => { failures.push(error); },
  });

  test("a round has rows for the open instances alone, and once replaced it goes; the list stays the same", async () => {
    await start("a", "b", "c", "ended-1", "ended-2");
    for (const list of lists()) {
      for (const id of ["ended-1", "ended-2"]) await list.end(id);
      await turn(list);
      const contents = list.name === "work" ? 3 : 0;
      assert.deepEqual(await rounds(list), [{ generation: 1, state: "completed", closed: 2, items: 3, contents }], list.name);
      assert.deepEqual(await list.replaced(), [], "the first round replaced nothing");
      assert.deepEqual((await list.read()).told, ["a", "b", "c"]);

      await list.end("b");
      await round(list);
      await round(list);
      assert.equal((await list.replaced()).length, 1);
      assert.deepEqual(await cleaner(list).runOnce(), { claimed: 1, completed: 1, retried: 0, permanentlyFailed: 0, leaseLost: 0, errors: 0 });
      assert.deepEqual(await rounds(list), [{ generation: 3, state: "completed", closed: 3, items: 2, contents: list.name === "work" ? 2 : 0 }], list.name);
      assert.deepEqual(await list.replaced(), []);
      assert.deepEqual((await list.read()).told, ["a", "c"]);
    }
  });

  test("the round being built and the marks of the complete one outlive the clean-up", async () => {
    await start("good", "silent");
    for (const list of lists()) {
      const since = async () => (await runtime.query({
        text: `SELECT generation::int AS generation, unread_cause, unread_since_at FROM ${list.tables.items} WHERE unread_cause IS NOT NULL ORDER BY generation`,
      })).rows;
      await round(list);
      await runtime.query({
        text: `UPDATE ${list.tables.items} SET unread_since_at = unread_since_at - ($1::bigint * interval '1 millisecond')`,
        values: [unansweredGraceMs + 1],
      });
      await list.list();
      assert.equal((await list.read()).unread.length, 1, list.name);
      const [first] = await since();
      assert.equal(first?.unread_cause, "unanswered");

      await round(list);
      await list.list();
      await runtime.query({ text: "SELECT pg_sleep(0.003)" });
      assert.equal((await list.list(1)).length, 2);
      assert.deepEqual((await rounds(list)).map(({ state }) => state), ["completed", "completed", "building"]);
      assert.ok(await clean(list) > 0);
      assert.deepEqual((await rounds(list)).map(({ generation, state }) => [generation, state]), [[2, "completed"], [3, "building"]]);
      assert.deepEqual((await since()).map((row) => row.unread_since_at), [first?.unread_since_at, first?.unread_since_at]);
      assert.deepEqual((await list.read()).told, ["good"]);
    }
  });

  test("two cleaners at once, one that dies in the middle of a portion and one that dies with its lease leave nothing behind and no list wrong", async () => {
    await start(...Array.from({ length: 20 }, (_, index) => `host-${String(index).padStart(2, "0")}`));
    for (const list of lists()) {
      for (let count = 0; count < 5; count += 1) await round(list);
      const whole = await rounds(list);
      await assert.rejects(runtime.transaction(async (session: PostgresqlSession) => {
        assert.equal(await deleteReplacedSnapshots(session, list.tables, 50), 50);
        throw new Error("the worker died");
      }), /the worker died/u);
      assert.deepEqual(await rounds(list), whole, "a portion goes whole or not at all");
      assert.equal(await clean(list, 50), 50);
      assert.equal((await list.read()).told.length, 20);

      const store = new PostgresqlRecoveryLeaseStore(runtime);
      const [dead] = await store.claimCandidates({
        family: `${list.name}.replaced`, candidateKeys: await list.replaced(), batchSize: 1, leaseDurationMs: 30_000, workerId: Uint8Array.of(9), createLeaseToken: randomUUID,
      });
      assert.ok(dead !== undefined);
      assert.equal((await cleaner(list).runOnce()).claimed, 0, "another worker waits for the lease");
      await runtime.query({ text: "UPDATE bpmn_platform.recovery_leases SET lease_expires_at = clock_timestamp() - interval '1 second'" });
      await Promise.all([cleaner(list).runOnce(), cleaner(list).runOnce(), clean(list), clean(list, 7)]);
      while ((await list.replaced()).length > 0) await cleaner(list).runOnce();
      assert.deepEqual((await rounds(list)).map(({ generation, items }) => [generation, items]), [[5, 20]]);
      assert.equal((await list.read()).told.length, 20);
    }
  });

  test("readers see a whole list while rounds are replaced and deleted under them", async () => {
    await start(...Array.from({ length: 10 }, (_, index) => `host-${String(index)}`));
    for (const list of lists()) {
      await turn(list);
      let over = false;
      const readers = Array.from({ length: 3 }, async () => {
        let reads = 0;
        for (; !over; reads += 1) assert.equal((await list.read()).told.length, 10, list.name);
        return reads;
      });
      const cleaners = Array.from({ length: 2 }, async () => {
        while (!over) await clean(list, 13);
      });
      try {
        for (let count = 0; count < 25; count += 1) await round(list);
      } finally {
        over = true;
      }
      for (const reads of await Promise.all(readers)) assert.ok(reads > 0);
      await Promise.all(cleaners);
      while (await clean(list) > 0);
      assert.equal((await rounds(list)).length, 1);
    }
  });

  test("an installation with many old rounds catches up in portions, each within the time of a statement", async (context) => {
    const ids = Array.from({ length: 200 }, (_, index) => `host-${String(index).padStart(3, "0")}`);
    await start(...ids);
    for (const list of lists()) {
      await turn(list);
      // The complete round becomes number 252, and 250 copies of it stand before it.
      const columns = async (table: string) => (await runtime.query({
        text: "SELECT string_agg(quote_ident(column_name), ', ') AS names FROM information_schema.columns WHERE table_schema || '.' || table_name = $1 AND column_name <> 'generation'",
        values: [table],
      })).rows[0]?.names;
      for (const table of [list.tables.generations, list.tables.items, list.tables.contents]) {
        const names = await columns(table);
        await runtime.query({ text: `INSERT INTO ${table} (generation, ${String(names)}) SELECT number, ${String(names)} FROM ${table} CROSS JOIN generate_series(2, 252) AS number` });
      }
      await runtime.query({ text: `UPDATE ${list.tables.control} SET completed_generation = 252, next_generation = 253` });
      const startedAt = performance.now();
      let slowest = 0;
      let portions = 0;
      for (; (await list.replaced()).length > 0; portions += 1) {
        const from = performance.now();
        await cleaner(list).runOnce();
        slowest = Math.max(slowest, performance.now() - from);
        if (portions % 10 === 0) assert.equal((await list.read()).told.length, 200);
      }
      const rows = 251 + 251 * 200 * (list.name === "work" ? 2 : 1);
      assert.equal(portions, Math.ceil(rows / replacedSnapshotRows));
      assert.deepEqual((await rounds(list)).map(({ generation, items }) => [generation, items]), [[252, 200]]);
      assert.equal((await list.read()).told.length, 200);
      context.diagnostic(JSON.stringify({
        evidence: "replaced-snapshots-catch-up", list: list.name, rows, portions, slowestPortionMs: Math.ceil(slowest), wallTimeMs: Math.ceil(performance.now() - startedAt),
      }));
    }
  });

  test("a round of before the closed instances were passed over still covers its population, and the next one passes them over", async () => {
    await start("a", "ended");
    for (const list of lists()) {
      await list.end("ended");
      await turn(list);
      const names = String((await runtime.query({
        text: "SELECT string_agg(quote_ident(column_name), ', ') AS names FROM information_schema.columns WHERE table_schema || '.' || table_name = $1 AND column_name NOT IN ('population_ordinal', 'process_instance_id', 'expected_observation', 'observed_at', 'unsupported_incidents_json', 'held_steps_json', 'untaken_steps_json', 'unsupported_tasks_json')",
        values: [list.tables.items],
      })).rows[0]?.names);
      await runtime.query({
        text: `
          INSERT INTO ${list.tables.items} (population_ordinal, process_instance_id, expected_observation, observed_at, ${names})
          SELECT 2, convert_to('ended', 'UTF8'), 'closed', NULL, ${names} FROM ${list.tables.items};
          UPDATE ${list.tables.generations} SET closed_count = 0
        `,
      });
      assert.deepEqual((await list.read()).told, ["a"], list.name);
      await round(list);
      await clean(list);
      assert.deepEqual((await rounds(list)).map(({ items, closed }) => [items, closed]), [[1, 1]]);
      assert.deepEqual((await list.read()).told, ["a"]);
    }
  });

  test("an instance that is left out by mistake makes the list unavailable and never short", async () => {
    for (const damage of [
      // The row of an open instance is lost, first plainly and then with the numbers made to fit as if it had been closed.
      ({ tables }: List) => `DELETE FROM ${tables.contents}; DELETE FROM ${tables.items} WHERE population_ordinal = 1`,
      ({ tables }: List) => `DELETE FROM ${tables.contents}; DELETE FROM ${tables.items} WHERE population_ordinal = 1; UPDATE ${tables.generations} SET closed_count = closed_count + 1, observed_after_at = (SELECT min(observed_at) FROM ${tables.items})`,
      ({ tables }: List) => `UPDATE ${tables.generations} SET closed_count = 0`,
      ({ registrations }: List) => `DELETE FROM ${registrations} WHERE population_ordinal = 3`,
    ]) {
      await runtime.query({ text: "TRUNCATE bpmn_platform.operate_process_instances, bpmn_platform.operate_incident_snapshot_generations, bpmn_platform.work_processes, bpmn_platform.work_snapshot_generations CASCADE; INSERT INTO bpmn_platform.operate_incident_snapshot_control (singleton, population_head, next_generation) VALUES (true, 0, 1); INSERT INTO bpmn_platform.work_snapshot_control (singleton, population_head, next_generation) VALUES (true, 0, 1)" });
      await start("a", "b", "ended");
      for (const list of lists()) {
        await list.end("ended");
        await turn(list);
        assert.deepEqual((await list.read()).told, ["a", "b"]);
        await runtime.query({ text: damage(list) });
        await assert.rejects(list.read(), /unavailable/iu, `${list.name}: ${damage(list)}`);
      }
    }
  });

  test("a round over registrations of which one is missing fails instead of passing it over", async () => {
    await start("a", "lost", "b");
    for (const list of lists()) {
      await runtime.query({ text: `DELETE FROM ${list.registrations} WHERE population_ordinal = 2` });
      await assert.rejects(list.list(), /stored .* snapshot .* invalid/u, list.name);
      assert.deepEqual(await rounds(list), []);
    }
  });
}
