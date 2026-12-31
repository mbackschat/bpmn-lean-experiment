/** The life of an item whose instance cannot be read, on PostgreSQL and under several workers. */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { after, before, test } from "node:test";
import { fileURLToPath } from "node:url";

import {
  PostgresqlWorkRecoveryCandidateSource,
  PostgresqlWorkRepository,
  PostgresqlWorkSnapshotReader,
  PostgresqlWorkSnapshotRecoveryStep,
  PostgresqlWorkSnapshotStepKind,
  PostgresqlWorkTaskLookup,
  unansweredTasksGraceMs,
  WorkPostgresqlRecoveryFamily,
} from "@bpmn-lean/platform-work";
import type { PostgresqlWorkSnapshotStepResult } from "@bpmn-lean/platform-work";
import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { runPostgresqlMigrations } from "@bpmn-lean/platform-postgresql-runtime/migrations";
import { PostgresqlRecoveryLeaseStore, RecoveryHandlerOutcomeKind, RecoveryLoop } from "@bpmn-lean/platform-recovery-runtime";
import type { RecoveryHandlerOutcome } from "@bpmn-lean/platform-recovery-runtime";

import { damaged, publicationOf, readNothing, registerUnreadWorkSnapshotContract, silent } from "../support/unread-work-snapshot-contract.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
const family = WorkPostgresqlRecoveryFamily.WorkSnapshot;

if (baseUrl === undefined) {
  test("the life of an unread task item requires the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const runtime = createPostgresqlRuntime({
    connectionString: baseUrl,
    applicationName: "work-unread-tasks",
    maxConnections: 20,
    connectionTimeoutMs: 2_000,
    idleTimeoutMs: 2_000,
    queryTimeoutMs: 4_000,
    statementTimeoutMs: 4_000,
    lockTimeoutMs: 2_000,
    idleInTransactionSessionTimeoutMs: 4_000,
  });

  before(async () => {
    await runPostgresqlMigrations({
      connectionString: baseUrl,
      migrationDirectories: [
        "foundation/artifact-store", "modules/definitions", "modules/operate", "modules/work", "foundation/audit", "foundation/recovery-runtime",
      ].map((owner) => fileURLToPath(new URL(`../../../../${owner}/migrations`, import.meta.url))),
    });
  });
  after(async () => { await runtime.close(); });

  registerUnreadWorkSnapshotContract("PostgreSQL", async () => {
    await reset();
    return { runtime, pass: async (milliseconds) => await letTimePass(runtime, milliseconds) };
  });

  async function reset(): Promise<void> {
    await runtime.query({
      text: `
        TRUNCATE bpmn_platform.work_snapshot_control, bpmn_platform.work_snapshot_tasks, bpmn_platform.work_snapshot_generation_items,
          bpmn_platform.work_snapshot_generations, bpmn_platform.work_audit_outbox, bpmn_platform.work_completions,
          bpmn_platform.work_actions, bpmn_platform.work_claims, bpmn_platform.work_processes;
        INSERT INTO bpmn_platform.work_snapshot_control (
          singleton, population_head, next_generation, building_generation, completed_generation
        ) VALUES (true, 0, 1, NULL, NULL)
      `,
    });
    await runtime.query({ text: "DELETE FROM bpmn_platform.recovery_leases WHERE family = $1", values: [family] });
  }

  /** One worker of its own: its place in the pages, its leases and its step, as a separate process has them. */
  function worker(answer: (id: string) => unknown, refreshAfterMs: number, itemDeadlineMs = 10_000) {
    const candidates = new PostgresqlWorkRecoveryCandidateSource(runtime);
    const step = new PostgresqlWorkSnapshotRecoveryStep({
      ends: { hasKnownEnd: async () => false },
      runtime,
      maxTasks: 10,
      catalogs: { readHumanTaskCatalog: async () => null, readCalledDefinition: async () => null },
      gateway: { observeOpenWork: async ({ hostingProcessInstanceId }) => await answer(hostingProcessInstanceId) as never },
    });
    return new RecoveryLoop(new PostgresqlRecoveryLeaseStore(runtime), {
      family, workerId: new TextEncoder().encode(randomUUID()), batchSize: 3, leaseDurationMs: 30_000, itemDeadlineMs, retryDelayMs: 0,
      concurrency: 2, pollingDelayMs: 1, createLeaseToken: randomUUID,
      listCandidateKeys: async () => await candidates.listCandidateKeys(family, 100, refreshAfterMs),
      handle: async ({ itemKey }, context) => outcome(await step.prepare(itemKey, context)),
      reportFailure: () => undefined,
    });
  }

  const failedLeases = async () => (await runtime.query({
    text: "SELECT failure_code FROM bpmn_platform.recovery_leases WHERE family = $1 AND state = 'failed'", values: [family],
  })).rows;

  test("answers change the complete list and new generations take its marks over while replicas read it", async () => {
    await reset();
    const repository = new PostgresqlWorkRepository(runtime);
    const readable = Array.from({ length: 6 }, (_, index) => `good-${String(index)}`);
    const recovering = Array.from({ length: 4 }, (_, index) => `silent-${String(index)}`);
    const everyone = [...readable, ...recovering, "damaged"].toSorted();
    for (const id of everyone) await repository.recordConfirmedProcessInstance(publicationOf(id));
    const recovered = new Set<string>();
    const answer = (id: string) => id === "damaged" ? damaged : recovering.includes(id) && !recovered.has(id) ? silent : readNothing;
    const replica = () => new PostgresqlWorkSnapshotReader({
      runtime, maxAgeMs: 60_000, reportUnread: () => assert.fail("no stored row is damaged"),
    });
    const read = async (reader = replica()) => (await reader.read()).value.unread;

    // The first list, with every silent instance marked after the grace.
    const first = worker(answer, 60_000);
    await first.runOnce();
    for (let turn = 0; turn < 20; turn += 1) await first.runOnce();
    await letTimePass(runtime, unansweredTasksGraceMs + 1);
    await first.runOnce();
    const marks = new Map((await read()).map(({ hostingInstance, sinceEpochMs }) => [hostingInstance.processInstanceId, sinceEpochMs]));
    assert.deepEqual([...marks.keys()], ["damaged", ...recovering]);

    // A refresh age of 1 ms makes the workers replace the list without a pause, while its silent instances come back one by one.
    const stop = new AbortController();
    const errors: unknown[] = [];
    const guard = async (work: () => Promise<void>) => {
      try { await work(); } catch (error: unknown) { errors.push(error); stop.abort(); }
    };
    const generationsBefore = await generations(runtime);
    const workers = Array.from({ length: 3 }, async () => await guard(async () => {
      await worker(answer, 1).runUntilAborted(stop.signal, (run) => {
        assert.deepEqual([run.permanentlyFailed, run.errors, run.leaseLost], [0, 0, 0]);
      });
    }));
    let reads = 0;
    const readers = Array.from({ length: 4 }, async () => await guard(async () => {
      const reader = replica();
      while (!stop.signal.aborted) {
        for (const { hostingInstance: { processInstanceId: id }, cause, sinceEpochMs } of await read(reader)) {
          assert.equal(sinceEpochMs, marks.get(id), `${id} (${cause}) keeps the time of its first failed reading`);
        }
        reads += 1;
      }
    }));
    for (const id of recovering) {
      const until = Date.now() + 10_000;
      recovered.add(id);
      while (!stop.signal.aborted && (await read()).some(({ hostingInstance }) => hostingInstance.processInstanceId === id)) {
        assert.ok(Date.now() < until, `${id} answers and is still told as unread`);
      }
    }
    stop.abort();
    await Promise.all([...workers, ...readers]);
    assert.deepEqual(errors, []);
    assert.ok(reads > 20, `only ${String(reads)} reads ran beside the workers`);
    assert.ok(await generations(runtime) > generationsBefore + 2, "the list was not replaced while it was read");
    assert.deepEqual((await read()).map(({ hostingInstance }) => hostingInstance.processInstanceId), ["damaged"]);
    assert.deepEqual(await failedLeases(), []);
  });

  test("an answer, the settling of the list and a new generation wait for each other instead of deadlocking", async () => {
    await reset();
    const repository = new PostgresqlWorkRepository(runtime);
    for (const id of ["good", "silent"]) await repository.recordConfirmedProcessInstance(publicationOf(id));
    let answer: unknown = silent;
    const step = new PostgresqlWorkSnapshotRecoveryStep({
      ends: { hasKnownEnd: async () => false },
      runtime, maxTasks: 10, catalogs: { readHumanTaskCatalog: async () => null, readCalledDefinition: async () => null },
      gateway: { observeOpenWork: async ({ hostingProcessInstanceId: id }) => (id === "good" ? readNothing : answer) as never },
    });
    const sources = Array.from({ length: 4 }, () => new PostgresqlWorkRecoveryCandidateSource(runtime));
    const list = async (source = sources[0]!, refreshAfterMs = 60_000) => await source.listCandidateKeys(family, 10, refreshAfterMs);
    const attempt = { deadlineEpochMs: Date.now() + 60_000 };
    for (let round = 0; round < 10; round += 1) {
      answer = silent;
      await list(undefined, 1);
      for (const key of await list(undefined, 1)) {
        const result = await step.prepare(key, attempt);
        if ("apply" in result && result.apply !== undefined) await runtime.transaction(result.apply);
      }
      await letTimePass(runtime, unansweredTasksGraceMs + 1);
      answer = readNothing;
      const late = await step.prepare(Buffer.from("silent"), attempt);
      assert.equal(late.kind, PostgresqlWorkSnapshotStepKind.Complete);
      if (late.kind !== PostgresqlWorkSnapshotStepKind.Complete) return;
      await Promise.all([runtime.transaction(late.apply), ...sources.map(async (source) => await list(source, 1))]);
      const counts = await runtime.query({
        text: `
          SELECT generation.generation::text AS generation
          FROM bpmn_platform.work_snapshot_generations AS generation
          WHERE generation.succeeded_count <> (
            SELECT count(*) FROM bpmn_platform.work_snapshot_generation_items AS item
            WHERE item.generation = generation.generation AND item.state <> 'pending'
          )
        `,
      });
      assert.deepEqual(counts.rows, [], "a generation counts exactly its settled items");
    }
  });

  for (const [failure, damage, repair] of [
    ["whose stored rows are damaged", `
      UPDATE bpmn_platform.work_snapshot_generation_items SET expected_public_instance_json = '{' || expected_public_instance_json WHERE process_instance_id = convert_to('broken', 'UTF8')
    `, null],
    ["whose result can never be written", `
      CREATE FUNCTION bpmn_platform.refuse_broken() RETURNS trigger LANGUAGE plpgsql AS $$ BEGIN RAISE EXCEPTION 'refused'; END $$;
      CREATE TRIGGER refuse_broken BEFORE UPDATE ON bpmn_platform.work_snapshot_generation_items FOR EACH ROW
      WHEN (NEW.state = 'succeeded' AND NEW.process_instance_id = convert_to('broken', 'UTF8')) EXECUTE FUNCTION bpmn_platform.refuse_broken()
    `, "DROP TRIGGER refuse_broken ON bpmn_platform.work_snapshot_generation_items; DROP FUNCTION bpmn_platform.refuse_broken()"],
  ] as const) {
    test(`an instance ${failure} is told as unreadable, takes the list from nobody, and is read again once that is repaired`, async () => {
      await reset();
      const repository = new PostgresqlWorkRepository(runtime);
      for (const id of ["broken", "good"]) await repository.recordConfirmedProcessInstance(publicationOf(id));
      const reader = new PostgresqlWorkSnapshotReader({ runtime, maxAgeMs: 60_000, reportUnread: () => undefined });
      const told = async () => {
        const { value } = await reader.read();
        return value.unread.map(({ hostingInstance, cause }) => [hostingInstance.processInstanceId, cause]);
      };
      const completed = async () => (await runtime.query({ text: "SELECT completed_generation AS generation FROM bpmn_platform.work_snapshot_control" })).rows[0]?.generation;
      try {
        await new PostgresqlWorkRecoveryCandidateSource(runtime).listCandidateKeys(family, 10, 60_000);
        await runtime.query({ text: damage });
        const loop = worker(() => readNothing, 60_000);
        await loop.runOnce();
        await loop.runOnce();
        assert.deepEqual([await told(), await completed()], [[["broken", "unreadable"]], null]);
        await letTimePass(runtime, unansweredTasksGraceMs + 1);
        await loop.runOnce();
        assert.notEqual(await completed(), null, "the round ends without it");
        assert.deepEqual(await told(), [["broken", "unreadable"]]);
        assert.deepEqual(await failedLeases(), []);
      } finally {
        if (repair !== null) await runtime.query({ text: repair });
      }
      // The next round takes the rows of the registration again, whose copy alone was damaged.
      const until = Date.now() + 10_000;
      const loop = worker(() => readNothing, 1);
      while ((await told()).length > 0) {
        assert.ok(Date.now() < until, "it is repaired and still told as unread");
        await loop.runOnce();
      }
    });
  }

  test("instances whose IDs name no lease are told as unreadable and do not hold up the round", async () => {
    await reset();
    const repository = new PostgresqlWorkRepository(runtime);
    for (const id of ["first", "good", "second"]) await repository.recordConfirmedProcessInstance(publicationOf(id));
    await runtime.query({ text: `
      UPDATE bpmn_platform.work_processes SET process_instance_id = CASE process_instance_id
        WHEN convert_to('first', 'UTF8') THEN decode('ff', 'hex') ELSE convert_to(repeat('a', 5000), 'UTF8') END
      WHERE process_instance_id <> convert_to('good', 'UTF8')
    ` });
    const loop = worker(() => readNothing, 60_000);
    for (let turn = 0; turn < 3; turn += 1) await loop.runOnce();
    await letTimePass(runtime, unansweredTasksGraceMs + 1);
    await loop.runOnce();
    const { rows } = await runtime.query({ text: "SELECT completed_generation AS generation FROM bpmn_platform.work_snapshot_control" });
    assert.notEqual(rows[0]?.generation, null, "the round ends without them");
    const { value } = await new PostgresqlWorkSnapshotReader({ runtime, maxAgeMs: 60_000, reportUnread: () => undefined }).read();
    assert.deepEqual([value.unread, value.unnamedSinceEpochMs?.length], [[], 2]);
  });

  test("lost registrations take the list from nobody, which counts them and calls no entry gone until they are back", async () => {
    await reset();
    const repository = new PostgresqlWorkRepository(runtime);
    for (const id of ["ended", "good", "lost"]) await repository.recordConfirmedProcessInstance(publicationOf(id));
    await repository.recordObservation("ended", "closed");
    const lookup = new PostgresqlWorkTaskLookup({ runtime, maxAgeMs: 60_000 });
    const absent = async () => await lookup.isKnownAbsent({ processInstanceId: "called", elementId: "Review", activation: 1 });
    const told = async () => {
      const { value } = await new PostgresqlWorkSnapshotReader({ runtime, maxAgeMs: 60_000, reportUnread: () => undefined }).read();
      return [value.lostRecords, value.unread.map(({ hostingInstance, cause }) => [hostingInstance.processInstanceId, cause])];
    };
    const completed = async () => (await runtime.query({ text: "SELECT completed_generation AS generation FROM bpmn_platform.work_snapshot_control" })).rows[0]?.generation;

    // One is lost while the first round has it already, so its item is still pending.
    await new PostgresqlWorkRecoveryCandidateSource(runtime).listCandidateKeys(family, 10, 60_000);
    const { rows } = await runtime.query({ text: `
      WITH gone AS (DELETE FROM bpmn_platform.work_processes WHERE process_instance_id <> convert_to('good', 'UTF8') RETURNING *)
      SELECT to_jsonb(gone)::text AS row_json FROM gone
    ` });
    const loop = worker(() => readNothing, 60_000);
    for (let turn = 0; turn < 3; turn += 1) await loop.runOnce();
    assert.deepEqual([await completed(), await told()], [null, [2, [["lost", "unreadable"]]]]);
    await letTimePass(runtime, unansweredTasksGraceMs + 1);
    await loop.runOnce();
    const first = await completed();
    assert.notEqual(first, null, "the round ends without it");

    await letTimePass(runtime, 60_001);
    for (let turn = 0; turn < 3; turn += 1) await loop.runOnce();
    assert.notEqual(await completed(), first, "a round over the rest ends as well");
    assert.deepEqual([await told(), await absent()], [[2, []], false]);

    for (const { row_json: row } of rows) {
      await runtime.query({
        text: "INSERT INTO bpmn_platform.work_processes SELECT * FROM jsonb_populate_record(NULL::bpmn_platform.work_processes, $1::jsonb)", values: [row],
      });
    }
    assert.deepEqual([await told(), await absent()], [[undefined, [["lost", "notReadYet"]]], false]);
    await letTimePass(runtime, 60_001);
    for (let turn = 0; turn < 3; turn += 1) await loop.runOnce();
    assert.deepEqual([await told(), await absent()], [[undefined, []], true]);
  });

  test("one Worker that ends says nothing of its instance, a second one that it cannot be read, and the engine's silence replaces that", async () => {
    await reset();
    const repository = new PostgresqlWorkRepository(runtime);
    for (const id of ["good", "one"]) await repository.recordConfirmedProcessInstance(publicationOf(id));
    const list = async () => await new PostgresqlWorkRecoveryCandidateSource(runtime).listCandidateKeys(family, 10, 60_000);
    const told = async () => {
      const { value } = await new PostgresqlWorkSnapshotReader({ runtime, maxAgeMs: 60_000, reportUnread: () => assert.fail("no stored row is damaged") }).read();
      return value.unread.map(({ hostingInstance, cause }) => [hostingInstance.processInstanceId, cause]).toSorted();
    };
    await list();
    await runtime.query({ text: `
      INSERT INTO bpmn_platform.recovery_leases (family, item_key, state, lease_token, worker_id, lease_expires_at, attempt_count)
      VALUES ($1, convert_to('one', 'UTF8'), 'leased', $2, 'dead', clock_timestamp() - interval '1 second', 1)
    `, values: [family, randomUUID()] });
    await list();
    assert.deepEqual(await told(), [["good", "notReadYet"], ["one", "notReadYet"]]);
    await runtime.query({ text: "UPDATE bpmn_platform.recovery_leases SET attempt_count = 2 WHERE family = $1", values: [family] });
    await list();
    assert.deepEqual(await told(), [["good", "notReadYet"], ["one", "unreadable"]]);
    const loop = worker((id) => id === "one" ? silent : readNothing, 60_000);
    await loop.runOnce();
    await loop.runOnce();
    assert.deepEqual(await told(), [["one", "unanswered"]]);
  });

  test("an instance that stays silent beyond the attempt is marked by the worker's own loop", async () => {
    await reset();
    const repository = new PostgresqlWorkRepository(runtime);
    for (const id of ["good", "silent"]) await repository.recordConfirmedProcessInstance(publicationOf(id));
    const loop = worker((id) => id === "good" ? readNothing : new Promise(() => undefined), 60_000, 1_000);
    await loop.runOnce();
    await loop.runOnce();
    await letTimePass(runtime, unansweredTasksGraceMs + 1);
    await loop.runOnce();
    const { value } = await new PostgresqlWorkSnapshotReader({
      runtime, maxAgeMs: 60_000, reportUnread: () => assert.fail("no stored row is damaged"),
    }).read();
    assert.deepEqual(value.unread.map(({ hostingInstance, cause }) => [hostingInstance.processInstanceId, cause]), [["silent", "unanswered"]]);
  });
}

function outcome(result: PostgresqlWorkSnapshotStepResult): RecoveryHandlerOutcome {
  switch (result.kind) {
    case PostgresqlWorkSnapshotStepKind.Complete:
      return { kind: RecoveryHandlerOutcomeKind.Complete, apply: result.apply, cause: result.cause };
    case PostgresqlWorkSnapshotStepKind.Undecided:
      return { kind: RecoveryHandlerOutcomeKind.Undecided, cause: result.cause, ...(result.apply === undefined ? {} : { apply: result.apply }) };
  }
}

async function generations(runtime: PostgresqlRuntime): Promise<number> {
  const { rows } = await runtime.query({ text: "SELECT next_generation::text AS next FROM bpmn_platform.work_snapshot_control" });
  return Number(rows[0]?.next);
}

/** Moves every stored time back, which is what the statements see when time passes. */
async function letTimePass(runtime: PostgresqlRuntime, milliseconds: number): Promise<void> {
  await runtime.transaction(async (session) => {
    for (const [table, columns] of [
      ["work_snapshot_generations", ["completed_at", "observed_after_at"]],
      ["work_snapshot_generation_items", ["observed_at", "unread_since_at"]],
    ] as const) {
      await session.query({
        text: `UPDATE bpmn_platform.${table} SET ${columns.map((column) => `${column} = ${column} - ($1::bigint * interval '1 millisecond')`).join(", ")}`,
        values: [milliseconds],
      });
    }
  });
}
