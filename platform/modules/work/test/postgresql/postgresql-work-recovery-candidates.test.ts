import assert from "node:assert/strict";
import { after, before, test } from "node:test";
import { fileURLToPath } from "node:url";

import {
  createPostgresqlRuntime,
} from "@bpmn-lean/platform-postgresql-runtime";
import type {
  PostgresqlQuery,
  PostgresqlQueryResult,
  PostgresqlRow,
  PostgresqlRuntime,
} from "@bpmn-lean/platform-postgresql-runtime";
import {
  runPostgresqlMigrations,
} from "@bpmn-lean/platform-postgresql-runtime/migrations";
import {
  PostgresqlWorkRecoveryCandidateSource,
  WorkPostgresqlRecoveryFamily,
} from "@bpmn-lean/platform-work";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;

if (baseUrl === undefined) {
  test("PostgreSQL Work recovery candidates require the explicit real-database witness", {
    skip: "BPMN_TEST_POSTGRES_URL is not set",
  });
} else {
  const runtime = createPostgresqlRuntime({
    connectionString: baseUrl,
    applicationName: "work-recovery-candidates",
    maxConnections: 4,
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
        fileURLToPath(new URL("../../../../foundation/artifact-store/migrations", import.meta.url)),
        fileURLToPath(new URL("../../../definitions/migrations", import.meta.url)),
        fileURLToPath(new URL("../../../operate/migrations", import.meta.url)),
        fileURLToPath(new URL("../../migrations", import.meta.url)),
        fileURLToPath(new URL("../../../../foundation/audit/migrations", import.meta.url)),
        fileURLToPath(new URL("../../../../foundation/recovery-runtime/migrations", import.meta.url)),
      ],
    });
  });

  after(async () => {
    await runtime.close();
  });

  test("discovers bounded nonclosed Work projection candidates in exact byte order", async () => {
    await resetDatabase(runtime);
    await insertProcess(runtime, "é😀\u0000z", "active");
    await insertProcess(runtime, "a\u0000z", "indeterminate");
    await insertProcess(runtime, "a", "active");
    await insertProcess(runtime, "closed", "closed");

    const source = new PostgresqlWorkRecoveryCandidateSource(runtime);
    assert.deepEqual(
      textKeys(await source.listCandidateKeys(WorkPostgresqlRecoveryFamily.WorkSnapshot, 2, 5_000)),
      ["a\u0000z", "é😀\u0000z"],
    );
    assert.deepEqual(
      textKeys(await source.listCandidateKeys(WorkPostgresqlRecoveryFamily.WorkSnapshot, 10, 5_000)),
      ["a", "a\u0000z", "é😀\u0000z"],
    );
  });

  test("a page smaller than the pending snapshot items reaches each of them in turn", async () => {
    await resetDatabase(runtime);
    for (const processInstanceId of ["a", "b", "c"]) await insertProcess(runtime, processInstanceId, "active");
    const source = new PostgresqlWorkRecoveryCandidateSource(runtime);
    await source.listCandidateKeys(WorkPostgresqlRecoveryFamily.WorkSnapshot, 10, 5_000);
    const pages = [];
    for (let round = 0; round < 3; round += 1) {
      pages.push(textKeys(await source.listCandidateKeys(WorkPostgresqlRecoveryFamily.WorkSnapshot, 2, 5_000)));
    }
    assert.deepEqual(pages, [["a", "b"], ["a", "c"], ["b", "c"]]);
  });

  test("leases one fixed Work-audit stream key instead of individual ordinals", async () => {
    await resetDatabase(runtime);
    await insertAudit(runtime, 1, "event-1", "action-1");
    await insertAudit(runtime, 2, "event-2", "action-2");

    const source = new PostgresqlWorkRecoveryCandidateSource(runtime);
    const first = await source.listCandidateKeys(WorkPostgresqlRecoveryFamily.WorkAudit, 99);
    assert.deepEqual(textKeys(first), ["stream"]);
    assert.equal(Buffer.isBuffer(first[0]), false);
    first[0]![0] = 0;
    assert.deepEqual(
      textKeys(await source.listCandidateKeys(WorkPostgresqlRecoveryFamily.WorkAudit, 1)),
      ["stream"],
    );

    await runtime.query({
      text: "UPDATE bpmn_platform.work_audit_outbox SET delivered = true",
    });
    assert.deepEqual(
      await source.listCandidateKeys(WorkPostgresqlRecoveryFamily.WorkAudit, 1),
      [],
    );
  });

  test("offers the open completions whose own submission nobody waits for any more", async () => {
    await resetDatabase(runtime);
    const old = 3_600;
    await insertCompletion(runtime, "a-lost", { state: "indeterminate", marked: true, reservedSecondsAgo: 0 });
    await insertCompletion(runtime, "b-taken-over", { state: "submitting", marked: true, reservedSecondsAgo: 0 });
    await insertCompletion(runtime, "c-on-its-way", { state: "submitting", reservedSecondsAgo: 0 });
    await insertCompletion(runtime, "d-interrupted\u0000", { state: "submitting", reservedSecondsAgo: old });
    await insertCompletion(runtime, "e-reserved-now", { state: "reserved", reservedSecondsAgo: 0 });
    await insertCompletion(runtime, "f-reserved", { state: "reserved", reservedSecondsAgo: old });
    await insertCompletion(runtime, "g-given-back", { state: "reserved", reservedSecondsAgo: old, holder: null });
    await insertCompletion(runtime, "h-another-user", { state: "reserved", reservedSecondsAgo: old, holder: "other" });
    await insertCompletion(runtime, "i-claimed-again", { state: "reserved", reservedSecondsAgo: old, holderGeneration: 3 });
    await insertCompletion(runtime, "j-committed", { state: "committed", marked: true, reservedSecondsAgo: old });
    await insertCompletion(runtime, "k-rejected", { state: "rejected", marked: true, reservedSecondsAgo: old });

    const open = ["a-lost", "b-taken-over", "d-interrupted\u0000", "f-reserved"];
    const source = new PostgresqlWorkRecoveryCandidateSource(runtime);
    const pages = [];
    for (let round = 0; round < 2; round += 1) {
      pages.push(textKeys(await source.listCandidateKeys(WorkPostgresqlRecoveryFamily.WorkCompletion, 2)));
    }
    assert.deepEqual(pages, [open.slice(0, 2), open.slice(2)]);
    assert.deepEqual(textKeys(await source.listCandidateKeys(WorkPostgresqlRecoveryFamily.WorkCompletion, 10)), open);
  });

  test("rejects unsafe bounds and unknown families before issuing SQL", async () => {
    let queryCount = 0;
    const source = new PostgresqlWorkRecoveryCandidateSource({
      query: async <Row extends PostgresqlRow = PostgresqlRow>(
        query: PostgresqlQuery,
      ): Promise<PostgresqlQueryResult<Row>> => {
        queryCount += 1;
        return await runtime.query<Row>(query);
      },
      transaction: async (run) => await runtime.transaction(run),
      withDedicatedSession: async (run) => await runtime.withDedicatedSession(run),
      databaseClockEpochMs: async () => await runtime.databaseClockEpochMs(),
      close: async () => await runtime.close(),
    });
    await assert.rejects(
      source.listCandidateKeys(
        WorkPostgresqlRecoveryFamily.WorkAudit,
        1_001,
      ),
      /at most 1000/u,
    );
    await assert.rejects(
      source.listCandidateKeys("future-family" as WorkPostgresqlRecoveryFamily, 1),
      /unknown Work PostgreSQL recovery family/u,
    );
    await assert.rejects(
      source.listCandidateKeys(WorkPostgresqlRecoveryFamily.WorkSnapshot, 1),
      /maximum age is required/u,
    );
    assert.equal(queryCount, 0);
    await source.listCandidateKeys(WorkPostgresqlRecoveryFamily.WorkAudit, 1);
    assert.equal(queryCount, 1);
  });
}

async function resetDatabase(runtime: PostgresqlRuntime): Promise<void> {
  await runtime.query({
    text: `
      TRUNCATE
        bpmn_platform.work_snapshot_control,
        bpmn_platform.work_snapshot_tasks,
        bpmn_platform.work_snapshot_generation_items,
        bpmn_platform.work_audit_outbox,
        bpmn_platform.work_completions,
        bpmn_platform.work_actions,
        bpmn_platform.work_claims,
        bpmn_platform.work_processes,
        bpmn_platform.work_snapshot_generations
    `,
  });
  await runtime.query({
    text: `
      UPDATE bpmn_platform.work_audit_source_head
      SET head = 0 WHERE singleton = true
    `,
  });
  await runtime.query({
    text: `
      INSERT INTO bpmn_platform.work_snapshot_control (
        singleton, population_head, next_generation,
        building_generation, completed_generation
      ) VALUES (true, 0, 1, NULL, NULL)
    `,
  });
}

async function insertProcess(
  runtime: PostgresqlRuntime,
  processInstanceId: string,
  observation: "active" | "closed" | "indeterminate",
): Promise<void> {
  await runtime.transaction(async (session) => {
    const allocation = await session.query({
      text: `
        UPDATE bpmn_platform.work_snapshot_control
        SET population_head = population_head + 1
        WHERE singleton = true
        RETURNING population_head
      `,
    });
    await session.query({
      text: `
        INSERT INTO bpmn_platform.work_processes (
          process_instance_id, public_instance_json, work_locator,
          observation, population_ordinal
        ) VALUES ($1, $2, $3, $4, $5)
      `,
      values: [
        Buffer.from(processInstanceId, "utf8"),
        JSON.stringify(processIdentity(processInstanceId)),
        Buffer.from(`locator-${processInstanceId}`, "utf8"),
        observation,
        allocation.rows[0]?.population_head,
      ],
    });
  });
}

function processIdentity(processInstanceId: string) {
  return {
    processInstanceId,
    definition: {
      processId: "Process",
      version: 1,
      source: {
        kind: "bpmnSource",
        id: "source.bpmn",
        sha256: "a".repeat(64),
        byteLength: 1,
        declaredEncoding: null,
        decodedAs: "UTF-8",
      },
      semanticProfile: "profile",
      startCapabilities: { messageStarts: [], timerStarts: [] },
      sourceOverlay: null,
    },
  };
}

async function insertAudit(
  runtime: PostgresqlRuntime,
  ordinal: number,
  eventId: string,
  actionId: string,
): Promise<void> {
  await runtime.query({
    text: `
      INSERT INTO bpmn_platform.work_audit_outbox (
        ordinal, event_id, action_id, action_outcome, event_json, delivered
      ) VALUES ($1, $2, $3, 'claimed', '{}', false)
    `,
    values: [ordinal, Buffer.from(eventId, "utf8"), Buffer.from(actionId, "utf8")],
  });
}

/** One action of its own task, whose claim `actor` holds at the action's generation unless told otherwise. */
async function insertCompletion(
  runtime: PostgresqlRuntime,
  actionId: string,
  { state, marked = false, reservedSecondsAgo, holder = "actor", holderGeneration = 1 }: Readonly<{
    state: "reserved" | "submitting" | "committed" | "rejected" | "indeterminate";
    marked?: boolean;
    reservedSecondsAgo: number;
    holder?: string | null;
    holderGeneration?: number;
  }>,
): Promise<void> {
  const key = Buffer.from(actionId, "utf8");
  const [hosting, instance, element] = ["host", `task-${actionId}`, "Review"].map((value) => Buffer.from(value, "utf8"));
  await runtime.query({
    text: `
      INSERT INTO bpmn_platform.work_claims (
        hosting_process_instance_id, task_process_instance_id, element_id,
        activation, claim_generation, actor_id
      ) VALUES ($1, $2, $3, 1, $4, $5)
    `,
    values: [hosting, instance, element, holderGeneration, holder === null ? null : Buffer.from(holder, "utf8")],
  });
  await runtime.query({
    text: `
      INSERT INTO bpmn_platform.work_completions (
        action_id, actor_id, hosting_process_instance_id, task_process_instance_id,
        element_id, activation, claim_generation, binding_json, state, result_json
      ) VALUES ($1, $2, $3, $4, $5, 1, 1, '{}', $6, $7)
    `,
    values: [key, Buffer.from("actor", "utf8"), hosting, instance, element, state, marked ? "{}" : null],
  });
  await runtime.query({
    text: `
      INSERT INTO bpmn_platform.work_audit_outbox (
        ordinal, event_id, action_id, action_outcome, event_json, delivered
      ) SELECT coalesce(max(ordinal), 0) + 1, $1, $1, 'reserved', $2, false
        FROM bpmn_platform.work_audit_outbox
    `,
    values: [key, JSON.stringify({
      eventId: actionId,
      recordedAt: new Date(await runtime.databaseClockEpochMs() - reservedSecondsAgo * 1_000).toISOString(),
    })],
  });
}

function textKeys(keys: readonly Uint8Array[]): readonly string[] {
  return keys.map((key) => Buffer.from(key).toString("utf8"));
}
