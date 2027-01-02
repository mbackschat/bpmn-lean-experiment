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

import { emptyWork } from "../support/stored-open-tasks.ts";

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

  test("leases one fixed Work-audit stream key instead of individual ordinals", async () => {
    await runtime.query({ text: emptyWork });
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
    await runtime.query({ text: emptyWork });
    const old = 3_600;
    await insertCompletion(runtime, "a-lost", { state: "indeterminate", marked: true, startedSecondsAgo: 0 });
    await insertCompletion(runtime, "b-taken-over", { state: "submitting", marked: true, startedSecondsAgo: 0 });
    await insertCompletion(runtime, "c-on-its-way", { state: "submitting", startedSecondsAgo: 0 });
    await insertCompletion(runtime, "d-interrupted\u0000", { state: "submitting", startedSecondsAgo: old });
    await insertCompletion(runtime, "e-reserved-now", { state: "reserved", startedSecondsAgo: 0 });
    await insertCompletion(runtime, "f-reserved", { state: "reserved", startedSecondsAgo: old });
    await insertCompletion(runtime, "g-given-back", { state: "reserved", startedSecondsAgo: old, holder: null });
    await insertCompletion(runtime, "h-another-user", { state: "reserved", startedSecondsAgo: old, holder: "other" });
    await insertCompletion(runtime, "i-claimed-again", { state: "reserved", startedSecondsAgo: old, holderGeneration: 3 });
    await insertCompletion(runtime, "j-committed", { state: "committed", marked: true, startedSecondsAgo: old });
    await insertCompletion(runtime, "k-rejected", { state: "rejected", marked: true, startedSecondsAgo: old });

    const open = ["a-lost", "d-interrupted\u0000", "f-reserved"];
    const source = new PostgresqlWorkRecoveryCandidateSource(runtime);
    const pages = [];
    for (let round = 0; round < 2; round += 1) {
      pages.push(textKeys(await source.listCandidateKeys(WorkPostgresqlRecoveryFamily.WorkCompletion, 2)));
    }
    // The second page goes on after the first and fills up from the beginning, in key order.
    assert.deepEqual(pages, [["a-lost", "d-interrupted\u0000"], ["a-lost", "f-reserved"]]);
    assert.deepEqual(textKeys(await source.listCandidateKeys(WorkPostgresqlRecoveryFamily.WorkCompletion, 10)), open);
  });

  test("a completion without an answer is offered again once its pause is over, but not while its person sends it again and not after its claim passed on", async () => {
    await runtime.query({ text: emptyWork });
    await runtime.query({ text: "DELETE FROM bpmn_platform.recovery_leases" });
    await insertCompletion(runtime, "a-sent-again", { state: "submitting", marked: true, startedSecondsAgo: 50 });
    await insertCompletion(runtime, "b-left", { state: "submitting", marked: true, startedSecondsAgo: 61 });
    await insertCompletion(runtime, "c-lost", { state: "indeterminate", marked: true, startedSecondsAgo: 0 });
    await insertCompletion(runtime, "d-passed-on", { state: "reserved", startedSecondsAgo: 61, holder: "other" });
    await insertCompletion(runtime, "e-settled", { state: "committed", marked: true, startedSecondsAgo: 61 });
    await insertCompletion(runtime, "f-paused", { state: "indeterminate", marked: true, startedSecondsAgo: 61 });
    await insertCompletion(runtime, "g-untried", { state: "indeterminate", marked: true, startedSecondsAgo: 61 });
    for (const [actionId, seconds] of [["a-sent-again", -9], ["b-left", -8], ["c-lost", -7], ["d-passed-on", -6], ["e-settled", -5], ["f-paused", 60]] as const) {
      await runtime.query({
        text: `INSERT INTO bpmn_platform.recovery_leases (family, item_key, state, next_attempt_at, attempt_count)
          VALUES ($1, $2, 'ready', clock_timestamp() + make_interval(secs => $3), 1)`,
        values: [WorkPostgresqlRecoveryFamily.WorkCompletion, Buffer.from(actionId, "utf8"), seconds],
      });
    }
    const source = new PostgresqlWorkRecoveryCandidateSource(runtime);
    assert.deepEqual(textKeys(await source.listUnansweredCompletions(300_000)), ["b-left", "c-lost"]);
    assert.deepEqual(textKeys(await source.listCandidateKeys(WorkPostgresqlRecoveryFamily.WorkCompletion, 10)), ["g-untried"]);
    await runtime.query({ text: "DELETE FROM bpmn_platform.recovery_leases" });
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
    assert.equal(queryCount, 0);
    await source.listCandidateKeys(WorkPostgresqlRecoveryFamily.WorkAudit, 1);
    assert.equal(queryCount, 1);
  });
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
  { state, marked = false, startedSecondsAgo, holder = "actor", holderGeneration = 1 }: Readonly<{
    state: "reserved" | "submitting" | "committed" | "rejected" | "indeterminate";
    marked?: boolean;
    startedSecondsAgo: number;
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
        element_id, activation, claim_generation, binding_json, state, result_json, submission_started_at
      ) VALUES ($1, $2, $3, $4, $5, 1, 1, '{}', $6, $7, clock_timestamp() - make_interval(secs => $8))
    `,
    values: [key, Buffer.from("actor", "utf8"), hosting, instance, element, state, marked ? "{}" : null, startedSecondsAgo],
  });
}

function textKeys(keys: readonly Uint8Array[]): readonly string[] {
  return keys.map((key) => Buffer.from(key).toString("utf8"));
}
