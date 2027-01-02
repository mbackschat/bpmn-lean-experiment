/** Migration 0027 over a database whose structured completions do not name their submitted fields, and their recovery after it. */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { copyFile, mkdtemp, readdir, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, before, test } from "node:test";
import { fileURLToPath } from "node:url";

import { createPostgresqlRuntime, platformSchemaEpoch } from "@bpmn-lean/platform-postgresql-runtime";
import { runPostgresqlMigrations } from "@bpmn-lean/platform-postgresql-runtime/migrations";
import { PostgresqlRecoveryLeaseStore, RecoveryLoop } from "@bpmn-lean/platform-recovery-runtime";
import {
  PostgresqlWorkCompletionRecoveryStep,
  PostgresqlWorkRecoveryCandidateSource,
  PostgresqlWorkRepository,
  WorkPostgresqlRecoveryFamily,
  WorkRepositoryStoredValueError,
} from "@bpmn-lean/platform-work";

import {
  textBeforeFieldNames,
  upgradedStructuredBinding,
} from "../../../../modules/work/test/support/structured-completion-before-field-names.ts";
import { completionAudit, completionBinding, publication, task } from "../../../../modules/work/test/support/work-repository-contract.ts";
import { registerAsBefore } from "../support/earlier-registrations.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
const migrationDirectories = ["foundation/artifact-store", "modules/definitions", "modules/operate", "modules/work", "foundation/audit", "foundation/recovery-runtime"]
  .map((owner) => fileURLToPath(new URL(`../../../../${owner}/migrations`, import.meta.url)));

if (baseUrl === undefined) {
  test("the upgrade of structured completions requires the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const databaseName = `bpmn_field_names_upgrade_${randomUUID().replaceAll("-", "")}`;
  const databaseUrl = new URL(baseUrl);
  databaseUrl.pathname = `/${databaseName}`;
  const connectionString = databaseUrl.toString();
  const connect = (target: string, applicationName: string) => createPostgresqlRuntime({
    connectionString: target, applicationName, maxConnections: 4, connectionTimeoutMs: 2_000, idleTimeoutMs: 2_000, queryTimeoutMs: 5_000,
    statementTimeoutMs: 5_000, lockTimeoutMs: 2_000, idleInTransactionSessionTimeoutMs: 5_000,
  });
  const admin = connect(baseUrl, "field-names-upgrade-admin");
  const runtime = connect(connectionString, "field-names-upgrade");

  before(async () => {
    await admin.query({ text: `CREATE DATABASE "${databaseName}"` });
    const prefix = await mkdtemp(join(tmpdir(), "field-names-upgrade-prefix-"));
    try {
      for (const directory of migrationDirectories) for (const name of await readdir(directory)) {
        if (Number(name.slice(0, 4)) <= 26) await copyFile(join(directory, name), join(prefix, name));
      }
      await runPostgresqlMigrations({ connectionString, migrationDirectories: [prefix] });
    } finally { await rm(prefix, { recursive: true, force: true }); }
  });

  after(async () => {
    try { await runtime.close(); } finally {
      try { await admin.query({ text: `DROP DATABASE IF EXISTS "${databaseName}" WITH (FORCE)` }); }
      finally { await admin.close(); }
    }
  });

  test("an open structured completion from before the upgrade is readable after it and is recovered", async () => {
    const work = new PostgresqlWorkRepository(runtime);
    const binding = upgradedStructuredBinding("open-before");
    await registerAsBefore(runtime, publication);
    // The rows of that time, as its release wrote them: the repository of today writes columns that were not there.
    const earlierText = textBeforeFieldNames(binding);
    const { hostingProcessInstanceId, taskId } = binding.task;
    const ofTask = [Buffer.from(hostingProcessInstanceId), Buffer.from(taskId.processInstanceId), Buffer.from(taskId.elementId), taskId.activation];
    await runtime.query({
      text: `
        INSERT INTO bpmn_platform.work_claims (hosting_process_instance_id, task_process_instance_id, element_id, activation, claim_generation, actor_id)
        VALUES ($1, $2, $3, $4, $5, $6)
      `,
      values: [...ofTask, binding.claimGeneration, Buffer.from(binding.actorId)],
    });
    await runtime.query({
      text: `
        INSERT INTO bpmn_platform.work_completions (
          hosting_process_instance_id, task_process_instance_id, element_id, activation, claim_generation, actor_id, action_id, binding_json, state, result_json,
          submission_started_at
        ) VALUES ($1, $2, $3, $4, $5, $6, $7, $8, 'indeterminate', $9, clock_timestamp())
      `,
      values: [
        ...ofTask, binding.claimGeneration, Buffer.from(binding.actorId), Buffer.from(binding.actionId), earlierText,
        JSON.stringify({ state: "indeterminate", actionId: binding.actionId, taskId }),
      ],
    });
    for (const [index, outcome] of (["reserved", "indeterminate"] as const).entries()) {
      const event = completionAudit(binding, outcome);
      await runtime.query({
        text: "INSERT INTO bpmn_platform.work_audit_outbox (ordinal, event_id, action_id, action_outcome, event_json, delivered) VALUES ($1, $2, $3, $4, $5, false)",
        values: [index + 1, Buffer.from(event.eventId), Buffer.from(binding.actionId), outcome, JSON.stringify(event)],
      });
    }
    await runtime.query({ text: "UPDATE bpmn_platform.work_audit_source_head SET head = 2" });
    const kept = [["damaged", earlierText.slice(0, -40)], ["single-field", JSON.stringify(completionBinding("single-field"))]] as const;
    for (const [actionId, text] of kept) {
      await runtime.query({
        text: `
          INSERT INTO bpmn_platform.work_completions (
            action_id, actor_id, hosting_process_instance_id, task_process_instance_id, element_id, activation,
            claim_generation, binding_json, state, result_json, submission_started_at
          )
          SELECT $1, actor_id, hosting_process_instance_id, task_process_instance_id, element_id, activation,
            claim_generation, $2, 'rejected', NULL, submission_started_at
          FROM bpmn_platform.work_completions WHERE action_id = $3
        `,
        values: [Buffer.from(actionId), text, Buffer.from(binding.actionId)],
      });
    }
    await assert.rejects(work.getCompletionAction(binding.actionId), WorkRepositoryStoredValueError);

    await runPostgresqlMigrations({ connectionString, migrationDirectories });
    assert.deepEqual((await runtime.query({ text: "SELECT epoch FROM bpmn_platform_meta.schema_epoch" })).rows, [{ epoch: platformSchemaEpoch }]);
    const stored = await work.getCompletionAction(binding.actionId);
    assert.deepEqual([stored?.binding, stored?.state], [binding, "indeterminate"]);
    const texts = await runtime.query({
      text: "SELECT convert_from(action_id, 'UTF8') AS item, binding_json AS text FROM bpmn_platform.work_completions ORDER BY action_id",
    });
    assert.deepEqual(texts.rows.map(({ item, text }) => [item, text]), [kept[0], [binding.actionId, JSON.stringify(binding)], kept[1]]);

    const sent: unknown[] = [];
    const step = new PostgresqlWorkCompletionRecoveryStep({
      runtime,
      gateway: {
        completeWork: async ({ stimulus }) => {
          sent.push(stimulus.submittedValues);
          return { kind: "semantic", commandId: stimulus.commandId, outcome: "committed" };
        },
        readWorkDetail: async () => assert.fail("the engine took the completion"),
      },
      auditEvents: { create: (seed) => ({ ...structuredClone(seed), eventId: "after-upgrade", recordedAt: "2026-12-27T00:00:00.000Z" }) },
    });
    const candidates = new PostgresqlWorkRecoveryCandidateSource(runtime);
    const run = await new RecoveryLoop(new PostgresqlRecoveryLeaseStore(runtime), {
      family: "work.completion", workerId: Uint8Array.of(1), batchSize: 10, leaseDurationMs: 30_000, itemDeadlineMs: 10_000, retryDelayMs: 0,
      concurrency: 1, pollingDelayMs: 100, createLeaseToken: randomUUID, reportFailure: () => undefined,
      listCandidateKeys: async () => await candidates.listCandidateKeys(WorkPostgresqlRecoveryFamily.WorkCompletion, 10),
      handle: async (lease, context) => await step.handle(lease, context),
    }).runOnce();
    assert.deepEqual([run.claimed, run.completed, run.permanentlyFailed], [1, 1, 0]);
    assert.deepEqual(sent, [binding.structuredCompletion.submittedValues.map(({ key, value }) => ({ name: key, value }))]);
    assert.equal((await work.getCompletionAction(binding.actionId))?.state, "committed");
    assert.deepEqual(await work.getClaim(task), { claimGeneration: 2, claim: null });
  });
}
