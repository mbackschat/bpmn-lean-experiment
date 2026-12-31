/** Migration 0026 over a database whose snapshot items an earlier worker failed for good. */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { copyFile, mkdtemp, readdir, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, before, test } from "node:test";
import { fileURLToPath } from "node:url";

import { processIncident, processWorkTask } from "@bpmn-lean/platform-engine-gateway";
import {
  OperatePostgresqlRecoveryFamily,
  PostgresqlIncidentSnapshotRecoveryStep,
  PostgresqlOperateRecoveryCandidateSource,
  PostgresqlProcessInstanceRepository,
} from "@bpmn-lean/platform-operate";
import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { runPostgresqlMigrations } from "@bpmn-lean/platform-postgresql-runtime/migrations";
import { PostgresqlRecoveryLeaseStore, RecoveryHandlerOutcomeKind, RecoveryLoop } from "@bpmn-lean/platform-recovery-runtime";
import type { RecoveryHandlerOutcome, RecoveryLoopOptions } from "@bpmn-lean/platform-recovery-runtime";
import {
  PostgresqlWorkRecoveryCandidateSource,
  PostgresqlWorkRepository,
  PostgresqlWorkSnapshotRecoveryStep,
  WorkPostgresqlRecoveryFamily,
} from "@bpmn-lean/platform-work";

import { processPublication } from "../../../../modules/operate/test/support/process-instance-repository-contract.ts";
import { claimDue } from "../../../../foundation/recovery-runtime/test/postgresql/claim-due.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
const migrationDirectories = ["foundation/artifact-store", "modules/definitions", "modules/operate", "modules/work", "foundation/audit", "foundation/recovery-runtime"]
  .map((owner) => fileURLToPath(new URL(`../../../../${owner}/migrations`, import.meta.url)));
const shown = "instance-with-an-entry-no-list-can-show";
const damaged = "instance-with-damage";
const snapshotFamilies = ["operate.incident-snapshot", "work.snapshot"] as const;

/** What the engine publishes of each instance today, as the gateways of this version answer it. */
const unshowableTask = processWorkTask({
  id: { processInstanceId: shown, elementId: "Review", activation: 1 }, definition: null, input: "command",
  detail: {
    kind: "userTask", name: null, assignee: null, candidateUsers: [], candidateGroups: ["review team, second floor"], formKey: null,
    formFields: [], dueDate: null, followUpDate: null, priority: null, inputs: [],
  },
});
const unshowableIncident = processIncident({
  id: { processInstanceId: "called-instance", elementId: "Pay", activation: 1 }, definition: null, input: "command",
  detail: {
    kind: "incident", generation: 1, cancellable: true,
    effect: { protocol: "demo", operation: "invoke", arguments: [], failures: 1, send: null },
  },
}, shown);
const unreadable = { status: "unreadable", cause: new TypeError("damaged") } as const;

type SnapshotStep = PostgresqlIncidentSnapshotRecoveryStep | PostgresqlWorkSnapshotRecoveryStep;

function outcome(result: Awaited<ReturnType<SnapshotStep["prepare"]>>): RecoveryHandlerOutcome {
  if (result.kind === "complete") return { kind: RecoveryHandlerOutcomeKind.Complete, apply: result.apply, cause: result.cause };
  return assert.fail(`the engine answers for every instance, and the step ended as ${result.kind}`);
}

if (baseUrl === undefined) {
  test("the upgrade of failed snapshot items requires the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const databaseName = `bpmn_snapshot_upgrade_${randomUUID().replaceAll("-", "")}`;
  const databaseUrl = new URL(baseUrl);
  databaseUrl.pathname = `/${databaseName}`;
  const connectionString = databaseUrl.toString();
  const connect = (target: string, applicationName: string) => createPostgresqlRuntime({
    connectionString: target, applicationName, maxConnections: 4, connectionTimeoutMs: 2_000, idleTimeoutMs: 2_000, queryTimeoutMs: 5_000,
    statementTimeoutMs: 5_000, lockTimeoutMs: 2_000, idleInTransactionSessionTimeoutMs: 5_000,
  });
  const admin = connect(baseUrl, "snapshot-upgrade-admin");
  const runtime = connect(connectionString, "snapshot-upgrade");

  before(async () => {
    await admin.query({ text: `CREATE DATABASE "${databaseName}"` });
    const prefix = await mkdtemp(join(tmpdir(), "snapshot-upgrade-prefix-"));
    try {
      for (const directory of migrationDirectories) for (const name of await readdir(directory)) {
        if (Number(name.slice(0, 4)) <= 25) await copyFile(join(directory, name), join(prefix, name));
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

  const loop = (family: string, listCandidateKeys: RecoveryLoopOptions["listCandidateKeys"], handle: RecoveryLoopOptions["handle"]) =>
    new RecoveryLoop(new PostgresqlRecoveryLeaseStore(runtime), {
      family, workerId: Uint8Array.of(1), batchSize: 10, leaseDurationMs: 30_000, itemDeadlineMs: 10_000, retryDelayMs: 0, concurrency: 1,
      pollingDelayMs: 100, createLeaseToken: randomUUID, listCandidateKeys, handle, reportFailure: () => undefined,
    });

  /** One run of the loops of both families, and what each did with its items. */
  async function runLoops() {
    const incidents = new PostgresqlOperateRecoveryCandidateSource(runtime);
    const incidentStep = new PostgresqlIncidentSnapshotRecoveryStep({
      runtime, maxIncidentsPerProcess: 10,
      gateway: {
        observeIncidents: async ({ hostingProcessInstanceId }) => hostingProcessInstanceId === damaged ? unreadable
          : { status: "observed", incidents: [], heldSteps: [], untakenSteps: { known: true, untaken: [] }, unsupportedIncidents: [unshowableIncident] },
      },
    });
    const work = new PostgresqlWorkRecoveryCandidateSource(runtime);
    const workStep = new PostgresqlWorkSnapshotRecoveryStep({
      ends: { hasKnownEnd: async () => false },
      runtime, maxTasks: 10, catalogs: { readHumanTaskCatalog: async () => null, readCalledDefinition: async () => null },
      gateway: {
        observeOpenWork: async ({ hostingProcessInstanceId }) => hostingProcessInstanceId === damaged ? unreadable
          : { status: "open", openUserTasks: [], unsupportedTasks: [unshowableTask] },
      },
    });
    const runs = [
      await loop("operate.incident-snapshot", async () => await incidents.listCandidateKeys(OperatePostgresqlRecoveryFamily.IncidentSnapshot, 10, 60_000),
        async ({ itemKey }, context) => outcome(await incidentStep.prepare(itemKey, context))).runOnce(),
      await loop("work.snapshot", async () => await work.listCandidateKeys(WorkPostgresqlRecoveryFamily.WorkSnapshot, 10, 60_000),
        async ({ itemKey }, context) => outcome(await workStep.prepare(itemKey, context))).runOnce(),
    ];
    return runs.map(({ claimed, completed, permanentlyFailed }) => ({ claimed, completed, permanentlyFailed }));
  }

  const leases = async (families: readonly string[]) => (await runtime.query({
    text: `
      SELECT family, convert_from(item_key, 'UTF8') AS item, state, attempt_count::text AS attempts, failure_code,
        convert_from(failure_evidence, 'UTF8') AS evidence
      FROM bpmn_platform.recovery_leases WHERE family = ANY($1::text[]) ORDER BY family, item
    `,
    values: [families],
  })).rows;
  const epoch = async () => (await runtime.query({ text: "SELECT epoch FROM bpmn_platform_meta.schema_epoch" })).rows;

  test("each failed snapshot item is read again, its diagnosis is kept and real damage is told as unread", async () => {
    assert.ok("reason" in unshowableTask && "reason" in unshowableIncident);
    const operate = new PostgresqlProcessInstanceRepository(runtime);
    const work = new PostgresqlWorkRepository(runtime);
    for (const id of [shown, damaged]) {
      await operate.recordConfirmed(processPublication(id));
      await work.recordConfirmedProcessInstance(processPublication(id));
    }
    // What the earlier worker left: both items of both families failed, and beside them a failed item of another family.
    for (const family of [...snapshotFamilies, "operate.committed-execution"]) for (const id of [shown, damaged]) {
      await runtime.query({
        text: `
          INSERT INTO bpmn_platform.recovery_leases (family, item_key, state, attempt_count, failure_code, failure_evidence)
          VALUES ($1, $2, 'failed', 3, 'producerDivergence', $3)
        `,
        values: [family, Buffer.from(id), Buffer.from(`["earlier diagnosis of",${JSON.stringify([family, id])}]`)],
      });
    }
    const failedBefore = await leases(snapshotFamilies);
    const otherBefore = await leases(["operate.committed-execution"]);
    for (const family of snapshotFamilies) {
      const claimed = await claimDue(new PostgresqlRecoveryLeaseStore(runtime), {
        family, candidateKeys: [Buffer.from(shown), Buffer.from(damaged)], batchSize: 10, leaseDurationMs: 30_000, workerId: Uint8Array.of(1), createLeaseToken: randomUUID,
      });
      assert.deepEqual(claimed, [], "a failed item is never claimed again");
    }

    // A worker that still holds a snapshot item could fail it by its earlier rules after the migration.
    await runtime.query({
      text: `
        INSERT INTO bpmn_platform.recovery_leases (family, item_key, state, lease_token, worker_id, lease_expires_at, attempt_count)
        VALUES ('work.snapshot', 'held', 'leased', $1, 'earlier', clock_timestamp() + interval '1 hour', 1)
      `,
      values: [randomUUID()],
    });
    await assert.rejects(runPostgresqlMigrations({ connectionString, migrationDirectories }), /still holds a snapshot item/u);
    assert.deepEqual(await epoch(), [{ epoch: 25 }]);
    await runtime.query({ text: "DELETE FROM bpmn_platform.recovery_leases WHERE state = 'leased'" });

    await runPostgresqlMigrations({ connectionString, migrationDirectories });
    assert.deepEqual(await epoch(), [{ epoch: 49 }]);
    assert.deepEqual(await leases(snapshotFamilies), []);
    const setAside = snapshotFamilies.map((family) => `${family}.before-epoch-26`);
    const diagnoses = failedBefore.map((row) => ({ ...row, family: `${String(row.family)}.before-epoch-26` }));
    assert.deepEqual(await leases(setAside), diagnoses);

    const both = { claimed: 2, completed: 2, permanentlyFailed: 0 };
    const nothing = { claimed: 0, completed: 0, permanentlyFailed: 0 };
    assert.deepEqual(await runLoops(), [both, both]);
    assert.deepEqual(await runLoops(), [nothing, nothing], "both lists are complete");
    assert.deepEqual(await leases(snapshotFamilies), []);
    const unread = await runtime.query({
      text: `
        SELECT convert_from(process_instance_id, 'UTF8') AS item, unread_cause
        FROM bpmn_platform.operate_incident_snapshot_generation_items WHERE state = 'unread'
        UNION ALL
        SELECT convert_from(process_instance_id, 'UTF8'), unread_cause
        FROM bpmn_platform.work_snapshot_generation_items WHERE state = 'unread'
      `,
    });
    assert.deepEqual(unread.rows, [{ item: damaged, unread_cause: "unreadable" }, { item: damaged, unread_cause: "unreadable" }]);
    assert.deepEqual(await leases(setAside), diagnoses);
    assert.deepEqual(await leases(["operate.committed-execution"]), otherBefore);
    const read = await runtime.query({
      text: `
        SELECT unsupported_incidents_json AS notices FROM bpmn_platform.operate_incident_snapshot_generation_items WHERE state = 'succeeded'
        UNION ALL
        SELECT unsupported_tasks_json FROM bpmn_platform.work_snapshot_generation_items WHERE state = 'succeeded'
        ORDER BY notices
      `,
    });
    assert.deepEqual(read.rows.map(({ notices }) => JSON.parse(String(notices))), [[unshowableIncident], [unshowableTask]]);
  });
}
