/** Migration 0034 over a database in which an earlier worker gave up histories whose Runs were gone. */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { copyFile, mkdtemp, readdir, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, before, test } from "node:test";
import { fileURLToPath } from "node:url";

import {
  OperatePostgresqlRecoveryFamily,
  PostgresqlExecutionRecoveryStep,
  PostgresqlOperateRecoveryCandidateSource,
  PostgresqlProcessInstanceRepository,
  readPostgresqlOccurrenceSnapshot,
} from "@bpmn-lean/platform-operate";
import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { runPostgresqlMigrations } from "@bpmn-lean/platform-postgresql-runtime/migrations";
import { PostgresqlRecoveryLeaseStore, RecoveryHandlerOutcomeKind, RecoveryLoop } from "@bpmn-lean/platform-recovery-runtime";

import { firstPage, headOnlyPage, registration } from "../../../../modules/operate/test/execution-publication-fixture.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
const migrationDirectories = ["foundation/artifact-store", "modules/definitions", "modules/operate", "modules/work", "foundation/audit", "foundation/recovery-runtime"]
  .map((owner) => fileURLToPath(new URL(`../../../../${owner}/migrations`, import.meta.url)));
const families = ["operate.committed-execution", "operate.flow-node-occurrence"] as const;

if (baseUrl === undefined) {
  test("the upgrade of given-up histories requires the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const databaseName = `bpmn_gap_upgrade_${randomUUID().replaceAll("-", "")}`;
  const databaseUrl = new URL(baseUrl);
  databaseUrl.pathname = `/${databaseName}`;
  const connectionString = databaseUrl.toString();
  const connect = (target: string, applicationName: string) => createPostgresqlRuntime({
    connectionString: target, applicationName, maxConnections: 4, connectionTimeoutMs: 2_000, idleTimeoutMs: 2_000, queryTimeoutMs: 5_000,
    statementTimeoutMs: 5_000, lockTimeoutMs: 2_000, idleInTransactionSessionTimeoutMs: 5_000,
  });
  const admin = connect(baseUrl, "gap-upgrade-admin");
  const runtime = connect(connectionString, "gap-upgrade");

  before(async () => {
    await admin.query({ text: `CREATE DATABASE "${databaseName}"` });
    const prefix = await mkdtemp(join(tmpdir(), "gap-upgrade-prefix-"));
    try {
      for (const directory of migrationDirectories) for (const name of await readdir(directory)) {
        if (Number(name.slice(0, 4)) <= 33) await copyFile(join(directory, name), join(prefix, name));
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

  const leases = async () => (await runtime.query({
    text: "SELECT family, convert_from(item_key, 'UTF8') AS item, failure_code FROM bpmn_platform.recovery_leases ORDER BY family, item",
  })).rows.map((row) => Object.values(row));

  test("a history given up over a gap or an unknown instance is read once more, the one with the gap gets it, and a contradicted one stays given up", async () => {
    const id = registration.instance.processInstanceId;
    await new PostgresqlProcessInstanceRepository(runtime).recordConfirmed({ instance: registration.instance, locator: registration.locator });
    for (const family of families) for (const [item, code] of [[id, "producerGap"], ["contradicted", "producerDivergence"], ["unknown", "impossibleAuthority"]] as const) {
      await runtime.query({
        text: `
          INSERT INTO bpmn_platform.recovery_leases (family, item_key, state, attempt_count, failure_code, failure_evidence)
          VALUES ($1, $2, 'failed', 3, $3, 'earlier')
        `,
        values: [family, Buffer.from(item), code],
      });
    }
    await runtime.query({
      text: `
        INSERT INTO bpmn_platform.recovery_leases (family, item_key, state, lease_token, worker_id, lease_expires_at, attempt_count)
        VALUES ('operate.committed-execution', 'held', 'leased', $1, 'earlier', clock_timestamp() + interval '1 hour', 1)
      `,
      values: [randomUUID()],
    });
    await assert.rejects(runPostgresqlMigrations({ connectionString, migrationDirectories }), /still holds a history item/u);
    assert.equal((await runtime.query({ text: "SELECT to_regclass('bpmn_platform.operate_execution_history_gaps') AS made" })).rows[0]?.made, null);
    await runtime.query({ text: "DELETE FROM bpmn_platform.recovery_leases WHERE state = 'leased'" });
    await runPostgresqlMigrations({ connectionString, migrationDirectories });
    assert.deepEqual(await leases(), families.flatMap((family) => [
      [family, "contradicted", "producerDivergence"], [`${family}.before-epoch-34`, id, "producerGap"], [`${family}.before-epoch-34`, "unknown", "impossibleAuthority"],
    ]).toSorted(([left], [right]) => left! < right! ? -1 : 1));

    const { rows: [read] } = await runtime.query({
      text: "SELECT history_read_at_epoch_ms = registered_at_epoch_ms AS since_start FROM bpmn_platform.operate_process_instances",
    });
    assert.equal(read?.since_start, true, "an instance that was never read may lack steps since its start");

    const candidates = new PostgresqlOperateRecoveryCandidateSource(runtime);
    const step = new PostgresqlExecutionRecoveryStep({ runtime, gateway: { observe: async ({ afterRevision }) => afterRevision === 0
      ? { kind: "gap", retainedAfterRevision: 2, early: false }
      : { kind: "available", page: { ...headOnlyPage(2, false), current: firstPage().current } } } });
    const loop = new RecoveryLoop(new PostgresqlRecoveryLeaseStore(runtime), {
      family: families[0], workerId: Uint8Array.of(1), batchSize: 10, leaseDurationMs: 30_000, itemDeadlineMs: 10_000, retryDelayMs: 0, concurrency: 1,
      pollingDelayMs: 100, createLeaseToken: randomUUID, reportFailure: () => undefined,
      listCandidateKeys: async () => await candidates.listCandidateKeys(OperatePostgresqlRecoveryFamily.CommittedExecution, 10),
      handle: async ({ itemKey }) => {
        const result = await step.prepare(itemKey);
        return result.kind === "complete" ? { kind: RecoveryHandlerOutcomeKind.Complete, apply: result.apply, cause: result.cause } : assert.fail(result.kind);
      },
    });
    const { claimed, completed } = await loop.runOnce();
    assert.deepEqual([claimed, completed], [1, 1]);
    const execution = (await readPostgresqlOccurrenceSnapshot(runtime, id))?.execution;
    assert.deepEqual([execution?.headRevision, execution?.gaps.map(({ afterRevision, throughRevision }) => [afterRevision, throughRevision])], [2, [[0, 2]]]);
  });
}
