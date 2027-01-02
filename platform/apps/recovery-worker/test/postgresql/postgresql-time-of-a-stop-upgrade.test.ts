/** Migration 0049 over instances that stopped before it, and while a recovery Worker of the version before it still reads histories. */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { copyFile, mkdtemp, readdir, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, before, test } from "node:test";
import { fileURLToPath } from "node:url";

import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { runPostgresqlMigrations } from "@bpmn-lean/platform-postgresql-runtime/migrations";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
const migrationDirectories = ["foundation/artifact-store", "modules/definitions", "modules/operate", "modules/work", "foundation/audit", "foundation/recovery-runtime"]
  .map((owner) => fileURLToPath(new URL(`../../../../${owner}/migrations`, import.meta.url)));

if (baseUrl === undefined) {
  test("the upgrade to the time of a stop requires the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const databaseName = `bpmn_stop_time_upgrade_${randomUUID().replaceAll("-", "")}`;
  const databaseUrl = new URL(baseUrl);
  databaseUrl.pathname = `/${databaseName}`;
  const connectionString = databaseUrl.toString();
  const connect = (target: string, applicationName: string) => createPostgresqlRuntime({
    connectionString: target, applicationName, maxConnections: 2, connectionTimeoutMs: 2_000, idleTimeoutMs: 2_000, queryTimeoutMs: 5_000,
    statementTimeoutMs: 5_000, lockTimeoutMs: 2_000, idleInTransactionSessionTimeoutMs: 5_000,
  });
  const admin = connect(baseUrl, "stop-time-upgrade-admin");
  const runtime = connect(connectionString, "stop-time-upgrade");

  before(async () => {
    await admin.query({ text: `CREATE DATABASE "${databaseName}"` });
    const prefix = await mkdtemp(join(tmpdir(), "stop-time-upgrade-prefix-"));
    try {
      for (const directory of migrationDirectories) for (const name of await readdir(directory)) {
        if (Number(name.slice(0, 4)) <= 48) await copyFile(join(directory, name), join(prefix, name));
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

  test("each stop from before gets the time of its last whole reading or of the upgrade, and no other instance a time", async () => {
    for (const [index, [id, status, stopped, readAt]] of ([
      ["stopped", "healthy", "stoppedByEngine", 7_000], ["never-read-whole", "healthy", "stoppedUnknown", null], ["ended", "endedOutside", null, null], ["running", "healthy", null, 7_000], ["released", "released", "stoppedByEngine", null],
    ] as const).entries()) {
      await runtime.query({
        text: `
          WITH process AS (
            INSERT INTO bpmn_platform.operate_process_instances (process_instance_id, process_id, definition_version, source_sha256, public_identity_json, process_locator, observation, population_ordinal)
            VALUES ($1, 'Order', 1, $2, '{}', 'locator', 'active', $6)
          )
          INSERT INTO bpmn_platform.operate_execution_publications (process_instance_id, identity_json, status, head_revision, current_json, current_process_status, current_stopped, last_complete_observed_at_epoch_ms)
          VALUES ($1, '{}', $3, 0, '{}', 'running', $4, $5)
        `,
        values: [Buffer.from(id), "0".repeat(64), status, stopped, readAt, index + 1],
      });
    }
    const lease = "INSERT INTO bpmn_platform.recovery_leases (family, item_key, state, lease_token, worker_id, lease_expires_at, attempt_count) VALUES ('operate.committed-execution', 'held', 'leased', $1, 'earlier', clock_timestamp() + interval '1 hour', 1)";
    await runtime.query({ text: lease, values: [randomUUID()] });
    await assert.rejects(runPostgresqlMigrations({ connectionString, migrationDirectories }), /still holds a history item before migration 0049/u);
    await runtime.query({ text: "UPDATE bpmn_platform.recovery_leases SET lease_expires_at = clock_timestamp() - interval '1 second'" });

    const from = Number(await runtime.databaseClockEpochMs());
    await runPostgresqlMigrations({ connectionString, migrationDirectories });
    const { rows } = await runtime.query({ text: "SELECT convert_from(process_instance_id, 'UTF8') AS id, stop_noticed_at_epoch_ms AS at FROM bpmn_platform.operate_execution_publications ORDER BY 1" });
    const until = Number(await runtime.databaseClockEpochMs());
    assert.deepEqual(rows.map(({ id, at }) => [id, at === null ? null : Number(at) >= from && Number(at) <= until ? "the upgrade" : Number(at)]),
      [["ended", "the upgrade"], ["never-read-whole", "the upgrade"], ["released", null], ["running", null], ["stopped", 7_000]]);
    await assert.rejects(runtime.query({ text: "UPDATE bpmn_platform.operate_execution_publications SET current_stopped = 'stoppedByEngine' WHERE process_instance_id = 'running'" }),
      ({ code }: Error & Readonly<{ code?: string }>) => code === "23514", "a stop without its time");
  });
}
