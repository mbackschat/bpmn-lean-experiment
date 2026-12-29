/** Migration 0041 while a recovery Worker of the version before it still reads histories. */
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
  test("the upgrade to released instances requires the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const databaseName = `bpmn_release_upgrade_${randomUUID().replaceAll("-", "")}`;
  const databaseUrl = new URL(baseUrl);
  databaseUrl.pathname = `/${databaseName}`;
  const connectionString = databaseUrl.toString();
  const connect = (target: string, applicationName: string) => createPostgresqlRuntime({
    connectionString: target, applicationName, maxConnections: 2, connectionTimeoutMs: 2_000, idleTimeoutMs: 2_000, queryTimeoutMs: 5_000,
    statementTimeoutMs: 5_000, lockTimeoutMs: 2_000, idleInTransactionSessionTimeoutMs: 5_000,
  });
  const admin = connect(baseUrl, "release-upgrade-admin");
  const runtime = connect(connectionString, "release-upgrade");

  before(async () => {
    await admin.query({ text: `CREATE DATABASE "${databaseName}"` });
    const prefix = await mkdtemp(join(tmpdir(), "release-upgrade-prefix-"));
    try {
      for (const directory of migrationDirectories) for (const name of await readdir(directory)) {
        if (Number(name.slice(0, 4)) <= 40) await copyFile(join(directory, name), join(prefix, name));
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

  test("nothing is changed while an earlier Worker holds a history item, and an expired lease holds nothing up", async () => {
    const made = async () => (await runtime.query({ text: "SELECT to_regclass('bpmn_platform.operate_instance_releases') IS NOT NULL AS made" })).rows[0]?.made;
    for (const family of ["operate.committed-execution", "operate.flow-node-occurrence"]) {
      await runtime.query({
        text: `
          INSERT INTO bpmn_platform.recovery_leases (family, item_key, state, lease_token, worker_id, lease_expires_at, attempt_count)
          VALUES ($1, 'held', 'leased', $2, 'earlier', clock_timestamp() + interval '1 hour', 1)
        `,
        values: [family, randomUUID()],
      });
      await assert.rejects(runPostgresqlMigrations({ connectionString, migrationDirectories }), /still holds a history item before migration 0041/u);
      assert.equal(await made(), false);
      await runtime.query({ text: "UPDATE bpmn_platform.recovery_leases SET lease_expires_at = clock_timestamp() - interval '1 second'" });
    }
    await runPostgresqlMigrations({ connectionString, migrationDirectories });
    assert.equal(await made(), true);
  });
}
