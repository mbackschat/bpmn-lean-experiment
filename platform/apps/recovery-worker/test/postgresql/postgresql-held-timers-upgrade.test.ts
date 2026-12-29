/** Migration 0042 over a database whose versions with a Timer start never started an instance by it. */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { copyFile, mkdtemp, readdir, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, before, test } from "node:test";
import { fileURLToPath } from "node:url";

import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { runPostgresqlMigrations } from "@bpmn-lean/platform-postgresql-runtime/migrations";
import { PostgresqlDefinitionTimerStartRepository } from "@bpmn-lean/platform-definitions";
const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
const migrationDirectories = ["foundation/artifact-store", "modules/definitions", "modules/operate", "modules/work", "foundation/audit", "foundation/recovery-runtime"]
  .map((owner) => fileURLToPath(new URL(`../../../../${owner}/migrations`, import.meta.url)));

if (baseUrl === undefined) {
  test("the upgrade of stored Timer starts requires the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const databaseName = `bpmn_held_timers_upgrade_${randomUUID().replaceAll("-", "")}`;
  const databaseUrl = new URL(baseUrl);
  databaseUrl.pathname = `/${databaseName}`;
  const connectionString = databaseUrl.toString();
  const connect = (target: string, applicationName: string) => createPostgresqlRuntime({
    connectionString: target, applicationName, maxConnections: 4, connectionTimeoutMs: 2_000, idleTimeoutMs: 2_000, queryTimeoutMs: 5_000,
    statementTimeoutMs: 5_000, lockTimeoutMs: 2_000, idleInTransactionSessionTimeoutMs: 5_000,
  });
  const admin = connect(baseUrl, "held-timers-upgrade-admin");
  const runtime = connect(connectionString, "held-timers-upgrade");

  before(async () => {
    await admin.query({ text: `CREATE DATABASE "${databaseName}"` });
    const prefix = await mkdtemp(join(tmpdir(), "held-timers-upgrade-prefix-"));
    try {
      for (const directory of migrationDirectories) for (const name of await readdir(directory)) {
        if (Number(name.slice(0, 4)) <= 41) await copyFile(join(directory, name), join(prefix, name));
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

  test("a version with a Timer start is held after the upgrade, unless a later registered one replaced it", async () => {
    const sha256 = "a".repeat(64);
    await runtime.query({ text: "INSERT INTO bpmn_platform.exact_artifacts (sha256, bytes, byte_length) VALUES ($1, $2, 1)", values: [sha256, Buffer.from("x")] });
    for (const [processId, version, startEventId, state] of [
      ["A", 1, "S", "registered"], ["A", 2, "S", "registered"], ["A", 3, "S", null], ["B", 1, null, "registered"], ["C", 1, "S", null], ["D", 1, "S", "refused"],
    ] as const) {
      const timerStarts = startEventId === null ? [] : [{ startEventId, durationMs: 1_000 }];
      await runtime.query({
        text: `
          INSERT INTO bpmn_platform.definition_versions (
            process_id, version, source_kind, source_id, source_sha256, source_byte_length, source_decoded_as, semantic_profile, start_capabilities_json
          ) VALUES ($1, $2, 'bpmnSource', $3, $4, 1, 'UTF-8', $5, $6)
        `,
        values: [Buffer.from(processId), version, Buffer.from("source"), sha256, Buffer.from("profile"), JSON.stringify({ messageStarts: [], timerStarts })],
      });
      if (state !== null) await runtime.query({
        text: "INSERT INTO bpmn_platform.definition_engine_registrations (process_id, version, state, refusal_code) VALUES ($1, $2, $3, $4)",
        values: [Buffer.from(processId), version, state, state === "refused" ? "test.refused" : null],
      });
    }
    await runPostgresqlMigrations({ connectionString, migrationDirectories });
    const repository = new PostgresqlDefinitionTimerStartRepository(runtime);
    const timers = await repository.list(100);
    assert.deepEqual(timers.map(({ reference }) => `${reference.processId}/${reference.version}`), ["A/2", "A/3", "C/1"]);
    for (const { wanted, setBy, confirmed, beginsHeld, startEventId, schedule } of timers) {
      assert.deepEqual([wanted, setBy, confirmed, beginsHeld, startEventId, schedule], ["held", "update", false, true, "S", null]);
    }
    // Every stored version can be started by hand, also the replaced one that got no timer.
    await repository.recordStartByHand({ reference: { processId: "A", version: 1 }, processInstanceId: "by-hand", actorId: "olga", atEpochMs: 1 });
  });
}
