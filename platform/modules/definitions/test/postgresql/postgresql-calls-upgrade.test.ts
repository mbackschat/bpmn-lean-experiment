/** Migration 0051 over a database whose versions the engine has taken before it: a caller deployed after it shows on their pages. */
import assert from "node:assert/strict";
import { createHash, randomUUID } from "node:crypto";
import { copyFile, mkdtemp, readdir, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, before, test } from "node:test";
import { fileURLToPath } from "node:url";

import { PostgresqlExactArtifactStore } from "@bpmn-lean/platform-artifact-store";
import { DefinitionDeploymentService, PostgresqlDefinitionRepository } from "@bpmn-lean/platform-definitions";
import { DefinitionRegistrationStatus } from "@bpmn-lean/platform-engine-gateway";
import { CallerGateway } from "@bpmn-lean/platform-engine-gateway/testing";
import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { runPostgresqlMigrations } from "@bpmn-lean/platform-postgresql-runtime/migrations";

import { callingFile, type CallingProcess } from "../support/calling-files.ts";
import { decisionPlatform, profile } from "../support/decision-file-platform.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
const migrationDirectories = ["foundation/artifact-store", "modules/definitions", "modules/operate", "modules/work", "foundation/audit", "foundation/recovery-runtime"]
  .map((owner) => fileURLToPath(new URL(`../../../../${owner}/migrations`, import.meta.url)));

if (baseUrl === undefined) {
  test("the upgrade to the calls between files requires the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const databaseName = `bpmn_calls_upgrade_${randomUUID().replaceAll("-", "")}`;
  const databaseUrl = new URL(baseUrl);
  databaseUrl.pathname = `/${databaseName}`;
  const connectionString = databaseUrl.toString();
  const connect = (target: string, applicationName: string) => createPostgresqlRuntime({
    connectionString: target, applicationName, maxConnections: 4, connectionTimeoutMs: 2_000, idleTimeoutMs: 2_000, queryTimeoutMs: 5_000,
    statementTimeoutMs: 5_000, lockTimeoutMs: 2_000, idleInTransactionSessionTimeoutMs: 5_000,
  });
  const admin = connect(baseUrl, "calls-upgrade-admin");
  const runtime = connect(connectionString, "calls-upgrade");

  before(async () => {
    await admin.query({ text: `CREATE DATABASE "${databaseName}"` });
    const prefix = await mkdtemp(join(tmpdir(), "calls-upgrade-prefix-"));
    try {
      for (const directory of migrationDirectories) for (const name of await readdir(directory)) {
        if (Number(name.slice(0, 4)) <= 50) await copyFile(join(directory, name), join(prefix, name));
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

  test("a version from before the upgrade shows the callers that come after it, by every process of its file, and each caller tells what it calls", async () => {
    const { engine } = decisionPlatform(undefined, CallerGateway);
    const artifacts = new PostgresqlExactArtifactStore(runtime);

    /** The version as a server of that time stored it, and as the engine took it where `isTaken`. */
    const storeAsBefore = async (version: number, isTaken: boolean, ...processes: readonly CallingProcess[]): Promise<void> => {
      const bytes = callingFile(...processes);
      const processId = processes[0]!.id;
      const sha256 = createHash("sha256").update(bytes).digest("hex");
      await artifacts.put({ sha256, bytes });
      const text = (value: string): Buffer => Buffer.from(value, "utf8");
      await runtime.query({
        text: `
          INSERT INTO bpmn_platform.definition_version_heads (process_id, next_version) VALUES ($1, $2::bigint + 1)
          ON CONFLICT (process_id) DO UPDATE SET next_version = excluded.next_version
        `,
        values: [text(processId), version],
      });
      await runtime.query({
        text: `
          INSERT INTO bpmn_platform.definition_versions (process_id, version, source_kind, source_id, source_sha256, source_byte_length,
            source_declared_encoding, source_decoded_as, semantic_profile, start_capabilities_json)
          VALUES ($1, $2, 'bpmnSource', $3, $4, $5, $6, 'UTF-8', $7, $8)
        `,
        values: [text(processId), version, text("s"), sha256, bytes.byteLength, text("UTF-8"), text(profile.id), JSON.stringify({ messageStarts: [], timerStarts: [] })],
      });
      if (!isTaken) return;
      const taken = await engine.registerDefinitionVersion({ bytes, sourceId: "s", expectedSha256: sha256, semanticProfile: profile.id, expectedProcessId: processId, version, sourceOverlay: null, resources: [] });
      assert.equal(taken.status, DefinitionRegistrationStatus.Registered);
      await runtime.query({ text: "INSERT INTO bpmn_platform.definition_engine_registrations (process_id, version, state) VALUES ($1, $2, 'registered')", values: [text(processId), version] });
    };
    await storeAsBefore(1, true, { id: "Check" });
    for (const version of [1, 2]) await storeAsBefore(version, true, { id: "Credit" }, { id: "Score" });
    await storeAsBefore(1, false, { id: "Stock" }, { id: "Bin" });
    await storeAsBefore(1, false, { id: "Late" });

    await runPostgresqlMigrations({ connectionString, migrationDirectories });
    const definitions = new PostgresqlDefinitionRepository(runtime);
    const deployment = new DefinitionDeploymentService(engine, artifacts, definitions);
    const deploy = async (...processes: readonly CallingProcess[]) => {
      const result = await deployment.deploy({ bytes: callingFile(...processes), decisionFiles: [], sourceId: "s", semanticProfile: profile.id, expectedSha256: undefined });
      assert.equal(result.status, "deployed", JSON.stringify(result));
    };
    const page = async (processId: string, version: number) => {
      const { numbers, callersInForce: { listed, total, behind }, areProcessesKnown } = (await deployment.getCalls({ processId, version }))!;
      assert.equal(areProcessesKnown, true);
      return { numbers: numbers.map((number) => `${number.processId} ${String(number.version)} of ${String(number.newest)}`).toSorted(), callers: listed.map(({ caller }) => caller.processId), total, behind };
    };
    assert.deepEqual(await page("Check", 1), { numbers: [], callers: [], total: 0, behind: 0 });

    await deploy({ id: "Order", calls: ["Check", "Score"] });
    await deploy({ id: "Shop", calls: ["Credit", "Order"] });
    assert.deepEqual(await page("Check", 1), { numbers: ["Check 1 of 1"], callers: ["Order", "Shop"], total: 2, behind: 0 });
    const both = { callers: ["Order", "Shop"], total: 2, behind: 0 };
    assert.deepEqual(await page("Credit", 2), { numbers: ["Credit 2 of 2", "Score 2 of 2"], ...both }, "one caller after the other tells its numbers");
    assert.deepEqual(await page("Credit", 1), { numbers: [], ...both }, "a version that nobody calls tells its processes from its file");
    assert.deepEqual((await deployment.getCalls({ processId: "Order", version: 1 }))!.calls!.listed.map(({ path }) => path.at(-1)!.upload),
      [{ processId: "Check", version: 1 }, { processId: "Credit", version: 2 }]);

    // One that was pending over the upgrade: a caller asks for it before it is bound, and the round takes the one that nobody calls.
    await deploy({ id: "Return", calls: ["Stock"] });
    assert.deepEqual(await page("Stock", 1), { numbers: ["Bin 1 of 1", "Stock 1 of 1"], callers: ["Return"], total: 1, behind: 0 });
    await deployment.reconcileAll({ reportFailure: (error) => { throw error; } });
    assert.deepEqual(await definitions.engineRegistration({ processId: "Late", version: 1 }), { state: "registered" });
    assert.deepEqual(await page("Late", 1), { numbers: ["Late 1 of 1"], callers: [], total: 0, behind: 0 });
  });
}
