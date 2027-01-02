import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFile } from "node:fs/promises";
import { after, before, test } from "node:test";
import { fileURLToPath } from "node:url";

import {
  PostgresqlExactArtifactStore,
} from "@bpmn-lean/platform-artifact-store";
import { TimerStartWish } from "@bpmn-lean/platform-contracts";
import type { DamagedEntry, DiagnosedFailure } from "@bpmn-lean/platform-contracts";
import { DefinitionCompilationStatus } from "@bpmn-lean/platform-engine-gateway";
import {
  createPostgresqlRuntime,
} from "@bpmn-lean/platform-postgresql-runtime";
import type {
  PostgresqlRuntime,
} from "@bpmn-lean/platform-postgresql-runtime";
import {
  runPostgresqlMigrations,
} from "@bpmn-lean/platform-postgresql-runtime/migrations";

import {
  DefinitionDeploymentService,
  DefinitionsRecoveryFamily,
  decodeDefinitionsRecoveryCandidateKey,
  DefinitionPresentationIntegrityError,
  PostgresqlConfirmedProcessInstanceRepository,
  PostgresqlDefinitionPresentationRepository,
  PostgresqlDefinitionRepository,
  PostgresqlDefinitionScheduleRepository,
  PostgresqlDefinitionTimerStartRepository,
  PostgresqlDefinitionsRecoveryCandidateSource,
  PostgresqlMessageStartPublicationRepository,
} from "@bpmn-lean/platform-definitions";
import type { NewDefinitionMetadata, NewTimerStart } from "@bpmn-lean/platform-definitions";
import {
  catalog,
  registerDefinitionsRepositoryContract,
  schedule,
  timerMetadata,
  type DefinitionsRepositoryContractFactory,
  sidecar,
  decisionFileContents,
  sourceBytes,
  sourceSha256,
  overlayBytes,
  overlayIdentity,
  laterOverlayBytes,
  laterOverlayIdentity,
} from "../support/definitions-repository-contract.ts";
import { registerDefinitionScheduleRepositoryContract } from "../support/definition-schedule-repository-contract.ts";
import { registerDefinitionTimerStartRepositoryContract } from "../support/definition-timer-start-repository-contract.ts";
import { registeringEngine } from "../support/engine-registration.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;

if (baseUrl === undefined) {
  test("PostgreSQL Definitions repositories require the explicit real-database witness", {
    skip: "BPMN_TEST_POSTGRES_URL is not set",
  });
} else {
  const runtime = createTestRuntime(baseUrl, "definitions-contract", 24);
  const artifacts = new PostgresqlExactArtifactStore(runtime);

  before(async () => {
    await runPostgresqlMigrations({
      connectionString: baseUrl,
      // The whole platform catalog. Migration ordinals are global and the loader requires them
      // contiguous, so any multi-package subset is invalid unless it happens to be a prefix.
      migrationDirectories: [
        fileURLToPath(
          new URL("../../../../foundation/artifact-store/migrations", import.meta.url),
        ),
        fileURLToPath(new URL("../../migrations", import.meta.url)),
        fileURLToPath(new URL("../../../operate/migrations", import.meta.url)),
        fileURLToPath(new URL("../../../work/migrations", import.meta.url)),
        fileURLToPath(new URL("../../../../foundation/audit/migrations", import.meta.url)),
        fileURLToPath(
          new URL("../../../../foundation/recovery-runtime/migrations", import.meta.url),
        ),
      ],
    });
  });

  after(async () => {
    await runtime.close();
  });

  const postgresqlRepositories: DefinitionsRepositoryContractFactory = async () => {
    await resetDatabase(runtime);
    await artifacts.put({ sha256: sourceSha256, bytes: sourceBytes });
    await artifacts.put({ ...overlayIdentity, bytes: overlayBytes });
    await artifacts.put({ ...laterOverlayIdentity, bytes: laterOverlayBytes });
    for (const bytes of decisionFileContents) await artifacts.put({ sha256: createHash("sha256").update(bytes).digest("hex"), bytes });
    return {
      definitions: new PostgresqlDefinitionRepository(runtime),
      presentations: new PostgresqlDefinitionPresentationRepository(runtime),
      confirmed: new PostgresqlConfirmedProcessInstanceRepository(runtime),
      schedules: new PostgresqlDefinitionScheduleRepository(runtime),
      messages: new PostgresqlMessageStartPublicationRepository(runtime),
      dispose: async () => undefined,
    };
  };
  registerDefinitionsRepositoryContract("PostgreSQL Definitions repositories", postgresqlRepositories);
  registerDefinitionScheduleRepositoryContract("PostgreSQL Definitions repositories", postgresqlRepositories);
  registerDefinitionTimerStartRepositoryContract("PostgreSQL timers", async () => {
    const { definitions, dispose } = await postgresqlRepositories();
    const candidates = new PostgresqlDefinitionsRecoveryCandidateSource(runtime);
    const due = async (): Promise<readonly string[]> => (await candidates.listCandidateKeys(DefinitionsRecoveryFamily.TimerStart, 100)).map((key) => {
      const candidate = decodeDefinitionsRecoveryCandidateKey(DefinitionsRecoveryFamily.TimerStart, key);
      assert.ok(candidate.family === DefinitionsRecoveryFamily.TimerStart);
      return candidate.processId;
    });
    return { definitions, timers: new PostgresqlDefinitionTimerStartRepository(runtime), instances: new PostgresqlConfirmedProcessInstanceRepository(runtime), due, dispose };
  });

  test("PostgreSQL refuses definition metadata before its exact artifact", async () => {
    await resetDatabase(runtime);
    const repository = new PostgresqlDefinitionRepository(runtime);
    await assert.rejects(
      repository.allocateNext(metadata("Missing_Artifact", "f".repeat(64)), null, []),
      (error: unknown) => postgresqlCode(error) === "23503",
    );
    assert.deepEqual(await repository.listVersions("Missing_Artifact"), []);
    await artifacts.put({ sha256: sourceSha256, bytes: sourceBytes });
    assert.equal(
      (await repository.allocateNext(metadata("Missing_Artifact"), null, [])).version,
      1,
    );
    await assert.rejects(repository.allocateNext({ ...metadata("Missing_Overlay"), sourceOverlay: overlayIdentity }, null, []),
      (error: unknown) => postgresqlCode(error) === "23503");
    assert.deepEqual(await repository.listVersions("Missing_Overlay"), []);
    await artifacts.put({ ...overlayIdentity, bytes: overlayBytes });
    assert.equal((await repository.allocateNext({ ...metadata("Missing_Overlay"), sourceOverlay: overlayIdentity }, null, [])).version, 1);
  });

  test("independent sessions allocate one gap-free process-local version order", async () => {
    await resetDatabase(runtime);
    await artifacts.put({ sha256: sourceSha256, bytes: sourceBytes });
    const runtimes = Array.from(
      { length: 12 },
      (_, index) => createTestRuntime(baseUrl, `definition-allocator-${index}`, 2),
    );
    try {
      const versions = await Promise.all(
        runtimes.map(async (independent) =>
          await new PostgresqlDefinitionRepository(independent)
            .allocateNext(metadata("Concurrent_Process"), null, [])),
      );
      assert.deepEqual(
        versions.map(({ version }) => version).sort((left, right) => left - right),
        Array.from({ length: runtimes.length }, (_, index) => index + 1),
      );
    } finally {
      await Promise.all(runtimes.map(async (independent) => await independent.close()));
    }
  });

  test("rolled-back allocation consumes no process-local version", async () => {
    await resetDatabase(runtime);
    await artifacts.put({ sha256: sourceSha256, bytes: sourceBytes });
    await assert.rejects(
      runtime.transaction(async (session) => {
        await session.query({
          text: `
            INSERT INTO bpmn_platform.definition_version_heads AS head (
              process_id, next_version
            ) VALUES ($1, 2)
            ON CONFLICT (process_id) DO UPDATE
              SET next_version = head.next_version + 1
            RETURNING next_version - 1 AS version
          `,
          values: [Buffer.from("Rollback_Process", "utf8")],
        });
        throw new Error("injected allocation rollback");
      }),
      /injected allocation rollback/u,
    );
    const stored = await new PostgresqlDefinitionRepository(runtime)
      .allocateNext(metadata("Rollback_Process"), null, []);
    assert.equal(stored.version, 1);
  });

  test("one locked process allocation does not block another process row", async () => {
    await resetDatabase(runtime);
    await artifacts.put({ sha256: sourceSha256, bytes: sourceBytes });
    const repository = new PostgresqlDefinitionRepository(runtime);
    await repository.allocateNext(metadata("Locked_Process"), null, []);
    let releaseLock: (() => void) | undefined;
    let reportLocked: (() => void) | undefined;
    const locked = new Promise<void>((resolve) => {
      reportLocked = resolve;
    });
    const release = new Promise<void>((resolve) => {
      releaseLock = resolve;
    });
    const lockOwner = runtime.withDedicatedSession(async (session) => {
      await session.query({ text: "BEGIN ISOLATION LEVEL READ COMMITTED" });
      try {
        await session.query({
          text: `
            UPDATE bpmn_platform.definition_version_heads
            SET next_version = next_version
            WHERE process_id = $1
          `,
          values: [Buffer.from("Locked_Process", "utf8")],
        });
        reportLocked?.();
        await release;
      } finally {
        await session.query({ text: "ROLLBACK" });
      }
    });
    await locked;
    try {
      // The lock is held until this ends, so one that needed it would fail by the server's own limit for the wait for a lock.
      const unrelated = await repository.allocateNext(metadata("Unrelated_Process"), null, []);
      assert.equal(unrelated.version, 1);
    } finally {
      releaseLock?.();
      await lockOwner;
    }
  });

  // The number of a deploy comes from `definition_version_heads`, which the damage does not reach, so only the pending list tells.
  test("a deploy registers neither its own version nor one of no usable number beside it, and another process's deploy registers", async () => {
    await resetDatabase(runtime);
    await artifacts.put({ sha256: sourceSha256, bytes: sourceBytes });
    const repository = new PostgresqlDefinitionRepository(runtime);
    assert.equal((await repository.allocateNext(metadata("Damaged_Process"), null, [])).version, 1);
    const allocate = repository.allocateNext.bind(repository);
    const allocated: string[] = [];
    repository.allocateNext = async (...given) => {
      const definition = await allocate(...given);
      allocated.push(`${definition.processId}/${definition.version}`);
      // Its names and its days of history refer to the number, which PostgreSQL then lets nobody change.
      for (const table of ["definition_processes", "definition_history_days"]) await runtime.query({
        text: `DELETE FROM bpmn_platform.${table} WHERE process_id = $1 AND version = 1`, values: [Buffer.from("Damaged_Process", "utf8")],
      });
      await runtime.query({
        text: `
          UPDATE bpmn_platform.definition_versions SET version = 9007199254740993
          WHERE process_id = $1 AND version = 1
        `,
        values: [Buffer.from("Damaged_Process", "utf8")],
      });
      return definition;
    };
    const engine = registeringEngine();
    const registered = () => engine.registered.map(({ expectedProcessId, version }) => `${expectedProcessId}/${version}`);
    const service = new DefinitionDeploymentService({
      ...engine,
      compileDefinition: async ({ sourceId, semanticProfile }) => ({
        status: DefinitionCompilationStatus.Accepted,
        source: { ...metadata(sourceId).source, id: sourceId },
        diagnostics: [],
        notices: [],
        historyDays: { kind: "none" },
        timerStartSchedule: null,
        userTasks: [],
        resources: [],
        definition: { processId: sourceId, semanticProfile, sourceOverlay: null },
        startCapabilities: { messageStarts: [], timerStarts: [] },
      }),
    }, artifacts, repository);
    const deploy = (processId: string) =>
      service.deploy({ bytes: sourceBytes, decisionFiles: [], sourceId: processId, semanticProfile: "profile-v1", expectedSha256: undefined });

    await assert.rejects(deploy("Damaged_Process"), /a number no version can have/u);
    await assert.rejects(deploy("Damaged_Process"), /a number no version can have/u);
    assert.deepEqual([allocated, registered()], [["Damaged_Process/2", "Damaged_Process/3"], []]);

    await deploy("Sound_Process");
    assert.deepEqual(registered(), ["Sound_Process/1"]);
    assert.deepEqual(await repository.listPendingEngineRegistrations(), [
      { processId: "Damaged_Process", version: null },
      { processId: "Damaged_Process", version: 2 },
      { processId: "Damaged_Process", version: 3 },
    ]);
  });

  test("privileged retained-value corruption fails closed", async () => {
    await resetDatabase(runtime);
    await artifacts.put({ sha256: sourceSha256, bytes: sourceBytes });
    const repository = new PostgresqlDefinitionRepository(runtime);
    await repository.allocateNext(
      metadata("Corrupt_Catalog"),
      catalog(metadata("Corrupt_Catalog")),
      [],
    );
    await runtime.query({
      text: `
        UPDATE bpmn_platform.definition_versions
        SET human_task_catalog_json = '{"not":"canonical"}'
        WHERE process_id = $1 AND version = 1
      `,
      values: [Buffer.from("Corrupt_Catalog", "utf8")],
    });
    await assert.rejects(
      repository.getHumanTaskCatalog({ processId: "Corrupt_Catalog", version: 1 }),
      /canonical Human Task catalog/u,
    );
  });

  test("a damaged version, timer or planned start hides none of the others and is named to whoever counts it", async () => {
    await resetDatabase(runtime);
    await artifacts.put({ sha256: sourceSha256, bytes: sourceBytes });
    const definitions = new PostgresqlDefinitionRepository(runtime);
    const schedules = new PostgresqlDefinitionScheduleRepository(runtime);
    const timers = new PostgresqlDefinitionTimerStartRepository(runtime);
    const timerStart: NewTimerStart = { choice: TimerStartWish.Held, fallback: TimerStartWish.Held, schedule: null, afterLoss: false, atEpochMs: 1 };
    const store = async (processId: string) => await definitions.allocateNext({ ...timerMetadata(), processId }, null, [], 0, timerStart);
    const [first, second] = [await store("A"), await store("A")];
    await store("B");
    for (const { version } of [first, second]) await definitions.recordEngineRegistration({ processId: "A", version }, { state: "registered" });
    await definitions.recordEngineRegistration({ processId: "B", version: 1 }, { state: "registered" });
    await schedules.reserve(schedule(first, "broken", 1));
    await schedules.reserve(schedule(first, "sound", 2));
    const process = Buffer.from("A", "utf8");
    await runtime.query({ text: `UPDATE bpmn_platform.definition_versions SET start_capabilities_json = '{"timerStarts": []}' WHERE process_id = $1 AND version = 2`, values: [process] });
    await runtime.query({ text: "UPDATE bpmn_platform.definition_schedules SET due_at = 'never' WHERE process_id = $1 AND schedule_id = $2", values: [process, Buffer.from("broken", "utf8")] });
    await runtime.query({ text: "UPDATE bpmn_platform.definition_timer_starts SET schedule_json = 'no schedule' WHERE process_id = $1 AND version = 2", values: [process] });
    const without = async <Entry, Name>(list: (passOver: (damaged: DiagnosedFailure) => void) => Promise<readonly Entry[]>, name: (entry: Entry) => Name) => {
      const damaged: (DamagedEntry | undefined)[] = [];
      const entries = await list(({ entry }) => { damaged.push(entry); });
      return [entries.map(name), damaged];
    };
    const [version, timer] = [{ kind: "definitionVersion", processId: "A", version: 2 }, { kind: "timerStart", processId: "A", version: 2 }];
    assert.deepEqual(await without(async (passOver) => await definitions.listLatest(passOver), ({ processId }) => processId), [["B"], [version]]);
    assert.deepEqual(await without(async (passOver) => await definitions.listVersions("A", passOver), ({ version }) => version), [[1], [version]]);
    assert.deepEqual(await without(async (passOver) => await schedules.listForDefinition(first, passOver), ({ reference }) => reference.scheduleId), [["sound"], [{ kind: "plannedStart", processId: "A", version: 1, scheduleId: "broken" }]]);
    assert.deepEqual(await without(async (passOver) => await timers.list(100, passOver), ({ reference }) => reference.processId), [["B"], [timer]]);
    assert.deepEqual(await without(async (passOver) => (await timers.ofProcess("A", passOver)).timers, ({ reference }) => reference.version), [[1], [timer]]);
    await assert.rejects(definitions.listLatest());
    await assert.rejects(schedules.listForDefinition(first));
    await assert.rejects(timers.list(100));
    await assert.rejects(timers.ofProcess("A"));
  });

  test("a waiting version whose processes cannot be read is told as such beside the others", async () => {
    await resetDatabase(runtime);
    await artifacts.put({ sha256: sourceSha256, bytes: sourceBytes });
    const definitions = new PostgresqlDefinitionRepository(runtime);
    for (const processId of ["Check", "Order"]) await definitions.allocateNext(metadata(processId), null, [], 0, undefined, { declared: [processId, `${processId}_2`], called: ["Score"] });
    const damaged = async (column: string, stored: string) => {
      await runtime.query({ text: `UPDATE bpmn_platform.definition_processes SET ${column} = $1 WHERE process_id = $2`, values: [stored, Buffer.from("Check", "utf8")] });
      return (await definitions.pendingProcesses()).map(({ processId, version, declared, called, refusal, unreadable }) => [processId, version, declared, called, refusal, unreadable?.entry]);
    };
    const entry = { kind: "definitionVersion", processId: "Check", version: 1 };
    const order = ["Order", 1, ["Order", "Order_2"], ["Score"], null, undefined];
    assert.deepEqual(await damaged("refusal_json", '["a code alone"]'), [["Check", 1, ["Check", "Check_2"], ["Score"], null, undefined], order], "words for the page alone");
    assert.deepEqual(await damaged("called_json", "[5]"), [["Check", 1, ["Check", "Check_2"], [], null, entry], order]);
    assert.deepEqual(await damaged("declared_json", "[5]"), [["Check", 1, ["Check"], [], null, entry], order]);
  });

  test("privileged presentation XML corruption fails digest validation", async () => {
    await resetDatabase(runtime);
    await artifacts.put({ sha256: sourceSha256, bytes: sourceBytes });
    const repository = new PostgresqlDefinitionPresentationRepository(runtime);
    const exact = sidecar("<bpmndi:BPMNDiagram/>");
    await repository.insertOrCompare(exact);
    await runtime.query({
      text: `
        UPDATE bpmn_platform.definition_diagram_presentations
        SET diagram_interchange_xml = $1
        WHERE source_sha256 = $2 AND effective_generator_sha256 = $3
      `,
      values: [
        Buffer.from("<corrupt/>", "utf8"),
        sourceSha256,
        exact.provenance.effectiveGeneratorSha256,
      ],
    });
    await assert.rejects(
      repository.get({
        schemaEpoch: 1,
        sourceSha256,
        effectiveGeneratorSha256: exact.provenance.effectiveGeneratorSha256,
      }),
      DefinitionPresentationIntegrityError,
    );
  });

  test("migration 0011 backfills legacy direct starts and preserves non-direct nulls", async () => {
    await resetDatabase(runtime);
    const migrationSql = await readFile(
      new URL(
        "../../migrations/0011_definitions-start-command__681798219edab00a928b6289190b823aff6836027d40012d55707cb1ef332b8d.sql",
        import.meta.url,
      ),
      "utf8",
    );
    await runtime.withDedicatedSession(async (session) => {
      await session.query({ text: "BEGIN" });
      try {
        await session.query({ text: `
          ALTER TABLE bpmn_platform.confirmed_process_instances
            DROP CONSTRAINT confirmed_process_instances_direct_start_command,
            DROP COLUMN direct_start_command
        ` });
        await session.query({ text: `
          ALTER TABLE bpmn_platform_meta.schema_epoch
            DROP CONSTRAINT schema_epoch_epoch_check
        ` });
        await session.query({ text: `
          UPDATE bpmn_platform_meta.schema_epoch SET epoch = 10
          WHERE singleton = true
        ` });
        await session.query({ text: `
          ALTER TABLE bpmn_platform_meta.schema_epoch
            ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 10)
        ` });
        await session.query({
          text: `
            INSERT INTO bpmn_platform.confirmed_process_instances (
              process_instance_id, public_instance_json, work_locator,
              direct_intent_json, state, operate_pending, work_pending
            ) VALUES
              ($1, '{}', $2, $3, 'reserved', false, false),
              ($4, '{}', $5, NULL, 'confirmed', true, true)
          `,
          values: [
            Buffer.from("legacy-direct", "utf8"),
            Buffer.from("legacy-direct-locator", "utf8"),
            JSON.stringify({
              protocol: "bpmn-direct-start-v1",
              intentSha256: "b".repeat(64),
            }),
            Buffer.from("legacy-confirmed", "utf8"),
            Buffer.from("legacy-confirmed-locator", "utf8"),
          ],
        });

        await session.query({ text: migrationSql });

        const rows = await session.query({
          text: `
            SELECT process_instance_id, direct_start_command
            FROM bpmn_platform.confirmed_process_instances
            ORDER BY process_instance_id ASC
          `,
        });
        assert.equal(
          Buffer.from(rows.rows[0]!.process_instance_id as Uint8Array).toString("utf8"),
          "legacy-confirmed",
        );
        assert.equal(rows.rows[0]!.direct_start_command, null);
        assert.equal(
          Buffer.from(rows.rows[1]!.process_instance_id as Uint8Array).toString("utf8"),
          "legacy-direct",
        );
        assert.equal(
          Buffer.from(rows.rows[1]!.direct_start_command as Uint8Array).toString("utf8"),
          '{"initialVariables":[]}',
        );
        const epoch = await session.query({
          text: `
            SELECT epoch FROM bpmn_platform_meta.schema_epoch
            WHERE singleton = true
          `,
        });
        assert.deepEqual(epoch.rows, [{ epoch: 11 }]);
      } finally {
        await session.query({ text: "ROLLBACK" });
      }
    });
  });
}

function createTestRuntime(
  connectionString: string,
  applicationName: string,
  maxConnections: number,
): PostgresqlRuntime {
  return createPostgresqlRuntime({
    connectionString,
    applicationName,
    maxConnections,
    connectionTimeoutMs: 2_000,
    idleTimeoutMs: 2_000,
    queryTimeoutMs: 4_000,
    statementTimeoutMs: 4_000,
    lockTimeoutMs: 2_000,
    idleInTransactionSessionTimeoutMs: 4_000,
  });
}

async function resetDatabase(runtime: PostgresqlRuntime): Promise<void> {
  await runtime.query({
    text: `
      TRUNCATE
        bpmn_platform.message_start_publications,
        bpmn_platform.definition_schedules,
        bpmn_platform.confirmed_process_instances,
        bpmn_platform.definition_diagram_presentations,
        bpmn_platform.definition_engine_registrations,
        bpmn_platform.definition_engine_deployments,
        bpmn_platform.definition_decision_files,
        bpmn_platform.definition_history_days,
        bpmn_platform.definition_reached_processes,
        bpmn_platform.definition_newest_processes,
        bpmn_platform.definition_processes,
        bpmn_platform.definition_timer_start_marks,
        bpmn_platform.definition_starts_by_hand,
        bpmn_platform.definition_timer_starts,
        bpmn_platform.definition_versions,
        bpmn_platform.definition_version_heads,
        bpmn_platform.exact_artifacts
    `,
  });
}

function metadata(
  processId: string,
  sha256: string = sourceSha256,
): NewDefinitionMetadata {
  return {
    processId,
    source: {
      kind: "bpmnSource",
      id: "definition.bpmn",
      sha256,
      byteLength: sourceBytes.byteLength,
      declaredEncoding: null,
      decodedAs: "UTF-8",
    },
    semanticProfile: "profile-v1",
    startCapabilities: { messageStarts: [], timerStarts: [] },
    sourceOverlay: null,
  };
}

function postgresqlCode(error: unknown): unknown {
  return error instanceof Error && "code" in error ? error.code : undefined;
}
