import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { mkdtemp, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";

import {
  ArtifactConflictError,
  ArtifactPutStatus,
  FileArtifactStore,
} from "@bpmn-lean/platform-artifact-store";
import type {
  ArtifactPutRequest,
  ArtifactPutResult,
} from "@bpmn-lean/platform-artifact-store";
import { DamagedEntryKind, DiagnosedFailure, FailureDiagnosis, withoutPerson } from "@bpmn-lean/platform-contracts";
import {
  createBpmnEngineGatewayRuntime,
  DefinitionCompilationStatus,
  DefinitionRegistrationStatus,
} from "@bpmn-lean/platform-engine-gateway";
import type {
  DefinitionCompilationRequest,
  DefinitionCompilationResult,
  DefinitionCompiler,
  DefinitionVersionRegistrar,
} from "@bpmn-lean/platform-engine-gateway";

import {
  DefinitionArtifactIntegrityError,
  DefinitionSchemaResetRequiredError,
  DefinitionDeploymentService,
  DefinitionDeploymentStatus,
  DefinitionEngineRegistrationError,
  SqliteDefinitionRepository,
} from "@bpmn-lean/platform-definitions";
import type {
  ExactArtifactStore,
} from "@bpmn-lean/platform-definitions";
import { registeringEngine } from "./support/engine-registration.ts";

const encoder = new TextEncoder();

/** The reader cannot yet produce a notice, so the compiler stub states one. */
const ignoredArrow = { code: "reader.dataArrowIgnored", element: "Task_Review", detail: "DataObjectReference_1" };

function sha256(bytes: Uint8Array): string {
  return createHash("sha256").update(bytes).digest("hex");
}

class MemoryArtifactStore implements ExactArtifactStore {
  readonly puts: ArtifactPutRequest[] = [];
  readonly content = new Map<string, Uint8Array>();
  putFailure: Error | null = null;

  async put(request: ArtifactPutRequest): Promise<ArtifactPutResult> {
    this.puts.push({
      sha256: request.sha256,
      bytes: Uint8Array.from(request.bytes),
    });
    if (this.putFailure !== null) {
      throw this.putFailure;
    }
    const alreadyPresent = this.content.has(request.sha256);
    this.content.set(request.sha256, Uint8Array.from(request.bytes));
    return {
      status: alreadyPresent
        ? ArtifactPutStatus.AlreadyPresent
        : ArtifactPutStatus.Stored,
    };
  }

  async get(digest: string): Promise<Uint8Array | null> {
    const bytes = this.content.get(digest);
    return bytes === undefined ? null : Uint8Array.from(bytes);
  }
}

class AcceptedCompiler implements DefinitionCompiler, DefinitionVersionRegistrar {
  readonly #engine = registeringEngine();
  readonly registered = this.#engine.registered;
  readonly registerDefinitionVersion = this.#engine.registerDefinitionVersion;
  readonly registeredVersions = this.#engine.registeredVersions;
  readonly recordedVersion = this.#engine.recordedVersion;
  readonly readDefinitionNotices = this.#engine.readDefinitionNotices;
  readonly #processId: string;
  readonly #gate: Promise<void>;
  readonly #timerStarts: ReadonlyArray<Readonly<{
    startEventId: string;
    durationMs: number;
  }>>;
  seenExpectedSha256: string | undefined;

  constructor(
    processId: string,
    gate: Promise<void> = Promise.resolve(),
    timerStarts: ReadonlyArray<Readonly<{
      startEventId: string;
      durationMs: number;
    }>> = [{ startEventId: "TimerStart", durationMs: 1_000 }],
  ) {
    this.#processId = processId;
    this.#gate = gate;
    this.#timerStarts = timerStarts;
  }

  async compileDefinition(
    request: DefinitionCompilationRequest,
  ): Promise<DefinitionCompilationResult> {
    await this.#gate;
    this.seenExpectedSha256 = request.expectedSha256;
    const digest = sha256(request.bytes);
    return {
      status: DefinitionCompilationStatus.Accepted,
      source: {
        kind: "bpmnSource",
        id: request.sourceId,
        sha256: digest,
        byteLength: request.bytes.byteLength,
        declaredEncoding: null,
        decodedAs: "UTF-8",
      },
      diagnostics: [],
      notices: [ignoredArrow],
      historyDays: { kind: "none" },
      timerStartSchedule: null,
      userTasks: [],
      resources: [],
      definition: {
      sourceOverlay: null,
        processId: this.#processId,
        semanticProfile: request.semanticProfile,
      },
      startCapabilities: {
        messageStarts: [],
        timerStarts: this.#timerStarts.map((capability) => ({ ...capability })),
      },
    };
  }
}

async function withRepository(
  run: (
    fixture: Readonly<{
      databaseFile: string;
      repository: SqliteDefinitionRepository;
    }>,
  ) => Promise<void>,
): Promise<void> {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-definitions-"));
  const databaseFile = join(root, "definitions.sqlite");
  const repository = new SqliteDefinitionRepository(databaseFile);
  try {
    await run({ databaseFile, repository });
  } finally {
    if (repository.isOpen) {
      repository.close();
    }
    await rm(root, { recursive: true, force: true });
  }
}

test("snapshots bytes and every scalar before the compiler can yield", async () => {
  await withRepository(async ({ repository }) => {
    let releaseCompilation = (): void => {};
    const gate = new Promise<void>((resolve) => {
      releaseCompilation = resolve;
    });
    const compiler = new AcceptedCompiler("Process_Original", gate);
    const artifacts = new MemoryArtifactStore();
    const service = new DefinitionDeploymentService(
      compiler,
      artifacts,
      repository,
    );
    const originalBytes = encoder.encode("<original-exact-bpmn/>");
    const expectedBytes = Uint8Array.from(originalBytes);
    const originalDigest = sha256(originalBytes);
    const request = {
      bytes: originalBytes,
      decisionFiles: [],
      sourceId: "original-source",
      semanticProfile: "original-profile",
      expectedSha256: originalDigest,
    };

    const deployment = service.deploy(request);
    originalBytes.fill(0);
    request.sourceId = "mutated-source";
    request.semanticProfile = "mutated-profile";
    request.expectedSha256 = "f".repeat(64);
    releaseCompilation();

    const result = await deployment;
    assert.equal(result.status, DefinitionDeploymentStatus.Deployed);
    assert.deepEqual(result.definition, {
      processId: "Process_Original",
      version: 1,
      source: {
        kind: "bpmnSource",
        id: "original-source",
        sha256: originalDigest,
        byteLength: expectedBytes.byteLength,
        declaredEncoding: null,
        decodedAs: "UTF-8",
      },
      semanticProfile: "original-profile",
      startCapabilities: {
        messageStarts: [],
        timerStarts: [{ startEventId: "TimerStart", durationMs: 1_000 }],
      },
      sourceOverlay: null,
    });
    assert.equal(compiler.seenExpectedSha256, originalDigest);
    assert.deepEqual(
      await service.getDefinitionSource({
        processId: "Process_Original",
        version: 1,
      }),
      expectedBytes,
    );
  });
});

test("round-trips exact Timer Start capability through SQLite reopen", async () => {
  await withRepository(async ({ databaseFile, repository }) => {
    const service = new DefinitionDeploymentService(
      new AcceptedCompiler("Process_Timer"),
      new MemoryArtifactStore(),
      repository,
    );
    const deployed = await deployText(service, "timer-capability");
    assert.deepEqual(deployed.definition?.startCapabilities, {
      messageStarts: [],
      timerStarts: [{ startEventId: "TimerStart", durationMs: 1_000 }],
    });
    repository.close();

    const reopened = new SqliteDefinitionRepository(databaseFile);
    try {
      assert.deepEqual(
        (await reopened.get({ processId: "Process_Timer", version: 1 }))
          ?.startCapabilities,
        {
          messageStarts: [],
          timerStarts: [{ startEventId: "TimerStart", durationMs: 1_000 }],
        },
      );
    } finally {
      reopened.close();
    }
  });
});

test("round-trips an exact empty start capability collection", async () => {
  await withRepository(async ({ databaseFile, repository }) => {
    const service = new DefinitionDeploymentService(
      new AcceptedCompiler("Process_Empty", Promise.resolve(), []),
      new MemoryArtifactStore(),
      repository,
    );
    const deployed = await deployText(service, "empty-capability");
    assert.deepEqual(deployed.definition?.startCapabilities, {
      messageStarts: [],
      timerStarts: [],
    });
    repository.close();

    const reopened = new SqliteDefinitionRepository(databaseFile);
    try {
      assert.deepEqual(
        (await reopened.get({ processId: "Process_Empty", version: 1 }))
          ?.startCapabilities,
        { messageStarts: [], timerStarts: [] },
      );
    } finally {
      reopened.close();
    }
  });
});

test("refuses old-shape capability corruption instead of repairing it", async () => {
  await withRepository(async ({ databaseFile, repository }) => {
    const service = new DefinitionDeploymentService(
      new AcceptedCompiler("Process_Corrupt"),
      new MemoryArtifactStore(),
      repository,
    );
    await deployText(service, "corrupt-capability");
    repository.close();
    const database = new DatabaseSync(databaseFile);
    database.prepare(`
      UPDATE definition_versions
      SET start_capabilities_json = ?
      WHERE process_id = ? AND version = ?
    `).run('{"timerStarts": []}', "Process_Corrupt", 1);
    database.close();

    const reopened = new SqliteDefinitionRepository(databaseFile);
    try {
      await assert.rejects(
        reopened.get({ processId: "Process_Corrupt", version: 1 }),
        /only messageStarts and timerStarts/u,
      );
    } finally {
      reopened.close();
    }
  });
});

test("rejects the older definition schema with an actionable reset error", async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-old-definitions-"));
  const databaseFile = join(root, "definitions.sqlite");
  try {
    const database = new DatabaseSync(databaseFile);
    database.exec(`
      CREATE TABLE definition_versions (
        process_id TEXT NOT NULL,
        version INTEGER NOT NULL,
        PRIMARY KEY (process_id, version)
      ) STRICT
    `);
    database.close();

    assert.throws(
      () => new SqliteDefinitionRepository(databaseFile),
      (error: unknown) => {
        assert.ok(error instanceof DefinitionSchemaResetRequiredError);
        assert.match(error.message, /keep the old PLATFORM_DATA_DIRECTORY and set it to a new, empty directory/u);
        return true;
      },
    );
  } finally {
    await rm(root, { recursive: true, force: true });
  }
});

test("returns exact engine rejection diagnostics and performs zero writes", async () => {
  await withRepository(async ({ repository }) => {
    const runtime = createBpmnEngineGatewayRuntime({
      inPersonsTime: withoutPerson,
      maxSourceBytes: 1_024,
      temporalAddress: "localhost:7233",
      temporalTls: null,
      temporalNamespace: "default",
      temporalTaskQueue: "unused-test-queue",
      temporalConnectTimeoutMs: 100,
      profileRelations: () => [],
      servedRequirements: { timers: true, messages: true, effects: true, userTasks: true, calls: true },
      reportFailure: () => undefined,
      reportRefusedCompletion: () => undefined,
    });
    const rejectedCompilation = await runtime.gateway.compileDefinition({
      bytes: encoder.encode("<not-bpmn>"),
      resources: [],
      sourceId: "rejected-source",
      semanticProfile: "test-profile",
      expectedSha256: undefined,
    });
    await runtime.close();
    assert.equal(
      rejectedCompilation.status,
      DefinitionCompilationStatus.Rejected,
    );
    const fixedCompiler: DefinitionCompiler & DefinitionVersionRegistrar = {
      ...registeringEngine(),
      compileDefinition: async () => rejectedCompilation,
    };
    const artifacts = new MemoryArtifactStore();
    const service = new DefinitionDeploymentService(
      fixedCompiler,
      artifacts,
      repository,
    );

    const result = await service.deploy({
      bytes: encoder.encode("ignored by fixed compiler"),
      decisionFiles: [],
      sourceId: "request-source",
      semanticProfile: "request-profile",
      expectedSha256: undefined,
    });

    assert.equal(result.status, DefinitionDeploymentStatus.Rejected);
    assert.deepEqual(result.source, rejectedCompilation.source);
    assert.deepEqual(result.diagnostics, rejectedCompilation.diagnostics);
    assert.ok(result.diagnostics.length > 0);
    assert.deepEqual(artifacts.puts, []);
    assert.deepEqual(await service.listLatestDefinitions(), { definitions: [], unnamed: 0 });
  });
});

test("registers each stored version with the engine under the version it was allocated", async () => {
  await withRepository(async ({ repository }) => {
    const compiler = new AcceptedCompiler("Process_Registered");
    const service = new DefinitionDeploymentService(compiler, new MemoryArtifactStore(), repository);
    await deployText(service, "r-1");
    await deployText(service, "r-2");
    assert.deepEqual(compiler.registered.map(({ sourceId, expectedProcessId, version, sourceOverlay }) =>
      ({ sourceId, expectedProcessId, version, sourceOverlay })), [
      { sourceId: "r-1", expectedProcessId: "Process_Registered", version: 1, sourceOverlay: null },
      { sourceId: "r-2", expectedProcessId: "Process_Registered", version: 2, sourceOverlay: null },
    ]);
    assert.deepEqual(compiler.registered.map(({ bytes, expectedSha256 }) => [new TextDecoder().decode(bytes), expectedSha256]),
      [["r-1", sha256(encoder.encode("r-1"))], ["r-2", sha256(encoder.encode("r-2"))]]);
  });
});

test("a version the engine refuses to register stays stored but unlisted, and the deployment raises the engine's code", async () => {
  await withRepository(async ({ repository }) => {
    const accepted = new AcceptedCompiler("Process_Refused");
    const refusing: DefinitionCompiler & DefinitionVersionRegistrar = {
      ...registeringEngine(),
      compileDefinition: (request) => accepted.compileDefinition(request),
      registerDefinitionVersion: async () => ({
        status: DefinitionRegistrationStatus.Refused,
        failure: { code: "deployment.messageStartName", evidence: "refused" },
      }),
    };
    const service = new DefinitionDeploymentService(refusing, new MemoryArtifactStore(), repository);
    await assert.rejects(deployText(service, "x-1"), (error: unknown) =>
      error instanceof DefinitionEngineRegistrationError && error.code === "deployment.messageStartName" &&
      error.definition.processId === "Process_Refused" && error.definition.version === 1);
    assert.deepEqual(serviceKeys((await service.listLatestDefinitions()).definitions), []);
    assert.equal((await service.getDefinitionMetadata({ processId: "Process_Refused", version: 1 }))?.version, 1);
  });
});

test("allocates independent positive ordinals within each process", async () => {
  await withRepository(async ({ repository }) => {
    const artifacts = new MemoryArtifactStore();
    const processA = new DefinitionDeploymentService(
      new AcceptedCompiler("Process_A"),
      artifacts,
      repository,
    );
    const processB = new DefinitionDeploymentService(
      new AcceptedCompiler("Process_B"),
      artifacts,
      repository,
    );

    const versions = [
      await deployText(processA, "a-1"),
      await deployText(processB, "b-1"),
      await deployText(processA, "a-2"),
    ].map(({ definition }) => definition?.version);

    assert.deepEqual(versions, [1, 1, 2]);
    assert.deepEqual(
      serviceKeys((await processA.listLatestDefinitions()).definitions),
      ["Process_A/2", "Process_B/1"],
    );
    assert.deepEqual(
      serviceKeys((await processA.listDefinitionVersions("Process_A")).versions),
      ["Process_A/1", "Process_A/2"],
    );
  });
});

test("serializes concurrent accepted calls into unique contiguous ordinals", async () => {
  await withRepository(async ({ repository }) => {
    const service = new DefinitionDeploymentService(
      new AcceptedCompiler("Process_Concurrent"),
      new MemoryArtifactStore(),
      repository,
    );

    const results = await Promise.all(
      Array.from({ length: 16 }, (_, index) =>
        deployText(service, `concurrent-${index}`)),
    );
    const versions = results
      .map(({ definition }) => definition?.version)
      .sort((left, right) => (left ?? 0) - (right ?? 0));

    assert.deepEqual(
      versions,
      Array.from({ length: 16 }, (_, index) => index + 1),
    );
  });
});

test("continues a process ordinal after reopening the SQLite file", async () => {
  await withRepository(async ({ databaseFile, repository }) => {
    const artifacts = new MemoryArtifactStore();
    const firstService = new DefinitionDeploymentService(
      new AcceptedCompiler("Process_Durable"),
      artifacts,
      repository,
    );
    assert.equal(
      (await deployText(firstService, "before-close")).definition?.version,
      1,
    );
    repository.close();

    const reopened = new SqliteDefinitionRepository(databaseFile);
    try {
      const reopenedService = new DefinitionDeploymentService(
        new AcceptedCompiler("Process_Durable"),
        artifacts,
        reopened,
      );
      assert.equal(
        (await deployText(reopenedService, "after-reopen")).definition?.version,
        2,
      );
    } finally {
      reopened.close();
    }
  });
});

test("a damaged stored file is named to the operator, and deploying the same file again repairs it for every version that has it", async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-damaged-file-"));
  try {
    await withRepository(async ({ repository }) => {
      const reported: unknown[] = [];
      const service = new DefinitionDeploymentService(
        new AcceptedCompiler("Order"), new FileArtifactStore(root), repository, undefined, undefined, undefined, (error) => { reported.push(error); });
      const source = (await deployText(service, "the model")).definition!.source;
      await writeFile(join(root, "sha256", source.sha256), "another model");

      const entry = { kind: DamagedEntryKind.DefinitionFile, processId: "Order", version: 1, sha256: source.sha256 };
      await assert.rejects(service.getDefinitionSource({ processId: "Order", version: 1 }), (error: unknown) => {
        assert.ok(error instanceof DefinitionArtifactIntegrityError && error instanceof DiagnosedFailure);
        assert.deepEqual([error.diagnosis, error.entry], [FailureDiagnosis.DefinitionFileDamaged, entry]);
        return true;
      });
      assert.equal(reported.length, 0);

      assert.equal((await deployText(service, "the model")).definition?.version, 2);
      assert.deepEqual(reported.map((error) => error instanceof DiagnosedFailure && [error.diagnosis, error.entry]), [
        [FailureDiagnosis.DefinitionFileRepaired, { kind: DamagedEntryKind.DefinitionFile, processId: "Order", sha256: source.sha256 }],
      ], "a file that changed by itself may have others beside it");
      for (const version of [1, 2]) assert.deepEqual(await service.getDefinitionSource({ processId: "Order", version }), encoder.encode("the model"));
      await deployText(service, "the model");
      assert.equal(reported.length, 1);
    });
  } finally {
    await rm(root, { recursive: true, force: true });
  }
});

test("aborts metadata insertion when artifact publication conflicts", async () => {
  await withRepository(async ({ repository }) => {
    const bytes = encoder.encode("conflicting-artifact");
    const artifacts = new MemoryArtifactStore();
    artifacts.putFailure = new ArtifactConflictError(sha256(bytes));
    const service = new DefinitionDeploymentService(
      new AcceptedCompiler("Process_Conflict"),
      artifacts,
      repository,
    );

    await assert.rejects(
      service.deploy({
        bytes,
        decisionFiles: [],
        sourceId: "conflict-source",
        semanticProfile: "test-profile",
        expectedSha256: undefined,
      }),
      (error: unknown) => error instanceof ArtifactConflictError,
    );
    assert.deepEqual(await service.listLatestDefinitions(), { definitions: [], unnamed: 0 });
  });
});

test("reports a typed integrity failure when indexed source bytes are missing", async () => {
  await withRepository(async ({ repository }) => {
    const artifacts = new MemoryArtifactStore();
    const service = new DefinitionDeploymentService(
      new AcceptedCompiler("Process_Missing"),
      artifacts,
      repository,
    );
    const deployed = await deployText(service, "will-go-missing");
    assert.ok(deployed.definition !== undefined);
    artifacts.content.delete(deployed.definition.source.sha256);

    await assert.rejects(
      service.getDefinitionSource({
        processId: "Process_Missing",
        version: 1,
      }),
      (error: unknown) => {
        assert.ok(error instanceof DefinitionArtifactIntegrityError);
        assert.deepEqual(error.definition, {
          processId: "Process_Missing",
          version: 1,
        });
        assert.equal(error.sourceSha256, deployed.definition?.source.sha256);
        return true;
      },
    );
  });
});

test("returns fresh metadata and source values from the read boundary", async () => {
  await withRepository(async ({ repository }) => {
    const artifacts = new MemoryArtifactStore();
    const service = new DefinitionDeploymentService(
      new AcceptedCompiler("Process_Defensive"),
      artifacts,
      repository,
    );
    const expectedBytes = encoder.encode("defensive-source");
    const deployed = await deployText(service, "defensive-source");
    assert.ok(deployed.definition !== undefined);

    const { definitions: firstList } = await service.listLatestDefinitions();
    assert.ok(firstList[0] !== undefined);
    Object.assign(firstList[0].source, { id: "mutated-return" });
    assert.equal(
      (await service.listLatestDefinitions()).definitions[0]?.source.id,
      "defensive-source",
    );

    const firstSource = await service.getDefinitionSource({
      processId: "Process_Defensive",
      version: 1,
    });
    assert.ok(firstSource !== null);
    firstSource.fill(0);
    assert.deepEqual(
      await service.getDefinitionSource({
        processId: "Process_Defensive",
        version: 1,
      }),
      expectedBytes,
    );
  });
});

test("answers a deployment with the engine's notices and stores none of them", async () => {
  await withRepository(async ({ repository }) => {
    const service = new DefinitionDeploymentService(
      new AcceptedCompiler("Process_Notice"),
      new MemoryArtifactStore(),
      repository,
    );
    const deployed = await deployText(service, "noticed");
    assert.equal(deployed.status, DefinitionDeploymentStatus.Deployed);
    if (deployed.status !== DefinitionDeploymentStatus.Deployed) return;
    assert.deepEqual(deployed.notices, [ignoredArrow]);
    assert.equal(Object.hasOwn(deployed.definition, "notices"), false);
    const stored = await repository.get({ processId: "Process_Notice", version: 1 });
    assert.ok(stored !== null);
    assert.equal(Object.hasOwn(stored, "notices"), false);
  });
});

async function deployText(
  service: DefinitionDeploymentService,
  text: string,
) {
  return await service.deploy({
    bytes: encoder.encode(text),
    decisionFiles: [],
    sourceId: text,
    semanticProfile: "test-profile",
    expectedSha256: undefined,
  });
}

function serviceKeys(
  definitions: Awaited<
    ReturnType<DefinitionDeploymentService["listLatestDefinitions"]>
  >["definitions"],
): string[] {
  return definitions
    .map(({ processId, version }) => `${processId}/${version}`);
}
