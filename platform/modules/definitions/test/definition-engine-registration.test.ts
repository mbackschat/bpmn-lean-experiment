import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";

import { ArtifactDigestError, ArtifactPutStatus } from "@bpmn-lean/platform-artifact-store";
import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import {
  DefinitionCompilationStatus,
  DefinitionRegistrationStatus,
  definitionRegistrationOtherVersionCode,
  unknownProfileCode,
} from "@bpmn-lean/platform-engine-gateway";
import type {
  DefinitionCompilationRequest,
  DefinitionCompilationResult,
  DefinitionCompiler,
  DefinitionVersionRegistrar,
  DefinitionVersionRegistrationRequest,
  DefinitionVersionRegistrationResult,
} from "@bpmn-lean/platform-engine-gateway";

import {
  DefinitionDeploymentService,
  DefinitionEngineRegistrationError,
  DefinitionRegistrationUndecidedError,
  DefinitionVersionPendingError,
  DefinitionsRecoveryFamily,
  GrowingPauses,
  encodeDefinitionsRecoveryCandidateKey,
  PostgresqlDefinitionsRecoveryStepKind,
  PostgresqlEngineRegistrationRecoveryStep,
  SqliteDefinitionRepository,
  announcingRegistrations,
} from "@bpmn-lean/platform-definitions";
import type { ExactArtifactStore } from "@bpmn-lean/platform-definitions";

import { registeringEngine } from "./support/engine-registration.ts";

const encoder = new TextEncoder();
/** A recovery that is to report nothing. */
const unreported = { reportFailure: (error: unknown): never => { throw error; } };

/** What the scripted engine does with the next registration of `processId/version`. */
type Answer = "register" | "refuse" | "unproducible" | "undecide" | "otherVersion" | "unknownProfile" | "busy" | "unavailable" | "silent";

/** A compiler that admits every source as the process its text names before `:`, and a scripted engine registrar. */
class ScriptedEngine implements DefinitionCompiler, DefinitionVersionRegistrar {
  /** Every registration the engine was asked for, as `processId/version`, including the unavailable ones. */
  readonly requests: string[] = [];
  readonly #answers = new Map<string, Answer[]>();
  readonly #silence = Promise.withResolvers<DefinitionVersionRegistrationResult>();

  answer(key: string, ...answers: Answer[]): void {
    this.#answers.set(key, answers);
  }

  /** Gives the answer every `silent` registration has waited for. */
  speak(result: DefinitionVersionRegistrationResult): void {
    this.#silence.resolve(result);
  }

  /** Fails every `silent` registration. */
  hangUp(): void {
    this.#silence.reject(new Error("the call ended without an answer"));
  }

  /** The versions of `processId` the engine was asked for, in the order it was; processes ask side by side. */
  asked(processId: string): readonly string[] {
    return this.requests.filter((key) => key.startsWith(`${processId}/`));
  }

  readonly registeredVersions = registeringEngine().registeredVersions;
  readonly recordedVersion = registeringEngine().recordedVersion;
  readonly readDefinitionNotices = registeringEngine().readDefinitionNotices;

  async compileDefinition(request: DefinitionCompilationRequest): Promise<DefinitionCompilationResult> {
    return {
      status: DefinitionCompilationStatus.Accepted,
      source: {
        kind: "bpmnSource",
        id: request.sourceId,
        sha256: createHash("sha256").update(request.bytes).digest("hex"),
        byteLength: request.bytes.byteLength,
        declaredEncoding: null,
        decodedAs: "UTF-8",
      },
      diagnostics: [],
      notices: [],
      historyDays: { kind: "none" },
      timerStartSchedule: null,
      userTasks: [],
      resources: [],
      definition: { sourceOverlay: null, processId: request.sourceId.split(":")[0]!, semanticProfile: request.semanticProfile },
      startCapabilities: { messageStarts: [], timerStarts: [] },
    };
  }

  async registerDefinitionVersion(request: DefinitionVersionRegistrationRequest): Promise<DefinitionVersionRegistrationResult> {
    const key = `${request.expectedProcessId}/${request.version}`;
    this.requests.push(key);
    assert.equal(new TextDecoder().decode(request.bytes), request.sourceId, "registers the version's retained bytes");
    switch (this.#answers.get(key)?.shift() ?? "register") {
      case "register":
        return { status: DefinitionRegistrationStatus.Registered, registered: { numbers: [], calls: [] } };
      case "refuse":
        return { status: DefinitionRegistrationStatus.Refused, failure: { code: "deployment.messageStartName", evidence: "refused" } };
      case "unproducible":
        return { status: DefinitionRegistrationStatus.Unproducible, failure: { code: "definitionCompilationRejected", evidence: "start.condition" } };
      case "undecide":
        return { status: DefinitionRegistrationStatus.Undecided, failure: { code: "source.tooLarge", evidence: "refused" } };
      case "otherVersion":
        return { status: DefinitionRegistrationStatus.Undecided, failure: { code: definitionRegistrationOtherVersionCode, evidence: "refused" } };
      case "unknownProfile":
        return { status: DefinitionRegistrationStatus.Undecided, failure: { code: unknownProfileCode, evidence: "refused" } };
      case "busy":
        return { status: DefinitionRegistrationStatus.NotTaken, code: "host.population.queueFull" };
      case "unavailable":
        throw new Error("engine unavailable");
      case "silent":
        return await this.#silence.promise;
    }
  }
}

class MemoryArtifacts implements ExactArtifactStore {
  readonly #content = new Map<string, Uint8Array>();

  async put(request: Readonly<{ sha256: string; bytes: Uint8Array }>) {
    this.#content.set(request.sha256, Uint8Array.from(request.bytes));
    return { status: ArtifactPutStatus.Stored };
  }

  async get(sha256: string): Promise<Uint8Array | null> {
    if (!/^[0-9a-f]{64}$/u.test(sha256)) throw new ArtifactDigestError(sha256);
    return this.#content.get(sha256) ?? null;
  }
}

/** Runs `run` over a service whose reconciliation waits no time; `waits` holds the waits it asked for, in milliseconds. */
async function withService(
  run: (service: DefinitionDeploymentService, engine: ScriptedEngine, waits: number[], damage: (sql: string) => void,
    repository: SqliteDefinitionRepository) => Promise<void>,
): Promise<void> {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-registration-"));
  const databaseFile = join(root, "definitions.sqlite");
  const repository = new SqliteDefinitionRepository(databaseFile);
  const damage = (sql: string): void => {
    const database = new DatabaseSync(databaseFile, { enableForeignKeyConstraints: false });
    try {
      database.exec(sql);
    } finally {
      database.close();
    }
  };
  const engine = new ScriptedEngine();
  const waits: number[] = [];
  const wait = async (delayMs: number): Promise<void> => { waits.push(delayMs); };
  try {
    await run(new DefinitionDeploymentService(engine, new MemoryArtifacts(), repository, null, wait), engine, waits, damage, repository);
  } finally {
    repository.close();
    await rm(root, { recursive: true, force: true });
  }
}

/** Deploys the source `<processId>:<label>`. */
async function deploy(service: DefinitionDeploymentService, processId: string, label: string) {
  const text = `${processId}:${label}`;
  return await service.deploy({ bytes: encoder.encode(text), decisionFiles: [], sourceId: text, semanticProfile: "test-profile", expectedSha256: undefined });
}

async function listedVersions(service: DefinitionDeploymentService, processId: string): Promise<number[]> {
  return (await service.listDefinitionVersions(processId)).versions.map(({ version }) => version);
}

test("a deploy first registers its process's earlier pending versions, in version order", async () => {
  await withService(async (service, engine) => {
    engine.answer("P/1", "unavailable");
    await assert.rejects(deploy(service, "P", "1"), /engine unavailable/u);
    // Allocated but pending: listed, and registered by the next deploy of the process before its own version.
    assert.deepEqual(await listedVersions(service, "P"), [1]);
    await deploy(service, "P", "2");
    assert.deepEqual(engine.requests, ["P/1", "P/1", "P/2"]);
    await service.reconcileAll(unreported);
    assert.deepEqual(engine.requests, ["P/1", "P/1", "P/2"]);
  });
});

test("an earlier version the engine cannot reach leaves the deployed version pending and unsent", async () => {
  await withService(async (service, engine) => {
    engine.answer("P/1", "unavailable", "unavailable");
    await assert.rejects(deploy(service, "P", "1"), /engine unavailable/u);
    await assert.rejects(deploy(service, "P", "2"), /engine unavailable/u);
    assert.deepEqual(engine.requests, ["P/1", "P/1"]);
    assert.deepEqual(await listedVersions(service, "P"), [1, 2]);
  });
});

test("a version the engine refuses is recorded, no longer listed, and never registered again", async () => {
  await withService(async (service, engine) => {
    engine.answer("P/1", "refuse");
    await assert.rejects(deploy(service, "P", "1"), (error: unknown) =>
      error instanceof DefinitionEngineRegistrationError && error.code === "deployment.messageStartName" &&
      error.definition.version === 1);
    assert.deepEqual(await listedVersions(service, "P"), []);
    assert.deepEqual(await service.listLatestDefinitions(), { definitions: [], unnamed: 0 });
    assert.equal((await service.getDefinitionMetadata({ processId: "P", version: 1 }))?.version, 1);
    await deploy(service, "P", "2");
    await service.reconcileAll(unreported);
    assert.deepEqual(engine.requests, ["P/1", "P/2"]);
    assert.deepEqual((await service.listLatestDefinitions()).definitions.map(({ version }) => version), [2]);
  });
});

const undecided = (diagnosis: string) => (error: unknown): boolean =>
  error instanceof DefinitionRegistrationUndecidedError && error instanceof DiagnosedFailure && error.diagnosis === diagnosis;

// The engine refused what this sending met and not the version, whose earlier sending may be registering meanwhile.
for (const [refuser, answer, diagnosis] of [["the engine for the moment", "undecide", FailureDiagnosis.EngineRegistrationUndecided],
  ["a population of another version", "otherVersion", FailureDiagnosis.EnginePopulationOtherVersion]] as const) {
  test(`a version refused by ${refuser} stays pending, is told to the operator as that, and registers once the reason is gone`, async () => {
    await withService(async (service, engine) => {
      const refused = undecided(diagnosis);
      const pending = (error: unknown): boolean => error instanceof DefinitionVersionPendingError && refused(error.cause);
      engine.answer("P/1", answer, answer, answer);
      await assert.rejects(deploy(service, "P", "1"), pending);
      await assert.rejects(deploy(service, "P", "2"), pending, "no later version registers before the pending one");
      assert.deepEqual(await listedVersions(service, "P"), [1, 2]);
      engine.requests.length = 0;
      const reported: unknown[] = [];
      await service.reconcileAll({ reportFailure: (error) => reported.push(error) });
      assert.deepEqual(engine.requests, ["P/1"]);
      assert.deepEqual(reported.map(refused), [true]);
      assert.deepEqual(await listedVersions(service, "P"), [1, 2]);
      engine.requests.length = 0;
      await service.reconcileAll(unreported);
      assert.deepEqual(engine.requests, ["P/1", "P/2"]);
    });
  });
}

test("rounds ask ever more rarely for a version that stays pending, and at once for one of another process", async () => {
  await withService(async (service, engine) => {
    engine.answer("P/1", "undecide", "undecide", "undecide", "undecide");
    await assert.rejects(deploy(service, "P", "1"), DefinitionVersionPendingError);
    engine.answer("Q/1", "undecide");
    let nowMs = 0;
    const pauses = new GrowingPauses(10_000, () => nowMs);
    const asked: (readonly string[])[] = [];
    for (nowMs = 0; nowMs <= 70_000; nowMs += 10_000) {
      if (nowMs === 40_000) await assert.rejects(deploy(service, "Q", "1"), DefinitionVersionPendingError);
      engine.requests.length = 0;
      await service.reconcileAll({ reportFailure: () => undefined, pauses });
      asked.push([...engine.requests]);
    }
    assert.deepEqual(asked, [["P/1"], ["P/1"], [], ["P/1"], ["Q/1"], [], [], ["P/1"]]);
  });
});

test("a version that came into use by a deployment leaves no pause behind for the next one of its process", async () => {
  await withService(async (service, engine) => {
    engine.answer("P/1", ...Array.from({ length: 5 }, () => "undecide" as const));
    await assert.rejects(deploy(service, "P", "1"), DefinitionVersionPendingError);
    let nowMs = 0;
    const pauses = new GrowingPauses(10_000, () => nowMs);
    const round = async () => {
      engine.requests.length = 0;
      await service.reconcileAll({ reportFailure: () => undefined, pauses });
      return [...engine.requests];
    };
    for (nowMs = 0; nowMs <= 70_000; nowMs += 10_000) await round();
    await deploy(service, "P", "2");
    assert.deepEqual(await round(), []);
    engine.answer("P/3", "undecide", "undecide", "undecide");
    await assert.rejects(deploy(service, "P", "3"), DefinitionVersionPendingError);
    assert.deepEqual(await round(), ["P/3"], "due at once, and not after the pause of a version that is long in use");
    nowMs += 10_000;
    assert.deepEqual(await round(), ["P/3"], "after the first pause, and not the longest");
  });
});

test("a deployment the engine is silent about says in time that its version is stored, and the answer is recorded when it comes", { timeout: 5_000 }, async () => {
  await withService(async (_service, engine, _waits, _damage, repository) => {
    const service = new DefinitionDeploymentService(engine, new MemoryArtifacts(), repository, null, undefined, null, undefined, 200);
    engine.answer("P/1", "silent");
    await assert.rejects(deploy(service, "P", "1"), DefinitionVersionPendingError);
    assert.deepEqual(engine.requests, ["P/1"]);
    engine.speak({ status: DefinitionRegistrationStatus.Registered, registered: { numbers: [], calls: [] } });
    while (await repository.engineRegistration({ processId: "P", version: 1 }) === null) await new Promise((resolve) => { setImmediate(resolve); });
  });
});

// Another engine may have registered it, its answer still on its way; a verdict would stand against that registration for good.
test("recovery leaves a version pending that the engine compiles no more, and the next deploy of its process ends it as refused", async () => {
  await withService(async (service, engine) => {
    engine.answer("P/1", "unavailable", "unproducible", "unproducible");
    await assert.rejects(deploy(service, "P", "1"), /engine unavailable/u);
    const reported: unknown[] = [];
    await service.reconcileAll({ reportFailure: (error) => reported.push(error) });
    assert.deepEqual(reported.map(undecided(FailureDiagnosis.EngineRegistrationUndecided)), [true]);
    assert.deepEqual(await listedVersions(service, "P"), [1]);
    await deploy(service, "P", "2");
    assert.deepEqual(await listedVersions(service, "P"), [2]);
    engine.requests.length = 0;
    await service.reconcileAll(unreported);
    assert.deepEqual(engine.requests, []);
  });
});

test("a deployed version of which the engine makes no program it can register is recorded as refused at once", async () => {
  await withService(async (service, engine) => {
    engine.answer("P/1", "unproducible");
    await assert.rejects(deploy(service, "P", "1"), (error: unknown) =>
      error instanceof DefinitionEngineRegistrationError && error.code === "definitionCompilationRejected");
    assert.deepEqual(await listedVersions(service, "P"), []);
  });
});

test("recovery asks once for a version the engine leaves undecided, though it waits for another the engine had no room for", async () => {
  await withService(async (service, engine) => {
    engine.answer("P/1", "undecide", "undecide");
    engine.answer("Q/1", "unavailable", "busy", "busy");
    await assert.rejects(deploy(service, "P", "1"), (error: unknown) => error instanceof DefinitionVersionPendingError && error.cause instanceof DefinitionRegistrationUndecidedError);
    await assert.rejects(deploy(service, "Q", "1"), /engine unavailable/u);
    engine.requests.length = 0;
    const reported: unknown[] = [];
    await service.reconcileAll({ reportFailure: (error) => reported.push(error) });
    assert.deepEqual(engine.requests, ["P/1", "Q/1", "Q/1", "Q/1"]);
    assert.equal(reported.length, 1);
  });
});

test("recovery registers every pending version, each process's in version order", async () => {
  await withService(async (service, engine) => {
    engine.answer("A/1", "unavailable", "unavailable");
    engine.answer("B/1", "unavailable");
    await assert.rejects(deploy(service, "A", "1"), /engine unavailable/u);
    await assert.rejects(deploy(service, "A", "2"), /engine unavailable/u);
    await assert.rejects(deploy(service, "B", "1"), /engine unavailable/u);
    engine.requests.length = 0;
    await service.reconcileAll(unreported);
    assert.deepEqual([engine.asked("A"), engine.asked("B")], [["A/1", "A/2"], ["B/1"]]);
    engine.requests.length = 0;
    await service.reconcileAll(unreported);
    assert.deepEqual(engine.requests, []);
  });
});

/** Leaves `P/1`, `P/2`, `P/3` and `Q/1` stored, and none of them answered by the engine. */
async function pendingVersions(service: DefinitionDeploymentService, engine: ScriptedEngine): Promise<void> {
  engine.answer("P/1", "unavailable", "unavailable", "unavailable");
  for (const text of ["1", "2", "3"]) await assert.rejects(deploy(service, "P", text), /engine unavailable/u);
  engine.answer("Q/1", "unavailable", "busy");
  await assert.rejects(deploy(service, "Q", "1"), /engine unavailable/u);
  engine.requests.length = 0;
}

for (const [damaged, sql] of [
  ["row", "UPDATE definition_versions SET start_capabilities_json = '{}' WHERE process_id = 'P' AND version = 2"],
  ["source identity", "UPDATE definition_versions SET source_id = '' WHERE process_id = 'P' AND version = 2"],
  ["profile identity", "UPDATE definition_versions SET semantic_profile = '' WHERE process_id = 'P' AND version = 2"],
  // SQLite's text answers a replacement character for such a byte, which would name another source or profile.
  ["source identity's encoding", "UPDATE definition_versions SET source_id = CAST(X'50FF' AS TEXT) WHERE process_id = 'P' AND version = 2"],
  ["profile identity's encoding", "UPDATE definition_versions SET semantic_profile = CAST(X'50FF' AS TEXT) WHERE process_id = 'P' AND version = 2"],
  // SQLite's `length` and `GLOB` end at the null character, so the table's own checks take it.
  ["source digest", "UPDATE definition_versions SET source_sha256 = source_sha256 || char(0) || 'x' WHERE process_id = 'P' AND version = 2"],
  ["source length", "UPDATE definition_versions SET source_byte_length = 9007199254740992 WHERE process_id = 'P' AND version = 2"],
  ["retained source", `UPDATE definition_versions SET source_sha256 = '${"0".repeat(64)}' WHERE process_id = 'P' AND version = 2`],
] as const) {
  test(`recovery reports a version whose ${damaged} cannot be read once, registers no later one of its process and every other process`, async () => {
    await withService(async (service, engine, waits, damage) => {
      await pendingVersions(service, engine);
      damage(sql);
      const reported: unknown[] = [];
      await service.reconcileAll({ reportFailure: (error) => reported.push(error) });
      assert.deepEqual(engine.requests, ["P/1", "Q/1", "Q/1"]);
      assert.deepEqual([reported.length, waits.length], [1, 1]);
      await assert.rejects(deploy(service, "P", "4"));
      assert.deepEqual(engine.requests, ["P/1", "Q/1", "Q/1"], "nor does a deploy register past it");
    });
  });
}

// Such a number does not tell which version it was, so any other of its process might be a later one.
for (const place of [1, 2, 3]) {
  test(`recovery reports once that pending version ${String(place)} has a number no version can have, registers none of its process and every other process`, async () => {
    await withService(async (service, engine, waits, damage) => {
      await pendingVersions(service, engine);
      damage(`UPDATE definition_versions SET version = 9007199254740993 WHERE process_id = 'P' AND version = ${String(place)}`);
      const reported: unknown[] = [];
      await service.reconcileAll({ reportFailure: (error) => reported.push(error) });
      assert.deepEqual(engine.requests, ["Q/1", "Q/1"]);
      assert.deepEqual([reported.length, waits.length], [1, 1]);
      await assert.rejects(deploy(service, "P", "4"));
      assert.deepEqual(engine.requests, ["Q/1", "Q/1"], "nor does a deploy register one");
    });
  });
}

test("a version whose profile the deployment's catalog does not hold is told as that, stays pending and holds up its process alone", async () => {
  await withService(async (service, engine) => {
    await pendingVersions(service, engine);
    engine.answer("P/1", "unknownProfile");
    const reported: unknown[] = [];
    await service.reconcileAll({ reportFailure: (error) => reported.push(error) });
    assert.deepEqual(engine.requests, ["P/1", "Q/1", "Q/1"]);
    assert.deepEqual(reported.map(undecided(FailureDiagnosis.EngineProfileUnknown)), [true]);
    assert.deepEqual(await listedVersions(service, "P"), [1, 2, 3]);
  });
});

// Whose version it is nobody can tell, and one registered past it could not be put back behind it.
test("recovery registers nothing while a pending version does not tell its process, and reports it once", async () => {
  await withService(async (service, engine, waits, damage) => {
    await pendingVersions(service, engine);
    damage("UPDATE definition_versions SET process_id = CAST(X'50FF' AS TEXT) WHERE process_id = 'P' AND version = 2");
    const reported: unknown[] = [];
    await service.reconcileAll({ reportFailure: (error) => reported.push(error) });
    assert.deepEqual([engine.requests, reported.length, waits], [[], 1, []]);
  });
});

test("the shared worker registers no version past one it cannot read, whose process may be another's", async () => {
  const bytes = encoder.encode("P:1");
  const row = (processId: Uint8Array, version: number, capabilities = '{"messageStarts":[],"timerStarts":[]}') => ({
    process_id: processId, version: String(version), source_kind: "bpmnSource", source_id: Buffer.from("P:1"),
    source_sha256: createHash("sha256").update(bytes).digest("hex"), source_byte_length: String(bytes.byteLength),
    source_declared_encoding: null, source_decoded_as: "UTF-8", source_overlay_id: null, source_overlay_sha256: null,
    semantic_profile: Buffer.from("profile"), start_capabilities_json: capabilities, human_task_catalog_json: null,
  });
  const P = Buffer.from("P");
  const recover = async (rows: ReadonlyArray<ReturnType<typeof row>>): Promise<Readonly<{ requests: string[]; kind: string }>> => {
    const engine = new ScriptedEngine();
    const artifacts = new MemoryArtifacts();
    await artifacts.put({ sha256: rows[0]!.source_sha256, bytes });
    const runtime = { query: async ({ text, values }: Readonly<{ text: string; values?: readonly unknown[] }>) => {
      if (text.includes("definition_decision_files")) return { rowCount: 0, rows: [] };
      const [processId, version] = values ?? [];
      const found = text.includes("NOT EXISTS")
        ? rows.filter((each) => processId == null || Buffer.from(processId as Uint8Array).equals(each.process_id))
        : rows.filter((each) => Buffer.from(processId as Uint8Array).equals(each.process_id) && String(version) === each.version);
      return { rowCount: found.length, rows: found };
    } };
    const step = new PostgresqlEngineRegistrationRecoveryStep({ runtime: runtime as never, artifacts, registrar: engine });
    const key = encodeDefinitionsRecoveryCandidateKey({ family: DefinitionsRecoveryFamily.EngineRegistration, processId: "P" });
    // The recovery loop takes a rejection as a retry.
    const kind = await step.prepare(key).then((result) => result.kind, () => "rejected");
    return { requests: engine.requests, kind };
  };
  assert.deepEqual(await recover([row(P, 1), row(P, 2)]), { requests: ["P/1", "P/2"], kind: PostgresqlDefinitionsRecoveryStepKind.Complete });
  assert.deepEqual(await recover([row(P, 1), row(P, 2, "{}"), row(P, 3)]), { requests: ["P/1"], kind: PostgresqlDefinitionsRecoveryStepKind.Complete }, "the answer before it is recorded");
  assert.deepEqual(await recover([row(P, 2, "{}"), row(P, 3)]), { requests: [], kind: "rejected" });
  assert.deepEqual(await recover([row(P, 1), { ...row(P, 2), source_id: Buffer.from("") }, row(P, 3)]), { requests: ["P/1"], kind: PostgresqlDefinitionsRecoveryStepKind.Complete });
  const wide = { ...row(P, 2), version: "9007199254740993" };
  assert.deepEqual(await recover([row(P, 1), wide]), { requests: [], kind: "rejected" });
  assert.deepEqual(await recover([{ ...wide, process_id: Buffer.from("O") }, row(P, 1)]),
    { requests: ["P/1"], kind: PostgresqlDefinitionsRecoveryStepKind.Complete }, "another process's");
  assert.deepEqual(await recover([row(P, 1), row(Buffer.from([0x50, 0xff]), 2), row(P, 3)]), { requests: [], kind: "rejected" });
});

test("a deploy given its number beside a pending version of no usable one registers neither its own nor an earlier one", async () => {
  await withService(async (service, engine, _waits, damage, repository) => {
    await pendingVersions(service, engine);
    // The shared platform counts versions in a table of its own, so there the damage does not keep a deploy from its number.
    const allocate = repository.allocateNext.bind(repository);
    repository.allocateNext = async (...given) => {
      const allocated = await allocate(...given);
      damage("UPDATE definition_versions SET version = 9007199254740993 WHERE process_id = 'P' AND version = 2");
      return allocated;
    };
    await assert.rejects(deploy(service, "P", "4"), /a number no version can have/u);
    assert.deepEqual(engine.requests, []);
  });
});

test("recovery asks again for a version the engine did not answer, registers no later one before it and holds up no other process", async () => {
  await withService(async (service, engine, waits) => {
    engine.answer("P/1", "unavailable", "unavailable", "unavailable");
    await assert.rejects(deploy(service, "P", "1"), /engine unavailable/u);
    await assert.rejects(deploy(service, "P", "2"), /engine unavailable/u);
    engine.answer("Q/1", "unavailable");
    await assert.rejects(deploy(service, "Q", "1"), /engine unavailable/u);
    engine.requests.length = 0;
    await service.reconcileAll(unreported);
    assert.deepEqual([engine.asked("P"), engine.asked("Q")], [["P/1", "P/1", "P/2"], ["Q/1"]]);
    assert.equal(waits.length, 1);
  });
});

test("recovery ends with the versions pending when the engine never answers, tells so once, and the next one registers them", async () => {
  await withService(async (service, engine) => {
    engine.answer("P/1", ...Array.from({ length: 7 }, () => "unavailable" as const));
    await assert.rejects(deploy(service, "P", "1"), /engine unavailable/u);
    engine.requests.length = 0;
    const reports: unknown[] = [];
    await service.reconcileAll({ reportFailure: (error) => reports.push(error) });
    assert.deepEqual(engine.requests, Array.from({ length: 6 }, () => "P/1"));
    assert.deepEqual(reports.map(diagnosisAndCause), [[FailureDiagnosis.EngineRegistrationUnanswered, "engine unavailable"]]);
    assert.deepEqual(await listedVersions(service, "P"), [1], "an undecided version is not a refused one");
    engine.answer("P/1", "refuse");
    await service.reconcileAll(unreported);
    assert.deepEqual(await listedVersions(service, "P"), [], "a definite refusal is still recorded");
  });
});

test("recovery does not wait for a silent engine, and records an answer that comes later", { timeout: 5_000 }, async () => {
  await withService(async (service, engine) => {
    engine.answer("P/1", "unavailable", "silent");
    await assert.rejects(deploy(service, "P", "1"), /engine unavailable/u);
    const reports: unknown[] = [];
    await service.reconcileAll({ reportFailure: (error) => reports.push(error), answerWaitMs: 10 });
    assert.deepEqual(reports.map(diagnosisAndCause), [[FailureDiagnosis.EngineRegistrationUnanswered, undefined]]);
    engine.speak({ status: DefinitionRegistrationStatus.Registered, registered: { numbers: [], calls: [] } });
    await new Promise((resolve) => { setImmediate(resolve); });
    engine.requests.length = 0;
    await service.reconcileAll(unreported);
    assert.deepEqual(engine.requests, []);
  });
});

/** Reconciles `P/1`, on which the engine is silent, with `P/2` and `Q/1`; answers what was reported, also later. */
async function recoverPastSilence(service: DefinitionDeploymentService, engine: ScriptedEngine, ...later: Answer[]): Promise<unknown[]> {
  engine.answer("P/1", "unavailable", "unavailable", "silent", ...later);
  for (const text of ["1", "2"]) await assert.rejects(deploy(service, "P", text), /engine unavailable/u);
  engine.answer("Q/1", "unavailable");
  await assert.rejects(deploy(service, "Q", "1"), /engine unavailable/u);
  engine.requests.length = 0;
  const reports: unknown[] = [];
  await service.reconcileAll({ reportFailure: (error) => reports.push(error), answerWaitMs: 10 });
  assert.deepEqual([engine.asked("P"), engine.asked("Q")], [["P/1"], ["Q/1"]], "only P waits for P/1");
  assert.deepEqual(reports.map(diagnosisAndCause), [[FailureDiagnosis.EngineRegistrationUnanswered, undefined]]);
  return reports;
}

/** Lets everything the running reconciliation does without a wait of its own come to pass. */
async function settle(): Promise<void> {
  for (let turn = 0; turn < 20; turn += 1) await new Promise((resolve) => { setImmediate(resolve); });
}

test("recovery registers another process beside a silent registration, and the later version once the answer came", { timeout: 5_000 }, async () => {
  await withService(async (service, engine) => {
    const reports = await recoverPastSilence(service, engine);
    engine.speak({ status: DefinitionRegistrationStatus.Registered, registered: { numbers: [], calls: [] } });
    await settle();
    assert.deepEqual([engine.asked("P"), reports.length], [["P/1", "P/2"], 1]);
    engine.requests.length = 0;
    await service.reconcileAll(unreported);
    assert.deepEqual(engine.requests, []);
  });
});

for (const [ending, answer] of [["fails", "unavailable"], ["finds the engine full", "busy"], ["meets a population of another version", "otherVersion"]] as const) {
  test(`a version told as unanswered is not told again when its registration later ${ending}`, { timeout: 5_000 }, async () => {
    await withService(async (service, engine) => {
      const reports = await recoverPastSilence(service, engine, ...Array.from({ length: 5 }, () => answer));
      engine.hangUp();
      await settle();
      assert.equal(reports.length, 1);
      assert.equal(engine.asked("P").at(-1), "P/1", "P/2 stays behind it");
      assert.deepEqual(await listedVersions(service, "P"), [1, 2]);
    });
  });
}

test("recovery asks for four processes at once, and for the next as soon as one of them has its answer", { timeout: 5_000 }, async () => {
  await withService(async (service, engine) => {
    const processes = ["A", "B", "C", "D", "E", "F"];
    for (const processId of processes) {
      engine.answer(`${processId}/1`, "unavailable", ...(processId < "E" ? ["silent" as const] : []));
      await assert.rejects(deploy(service, processId, "1"), /engine unavailable/u);
    }
    engine.requests.length = 0;
    await service.reconcileAll({ reportFailure: () => undefined, answerWaitMs: 10 });
    assert.deepEqual(engine.requests, ["A/1", "B/1", "C/1", "D/1"]);
    engine.speak({ status: DefinitionRegistrationStatus.Registered, registered: { numbers: [], calls: [] } });
    await settle();
    assert.deepEqual(engine.requests, processes.map((processId) => `${processId}/1`));
  });
});

function diagnosisAndCause(error: unknown): readonly unknown[] {
  assert.ok(error instanceof DiagnosedFailure);
  return [error.diagnosis, error.cause instanceof Error ? error.cause.message : error.cause];
}

test("recovery asks again, after a wait, for a version the engine had no room for, and holds up no other process", async () => {
  await withService(async (service, engine, waits) => {
    engine.answer("P/1", "unavailable", "unavailable", "busy", "busy");
    await assert.rejects(deploy(service, "P", "1"), /engine unavailable/u);
    await assert.rejects(deploy(service, "P", "2"), /engine unavailable/u);
    engine.answer("Q/1", "unavailable");
    await assert.rejects(deploy(service, "Q", "1"), /engine unavailable/u);
    engine.requests.length = 0;
    await service.reconcileAll(unreported);
    assert.deepEqual(engine.asked("P"), ["P/1", "P/1", "P/1", "P/2"], "no later version of P registers before P/1");
    assert.deepEqual(engine.asked("Q"), ["Q/1"]);
    assert.equal(waits.length, 2);
  });
});

test("recovery ends with the versions pending when the engine stays full, and the next one registers them", async () => {
  await withService(async (service, engine, waits) => {
    engine.answer("P/1", ...Array.from({ length: 7 }, () => "busy" as const));
    await assert.rejects(deploy(service, "P", "1"), /host\.population\.queueFull/u);
    engine.requests.length = 0;
    await service.reconcileAll(unreported);
    assert.deepEqual(engine.requests, Array.from({ length: 6 }, () => "P/1"));
    assert.ok(waits.reduce((sum, delayMs) => sum + delayMs, 0) <= 10_000, "a server's start waits a bounded time");
    assert.deepEqual(await listedVersions(service, "P"), [1]);
    engine.requests.length = 0;
    await service.reconcileAll(unreported);
    assert.deepEqual(engine.requests, ["P/1"]);
  });
});

test("a version the engine took is announced before it is recorded, on a deployment and on its recovery, and a refused one is not", async () => {
  const directory = await mkdtemp(join(tmpdir(), "bpmn-lean-announced-registration-"));
  const repository = new SqliteDefinitionRepository(join(directory, "definitions.sqlite"));
  try {
    const engine = new ScriptedEngine();
    const recordedBefore: boolean[] = [];
    const service = new DefinitionDeploymentService(
      announcingRegistrations(engine, async () => { recordedBefore.push(await repository.hasRegisteredVersion()); }), new MemoryArtifacts(), repository);
    const deploy = (sourceId: string) => service.deploy({ bytes: encoder.encode(sourceId), decisionFiles: [], sourceId, semanticProfile: "profile", expectedSha256: undefined });
    engine.answer("A/1", "refuse");
    await assert.rejects(deploy("A:1"), DefinitionEngineRegistrationError);
    assert.deepEqual(recordedBefore, []);
    engine.answer("A/2", "unavailable");
    await assert.rejects(deploy("A:2"));
    assert.deepEqual(recordedBefore, []);
    await service.reconcileAll(unreported);
    assert.deepEqual(recordedBefore, [false]);
    await deploy("A:3");
    assert.deepEqual(recordedBefore, [false, true]);
  } finally {
    repository.close();
    await rm(directory, { recursive: true, force: true });
  }
});

test("the engine learns of which version the notices are asked, so that it can tell whether it holds that one otherwise", async (context) => {
  const directory = await mkdtemp(join(tmpdir(), "bpmn-lean-announced-notices-"));
  const repository = new SqliteDefinitionRepository(join(directory, "definitions.sqlite"));
  try {
    const engine = new ScriptedEngine();
    const asked: (number | undefined)[] = [];
    context.mock.method(engine, "readDefinitionNotices", async (_request: DefinitionCompilationRequest, version?: number) => {
      asked.push(version);
      return { notices: [], userTasks: [], historyDays: { kind: "none" as const }, declared: ["A"], messageNames: [], ...version === undefined ? {} : { isRegisteredOtherwise: true as const } };
    });
    const service = new DefinitionDeploymentService(announcingRegistrations(engine, async () => {}), new MemoryArtifacts(), repository);
    await service.deploy({ bytes: encoder.encode("A:1"), decisionFiles: [], sourceId: "A:1", semanticProfile: "profile", expectedSha256: undefined });
    const told = await service.getNotices({ processId: "A", version: 1 });
    assert.deepEqual([asked, told?.isRegisteredOtherwise], [[1], true]);
  } finally {
    repository.close();
    await rm(directory, { recursive: true, force: true });
  }
});
