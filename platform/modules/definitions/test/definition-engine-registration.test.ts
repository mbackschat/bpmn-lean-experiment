import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";

import { ArtifactPutStatus } from "@bpmn-lean/platform-artifact-store";
import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import {
  DefinitionCompilationStatus,
  DefinitionRegistrationStatus,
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
  SqliteDefinitionRepository,
} from "@bpmn-lean/platform-definitions";
import type { ExactArtifactStore } from "@bpmn-lean/platform-definitions";

const encoder = new TextEncoder();
/** A recovery that is to report nothing. */
const unreported = { reportFailure: (error: unknown): never => { throw error; } };

/** What the scripted engine does with the next registration of `processId/version`. */
type Answer = "register" | "refuse" | "unproducible" | "undecide" | "busy" | "unavailable";

/** A compiler that admits every source as the process its text names before `:`, and a scripted engine registrar. */
class ScriptedEngine implements DefinitionCompiler, DefinitionVersionRegistrar {
  /** Every registration the engine was asked for, as `processId/version`, including the unavailable ones. */
  readonly requests: string[] = [];
  readonly #answers = new Map<string, Answer[]>();

  answer(key: string, ...answers: Answer[]): void {
    this.#answers.set(key, answers);
  }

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
        return { status: DefinitionRegistrationStatus.Registered };
      case "refuse":
        return { status: DefinitionRegistrationStatus.Refused, failure: { code: "deployment.messageStartName", evidence: "refused" } };
      case "unproducible":
        return { status: DefinitionRegistrationStatus.Unproducible, failure: { code: "definitionCompilationRejected", evidence: "start.condition" } };
      case "undecide":
        return { status: DefinitionRegistrationStatus.Undecided, failure: { code: "host.population.configurationConflict", evidence: "refused" } };
      case "busy":
        return { status: DefinitionRegistrationStatus.NotTaken, code: "host.population.queueFull" };
      case "unavailable":
        throw new Error("engine unavailable");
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
    return this.#content.get(sha256) ?? null;
  }
}

/** Runs `run` over a service whose reconciliation waits no time; `waits` holds the waits it asked for, in milliseconds. */
async function withService(
  run: (service: DefinitionDeploymentService, engine: ScriptedEngine, waits: number[]) => Promise<void>,
): Promise<void> {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-registration-"));
  const repository = new SqliteDefinitionRepository(join(root, "definitions.sqlite"));
  const engine = new ScriptedEngine();
  const waits: number[] = [];
  const wait = async (delayMs: number): Promise<void> => { waits.push(delayMs); };
  try {
    await run(new DefinitionDeploymentService(engine, new MemoryArtifacts(), repository, null, wait), engine, waits);
  } finally {
    repository.close();
    await rm(root, { recursive: true, force: true });
  }
}

/** Deploys the source `<processId>:<label>`. */
async function deploy(service: DefinitionDeploymentService, processId: string, label: string) {
  const text = `${processId}:${label}`;
  return await service.deploy({ bytes: encoder.encode(text), sourceId: text, semanticProfile: "test-profile", expectedSha256: undefined });
}

async function listedVersions(service: DefinitionDeploymentService, processId: string): Promise<number[]> {
  return (await service.listDefinitionVersions(processId)).map(({ version }) => version);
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
    assert.deepEqual(await service.listLatestDefinitions(), []);
    assert.equal((await service.getDefinitionMetadata({ processId: "P", version: 1 }))?.version, 1);
    await deploy(service, "P", "2");
    await service.reconcileAll(unreported);
    assert.deepEqual(engine.requests, ["P/1", "P/2"]);
    assert.deepEqual((await service.listLatestDefinitions()).map(({ version }) => version), [2]);
  });
});

const undecided = (diagnosis: string) => (error: unknown): boolean =>
  error instanceof DefinitionRegistrationUndecidedError && error instanceof DiagnosedFailure && error.diagnosis === diagnosis;

// The engine refused what this sending named and not the version, whose earlier sending may be registering meanwhile.
test("a version whose registration a setting refuses stays pending, is told to the operator, and registers once the setting is right", async () => {
  await withService(async (service, engine) => {
    const settings = undecided(FailureDiagnosis.EngineSettings);
    engine.answer("P/1", "undecide", "undecide", "undecide");
    await assert.rejects(deploy(service, "P", "1"), settings);
    await assert.rejects(deploy(service, "P", "2"), settings, "no later version registers before the pending one");
    assert.deepEqual(await listedVersions(service, "P"), [1, 2]);
    engine.requests.length = 0;
    const reported: unknown[] = [];
    await service.reconcileAll({ reportFailure: (error) => reported.push(error) });
    assert.deepEqual(engine.requests, ["P/1"]);
    assert.deepEqual(reported.map(settings), [true]);
    assert.deepEqual(await listedVersions(service, "P"), [1, 2]);
    engine.requests.length = 0;
    await service.reconcileAll(unreported);
    assert.deepEqual(engine.requests, ["P/1", "P/2"]);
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

test("recovery asks once for a version a setting refuses, though it waits for another the engine had no room for", async () => {
  await withService(async (service, engine) => {
    engine.answer("P/1", "undecide", "undecide");
    engine.answer("Q/1", "unavailable", "busy", "busy");
    await assert.rejects(deploy(service, "P", "1"), DefinitionRegistrationUndecidedError);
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
    assert.deepEqual(engine.requests, ["A/1", "A/2", "B/1"]);
    await service.reconcileAll(unreported);
    assert.deepEqual(engine.requests, ["A/1", "A/2", "B/1"]);
  });
});

test("recovery stops at a version the engine cannot reach, so no later version registers before it", async () => {
  await withService(async (service, engine) => {
    engine.answer("P/1", "unavailable", "unavailable", "unavailable");
    await assert.rejects(deploy(service, "P", "1"), /engine unavailable/u);
    await assert.rejects(deploy(service, "P", "2"), /engine unavailable/u);
    engine.requests.length = 0;
    await assert.rejects(service.reconcileAll(unreported), /engine unavailable/u);
    assert.deepEqual(engine.requests, ["P/1"]);
    await service.reconcileAll(unreported);
    assert.deepEqual(engine.requests, ["P/1", "P/1", "P/2"]);
  });
});

test("recovery asks again, after a wait, for a version the engine had no room for, and holds up no other process", async () => {
  await withService(async (service, engine, waits) => {
    engine.answer("P/1", "unavailable", "unavailable", "busy", "busy");
    await assert.rejects(deploy(service, "P", "1"), /engine unavailable/u);
    await assert.rejects(deploy(service, "P", "2"), /engine unavailable/u);
    engine.answer("Q/1", "unavailable");
    await assert.rejects(deploy(service, "Q", "1"), /engine unavailable/u);
    engine.requests.length = 0;
    await service.reconcileAll(unreported);
    assert.deepEqual(engine.requests, ["P/1", "Q/1", "P/1", "P/1", "P/2"], "no later version of P registers before P/1");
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
