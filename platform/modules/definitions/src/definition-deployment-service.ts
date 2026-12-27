import { createHash } from "node:crypto";
import { setTimeout as sleep } from "node:timers/promises";

import { DefinitionCompilationStatus } from "@bpmn-lean/platform-engine-gateway";
import type {
  DefinitionCompiler,
  DefinitionVersionRegistrar,
} from "@bpmn-lean/platform-engine-gateway";
import type {
  HumanTaskCatalogProjectionBinding,
  HumanTaskCatalogProjectionResult,
} from "@bpmn-lean/platform-bpmn-definition-projection";
import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import type { HumanTaskCatalogV1 } from "@bpmn-lean/platform-contracts";
import { recoverAtStart } from "@bpmn-lean/platform-recovery-runtime";
import type { StartRecoveryOptions } from "@bpmn-lean/platform-recovery-runtime";

import {
  DefinitionArtifactIntegrityError,
  DefinitionDeploymentStatus,
  DefinitionEngineRegistrationError,
  DefinitionRegistrationNotTakenError,
  DefinitionRegistrationUndecidedError,
  DefinitionDeploymentIntegrityError,
} from "./contracts.js";
import type {
  DefinitionDeploymentRequest,
  DefinitionDeploymentResult,
  DefinitionDiagnostic,
  DefinitionEngineRegistration,
  DefinitionEngineRegistrationRepository,
  DefinitionMetadata,
  DefinitionNotice,
  DefinitionReference,
  DefinitionRepository,
  ExactArtifactStore,
  PendingDefinitionReference,
} from "./contracts.js";
import {
  cloneDefinitionMetadata,
  cloneDefinitionSource,
  cloneSourceOverlayIdentity,
  equalSourceOverlayIdentity,
} from "./definition-values.js";
import { cloneDefinitionStartCapabilities } from "./definition-capabilities.js";
import { readRetainedDefinitionArtifacts } from "./definition-artifacts.js";
import { UnproducibleVersion, readPendingVersion, registerRetainedDefinitionVersion } from "./definition-engine-registration.js";

// guard-exception(7): PLAN P1: the platform selects the human-work catalog by profile identity until the catalog property lands
const structuredHumanWorkProfile = "bpmn-2.0.2";

/**
 * How long reconciliation waits before each further round over the versions the engine had no room for or did not answer,
 * so that a full population queue can drain meanwhile; 7.75 s in all, since the local server's start waits for it.
 */
const registrationRetryDelaysMs = [250, 500, 1_000, 2_000, 4_000] as const;

type HumanTaskCatalogProjector = Readonly<{
  project(
    sourceXml: string,
    binding: HumanTaskCatalogProjectionBinding,
  ): HumanTaskCatalogProjectionResult | Promise<HumanTaskCatalogProjectionResult>;
}>;

/** `unanswered` holds the failures of the registrations the engine gave no answer to or whose answer was not stored. */
type RegistrationRound = Readonly<{ complete: boolean; unanswered: readonly unknown[] }>;

/**
 * Admission and accepted-only persistence for one exact BPMN definition source, then its registration with the engine,
 * which every start of the version and publication to it needs.
 *
 * The engine orders a process's deployments by registration, not by the version a deployment's identity names: a later
 * registration supersedes the earlier ones and numbers the key's next version (`Kernel.Population.deploy`). So the
 * versions of one process register in version order: a deploy first registers every earlier pending version, and a
 * transport failure, an engine with no room for the registration or a refusal that decides nothing about the version
 * stops the process's registrations, leaving that version and every later one pending.
 */
export class DefinitionDeploymentService {
  readonly #compiler: DefinitionCompiler & DefinitionVersionRegistrar;
  readonly #artifacts: ExactArtifactStore;
  readonly #repository: DefinitionRepository & DefinitionEngineRegistrationRepository;
  readonly #catalogProjector: HumanTaskCatalogProjector | null;
  readonly #wait: (delayMs: number) => Promise<void>;

  constructor(
    compiler: DefinitionCompiler & DefinitionVersionRegistrar,
    artifacts: ExactArtifactStore,
    repository: DefinitionRepository & DefinitionEngineRegistrationRepository,
    catalogProjector: HumanTaskCatalogProjector | null = null,
    wait: (delayMs: number) => Promise<void> = async (delayMs) => { await sleep(delayMs); },
  ) {
    this.#compiler = compiler;
    this.#artifacts = artifacts;
    this.#repository = repository;
    this.#catalogProjector = catalogProjector;
    this.#wait = wait;
  }

  async deploy(
    request: DefinitionDeploymentRequest,
  ): Promise<DefinitionDeploymentResult> {
    const sourceBytes = Uint8Array.from(request.bytes);
    const sourceId = request.sourceId;
    const semanticProfile = request.semanticProfile;
    const expectedSha256 = request.expectedSha256;
    const sourceOverlay = request.sourceOverlay === undefined || request.sourceOverlay === null
      ? null
      : { id: request.sourceOverlay.id, sha256: request.sourceOverlay.sha256, bytes: Uint8Array.from(request.sourceOverlay.bytes) };
    const capturedSourceSha256 = createHash("sha256").update(sourceBytes).digest("hex");
    const compilation = await this.#compiler.compileDefinition({
      bytes: Uint8Array.from(sourceBytes),
      sourceId,
      semanticProfile,
      expectedSha256,
      sourceOverlay: sourceOverlay === null ? null : { ...sourceOverlay, bytes: Uint8Array.from(sourceOverlay.bytes) },
    });

    switch (compilation.status) {
      case DefinitionCompilationStatus.Accepted: {
        if (compilation.source.id !== sourceId || compilation.source.sha256 !== capturedSourceSha256 ||
          compilation.source.byteLength !== sourceBytes.byteLength || compilation.definition.semanticProfile !== semanticProfile ||
          !equalSourceOverlayIdentity(compilation.definition.sourceOverlay, sourceOverlay)) {
          throw new DefinitionDeploymentIntegrityError();
        }
        const source = cloneDefinitionSource(compilation.source);
        const processId = compilation.definition.processId;
        const acceptedSemanticProfile = compilation.definition.semanticProfile;
        const startCapabilities = cloneDefinitionStartCapabilities(
          compilation.startCapabilities,
        );
        const catalog = await this.#projectHumanTaskCatalog(
          sourceBytes,
          processId,
          acceptedSemanticProfile,
          source.sha256,
        );
        if (catalog.kind === "rejected") {
          return {
            status: DefinitionDeploymentStatus.Rejected,
            source,
            diagnostics: [catalog.diagnostic],
            definition: undefined,
          };
        }
        await this.#artifacts.put({
          sha256: source.sha256,
          bytes: sourceBytes,
        });
        if (sourceOverlay !== null) {
          await this.#artifacts.put({ sha256: sourceOverlay.sha256, bytes: sourceOverlay.bytes });
        }
        const definition = await this.#repository.allocateNext(
          {
            processId,
            source,
            semanticProfile: acceptedSemanticProfile,
            startCapabilities,
            sourceOverlay: cloneSourceOverlayIdentity(sourceOverlay),
          },
          catalog.catalog,
        );
        const registration = await this.#registerThrough(definition);
        if (registration.state === "refused") {
          throw new DefinitionEngineRegistrationError(definition, registration.code);
        }
        return {
          status: DefinitionDeploymentStatus.Deployed,
          source,
          diagnostics: [],
          notices: compilation.notices.map(cloneNotice),
          definition: cloneDefinitionMetadata(definition),
        };
      }
      case DefinitionCompilationStatus.Rejected:
        return {
          status: DefinitionDeploymentStatus.Rejected,
          source: cloneDefinitionSource(compilation.source),
          diagnostics: compilation.diagnostics.map(cloneDiagnostic),
          definition: undefined,
        };
      default:
        return assertNever(compilation);
    }
  }

  /**
   * Registers every pending version with the engine, each process's in version order, as recovery does before any
   * start, Schedule or publication of a version is reconciled. A version the engine has no room for or did not answer
   * holds up only its own process: it is asked for again after each of `registrationRetryDelaysMs`, and one still not
   * decided stays pending without failing the caller, `reportFailure` being told of the unanswered one. One the engine refused without deciding about the version, as for a wrong setting, holds
   * up its own process too, but no wait ends that: `reportFailure` is told of it once, and the next recovery asks again.
   * The same holds for a version whose row or retained source cannot be read or registered as it is. One of no usable
   * number holds up every version of its process, and while one does not even tell its process, no version registers. A
   * silent engine ends the caller's wait but not the reconciliation, which records an answer that comes later.
   */
  async reconcileAll({ reportFailure, ...options }: StartRecoveryOptions): Promise<void> {
    let ended = false;
    await recoverAtStart([null], async () => {
      try {
        await this.#registerAllPending(reportFailure);
      } finally {
        ended = true;
      }
    }, { reportFailure, ...options });
    if (!ended) reportFailure(new DiagnosedFailure(FailureDiagnosis.EngineRegistrationUnanswered));
  }

  async #registerAllPending(reportFailure: (error: unknown) => void): Promise<void> {
    const held = new Set<string>();
    let round = await this.#registerPending(held, reportFailure);
    for (const delayMs of registrationRetryDelaysMs) {
      if (round.complete) return;
      await this.#wait(delayMs);
      round = await this.#registerPending(held, reportFailure);
    }
    for (const cause of round.unanswered) {
      reportFailure(new DiagnosedFailure(FailureDiagnosis.EngineRegistrationUnanswered, { cause }));
    }
  }

  /**
   * One round over the pending versions of every process but the `held` ones, to which it adds. It is not complete when
   * the engine had no room for one or failed to answer for it, so that another round may register it.
   */
  async #registerPending(held: Set<string>, reportFailure: (error: unknown) => void): Promise<RegistrationRound> {
    const notTaken = new Set<string>();
    const unanswered: unknown[] = [];
    let versions: ReadonlyArray<PendingDefinitionReference>;
    try {
      versions = await this.#repository.listPendingEngineRegistrations();
    } catch (error: unknown) {
      reportFailure(error);
      return { complete: true, unanswered };
    }
    for (const pending of versions) {
      if (notTaken.has(pending.processId) || held.has(pending.processId)) continue;
      let definition: DefinitionMetadata;
      try {
        definition = await readPendingVersion(this.#repository, pending);
      } catch (error: unknown) {
        held.add(pending.processId);
        reportFailure(error);
        continue;
      }
      try {
        await this.#register(definition, UnproducibleVersion.LeavePending);
      } catch (error: unknown) {
        if (error instanceof DefinitionRegistrationNotTakenError) notTaken.add(pending.processId);
        else if (error instanceof DefinitionRegistrationUndecidedError || error instanceof DefinitionArtifactIntegrityError) {
          held.add(pending.processId);
          reportFailure(error);
        } else {
          notTaken.add(pending.processId);
          unanswered.push(error);
        }
      }
    }
    return { complete: notTaken.size === 0, unanswered };
  }

  async listLatestDefinitions(): Promise<ReadonlyArray<DefinitionMetadata>> {
    return (await this.#repository.listLatest()).map(cloneDefinitionMetadata);
  }

  async listDefinitionVersions(
    processId: string,
  ): Promise<ReadonlyArray<DefinitionMetadata>> {
    return (await this.#repository.listVersions(processId)).map(
      cloneDefinitionMetadata,
    );
  }

  async getDefinitionMetadata(
    reference: DefinitionReference,
  ): Promise<DefinitionMetadata | null> {
    const definition = await this.#repository.get(reference);
    return definition === null ? null : cloneDefinitionMetadata(definition);
  }

  async getDefinitionSource(
    reference: DefinitionReference,
  ): Promise<Uint8Array | null> {
    const definition = await this.#repository.get(reference);
    if (definition === null) {
      return null;
    }
    const bytes = await this.#artifacts.get(definition.source.sha256);
    if (bytes === null) {
      throw new DefinitionArtifactIntegrityError(
        reference,
        definition.source.sha256,
      );
    }
    return Uint8Array.from(bytes);
  }

  /**
   * Registers the earlier pending versions of `definition`'s process, then `definition` itself, and answers its
   * registration. It registers even when a concurrent deploy of a later version registered it first, since the engine
   * answers a repeated registration as the first.
   */
  async #registerThrough(definition: DefinitionMetadata): Promise<DefinitionEngineRegistration> {
    for (const pending of await this.#repository.listPendingEngineRegistrations(definition.processId)) {
      // One of no usable number comes first, and its read throws.
      if (pending.version !== null && pending.version >= definition.version) break;
      await this.#register(await readPendingVersion(this.#repository, pending), UnproducibleVersion.Refuse);
    }
    return await this.#register(definition, UnproducibleVersion.Refuse);
  }

  /** Registers one stored version from its retained exact bytes and records the engine's answer. */
  async #register(definition: DefinitionMetadata, unproducible: UnproducibleVersion): Promise<DefinitionEngineRegistration> {
    const retained = await readRetainedDefinitionArtifacts(this.#artifacts, definition);
    const registration = await registerRetainedDefinitionVersion(this.#compiler, definition, retained, unproducible);
    await this.#repository.recordEngineRegistration(
      { processId: definition.processId, version: definition.version },
      registration,
    );
    return registration;
  }

  async #projectHumanTaskCatalog(
    sourceBytes: Uint8Array,
    processId: string,
    semanticProfile: string,
    sourceSha256: string,
  ): Promise<
    | Readonly<{ kind: "accepted"; catalog: HumanTaskCatalogV1 | null }>
    | Readonly<{ kind: "rejected"; diagnostic: DefinitionDiagnostic }>
  > {
    if (semanticProfile !== structuredHumanWorkProfile) {
      return { kind: "accepted", catalog: null };
    }
    if (this.#catalogProjector === null) {
      return catalogRejection("Human Task catalog projection is unavailable");
    }
    let sourceXml: string;
    try {
      sourceXml = new TextDecoder("utf-8", { fatal: true }).decode(sourceBytes);
    } catch {
      return catalogRejection("Human Task catalog source is not exact UTF-8");
    }
    let projection: HumanTaskCatalogProjectionResult;
    try {
      projection = await this.#catalogProjector.project(sourceXml, {
        processId,
        semanticProfile,
        sourceSha256,
      });
    } catch (error: unknown) {
      const evidence = error instanceof Error ? error.message : "unknown projection failure";
      return catalogRejection(`Human Task catalog projection failed: ${evidence}`);
    }
    switch (projection.kind) {
      case "catalog":
        return { kind: "accepted", catalog: projection.catalog };
      case "absent":
        // The structured-Human-Work profile became the standards profile in 3a10a909a, so a source opts into
        // structured Human Work by carrying the project rendering, not by naming the profile.
        return { kind: "accepted", catalog: null };
      case "invalid":
        return catalogRejection(`Human Task catalog is invalid: ${projection.evidence}`);
    }
  }
}

function catalogRejection(
  evidence: string,
): Readonly<{ kind: "rejected"; diagnostic: DefinitionDiagnostic }> {
  return {
    kind: "rejected",
    diagnostic: {
      code: "unsupportedHumanTaskCatalog",
      element: null,
      evidence,
    },
  };
}

function cloneNotice({ code, element, detail }: DefinitionNotice): DefinitionNotice {
  return { code, element, detail };
}

function cloneDiagnostic(diagnostic: DefinitionDiagnostic): DefinitionDiagnostic {
  if (diagnostic.code === "unsupportedHumanTaskCatalog") {
    return {
      code: diagnostic.code,
      element: null,
      evidence: diagnostic.evidence,
    };
  }
  return { code: diagnostic.code, element: diagnostic.element, evidence: diagnostic.evidence };
}

function assertNever(value: never): never {
  throw new TypeError(`Unsupported definition compilation result: ${String(value)}`);
}
