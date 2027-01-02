import { createHash } from "node:crypto";
import { setTimeout as sleep } from "node:timers/promises";

import { DefinitionCompilationStatus } from "@bpmn-lean/platform-engine-gateway";
import type {
  DefinitionCompilationResult,
  DefinitionCompiler,
  DefinitionDecisionFile,
  DefinitionNoticesReading,
  DefinitionResourceSelection,
  DefinitionVersionRegistrar,
  RegisteredDefinition,
} from "@bpmn-lean/platform-engine-gateway";
import type {
  HumanTaskCatalogProjectionBinding,
  HumanTaskCatalogProjectionResult,
} from "@bpmn-lean/platform-bpmn-definition-projection";
import { ArtifactPutStatus } from "@bpmn-lean/platform-artifact-store";
import { DamagedEntryKind, DiagnosedFailure, FailureDiagnosis, UndecodableValueError } from "@bpmn-lean/platform-contracts";
import type { DefinitionCallersResponse, DefinitionCallsResponse, HumanTaskCatalogV1, PublicCalledProcess, PublicMessageName, VersionHistoryDays } from "@bpmn-lean/platform-contracts";
import type { RoundOptions } from "@bpmn-lean/platform-recovery-runtime";

import type { DefinitionTimerStartService } from "./definition-timer-start-service.js";
import {
  DefinitionArtifactIntegrityError,
  DefinitionDeploymentStatus,
  DefinitionEngineRegistrationError,
  DefinitionDeploymentIntegrityError,
  DefinitionNotRestorableError,
  DefinitionCallsUnfitError,
  DefinitionVersionPendingError,
  versionKey,
} from "./contracts.js";
import type {
  DecisionElsewhere,
  DefinitionCallRepository,
  DefinitionHistoryDaysRepository,
  DefinitionDeploymentRequest,
  DefinitionDeploymentResult,
  DefinitionDiagnostic,
  DefinitionEngineRegistrationRepository,
  DefinitionMetadata,
  DefinitionNotice,
  DefinitionNumberRepository,
  DefinitionReference,
  DefinitionRepository,
  ExactArtifactStore,
  StoredDecisionFile,
} from "./contracts.js";
import {
  cloneDefinitionMetadata,
  cloneDefinitionSource,
  cloneSourceOverlayIdentity,
  equalSourceOverlayIdentity,
} from "./definition-values.js";
import { cloneDefinitionStartCapabilities } from "./definition-capabilities.js";
import { readRetainedDecisionFile, readRetainedDefinition, readRetainedDefinitionArtifacts, readRetainedSourceBytes } from "./definition-artifacts.js";
import { UnproducibleVersion, registerRetainedDefinitionVersion, type EngineAnswer } from "./definition-engine-registration.js";
import { heldBackFailure, registerInVersionOrder, type HeldBackFailure, type RegistrationOrderOwners } from "./definition-registration-order.js";
import { readCalledDefinition, readDefinitionCallers, readDefinitionCalls } from "./definition-calls.js";
import { callNotices, heldBackNotices } from "./call-notices.js";
import { countingDamaged } from "./damaged-entries.js";
import { heldBackWords } from "./pending-version-words.js";
import { PendingVersions } from "./pending-versions.js";
import { contentOf, deploymentsRunningOut, engineVersions, lostVersions, numberNotices, planNumber, sameContent, unrecordedNumber, type LostDefinitionVersion } from "./engine-numbers.js";
import { claimNotices } from "./claim-notices.js";
import { counterFieldRefusals, lostEntryNotices, lostFieldRefusal } from "./lost-entries.js";
import { recoverPendingRegistrations, type RegistrationRecoveryMemory } from "./definition-registration-recovery.js";

// guard-exception(7): PLAN P1: the platform selects the human-work catalog by profile identity until the catalog property lands
const structuredHumanWorkProfile = "bpmn-2.0.2";

/**
 * How long the engine has to tell which versions it has, and when after a deployment came in it must have told them, the model's
 * check included. The server gives up a request after 30 s, whose sender would then not learn that nothing was stored, nor by
 * `defaultAnsweredByMs` that the version was. The engine's answer is recorded after that all the same.
 */
const engineAskedMs = 5_000;
const engineToldByMs = 27_000;
const defaultAnsweredByMs = 29_000;

type HumanTaskCatalogProjector = Readonly<{
  project(
    sourceXml: string,
    binding: HumanTaskCatalogProjectionBinding,
  ): HumanTaskCatalogProjectionResult | Promise<HumanTaskCatalogProjectionResult>;
}>;

/**
 * Admission and accepted-only persistence for one exact BPMN definition source, then its registration with the engine,
 * which every start of the version and publication to it needs.
 *
 * The engine orders a process's deployments by registration, not by the version a deployment's identity names: a later
 * registration supersedes the earlier ones and numbers the key's next version (`Kernel.Population.deploy`). So the
 * versions of one process register in version order: a deploy first registers every earlier pending version, and a
 * transport failure, an engine with no room for the registration or a refusal that decides nothing about the version
 * stops the process's registrations, leaving that version and every later one pending. A version that calls processes of other files
 * registers after the pending versions of those (`registerInVersionOrder`). A deployment that stored its version and has no answer to
 * record says that (`DefinitionVersionPendingError`), so that its sender does not store the file once more.
 */
export class DefinitionDeploymentService {
  readonly #compiler: DefinitionCompiler & DefinitionVersionRegistrar;
  readonly #artifacts: ExactArtifactStore;
  readonly #repository: DefinitionRepository & DefinitionEngineRegistrationRepository & DefinitionNumberRepository & DefinitionCallRepository & DefinitionHistoryDaysRepository;
  readonly #catalogProjector: HumanTaskCatalogProjector | null;
  readonly #wait: (delayMs: number) => Promise<void>;
  readonly #timerStarts: Pick<DefinitionTimerStartService, "followRegistration" | "ofNewVersion"> | null;
  readonly #reportFailure: (error: unknown) => void;
  readonly #answeredByMs: number;
  /** The processes of versions from before the store kept them, by `versionKey`: such a page is read again and again, and its file never changes. */
  readonly #declared = new Map<string, readonly string[]>();
  readonly #recoveryMemory: RegistrationRecoveryMemory = { reported: new Set(), asking: new Set() };

  constructor(
    compiler: DefinitionCompiler & DefinitionVersionRegistrar,
    artifacts: ExactArtifactStore,
    repository: DefinitionRepository & DefinitionEngineRegistrationRepository & DefinitionNumberRepository & DefinitionCallRepository & DefinitionHistoryDaysRepository,
    catalogProjector: HumanTaskCatalogProjector | null = null,
    wait: (delayMs: number) => Promise<void> = async (delayMs) => { await sleep(delayMs); },
    timerStarts: Pick<DefinitionTimerStartService, "followRegistration" | "ofNewVersion"> | null = null,
    /** Tells the operator what no answer to a sender should be the only place of: that the engine's deployments run out. */
    reportFailure: (error: unknown) => void = () => undefined,
    answeredByMs: number = defaultAnsweredByMs,
  ) {
    this.#answeredByMs = answeredByMs;
    this.#compiler = compiler;
    this.#artifacts = artifacts;
    this.#repository = repository;
    this.#catalogProjector = catalogProjector;
    this.#wait = wait;
    this.#timerStarts = timerStarts;
    this.#reportFailure = reportFailure;
  }

  async deploy(
    request: DefinitionDeploymentRequest,
  ): Promise<DefinitionDeploymentResult> {
    const beganEpochMs = Date.now();
    const toldByEpochMs = beganEpochMs + engineToldByMs;
    const asVersion = request.asVersion ?? null;
    const sourceBytes = Uint8Array.from(request.bytes);
    const sourceId = request.sourceId;
    const semanticProfile = request.semanticProfile;
    const expectedSha256 = request.expectedSha256;
    const timerChoice = request.timerStart ?? null;
    const sourceOverlay = request.sourceOverlay === undefined || request.sourceOverlay === null
      ? null
      : { id: request.sourceOverlay.id, sha256: request.sourceOverlay.sha256, bytes: Uint8Array.from(request.sourceOverlay.bytes) };
    const resources = request.decisionFiles.map(({ name, bytes }): DefinitionResourceSelection => {
      const captured = Uint8Array.from(bytes);
      return { name, sha256: createHash("sha256").update(captured).digest("hex"), bytes: captured };
    });
    const capturedSourceSha256 = createHash("sha256").update(sourceBytes).digest("hex");
    const { compilation, pending, failures } = await this.#compileWithCalled({
      bytes: sourceBytes,
      sourceId,
      semanticProfile,
      expectedSha256,
      sourceOverlay,
      resources,
    }, asVersion === null);

    switch (compilation.status) {
      case DefinitionCompilationStatus.Accepted: {
        if (compilation.source.id !== sourceId || compilation.source.sha256 !== capturedSourceSha256 ||
          compilation.source.byteLength !== sourceBytes.byteLength || compilation.definition.semanticProfile !== semanticProfile ||
          !equalSourceOverlayIdentity(compilation.definition.sourceOverlay, sourceOverlay)) {
          throw new DefinitionDeploymentIntegrityError();
        }
        const decisionFiles = storedDecisionFiles(resources, compilation.resources);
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
        const metadata = {
          processId,
          source,
          semanticProfile: acceptedSemanticProfile,
          startCapabilities,
          sourceOverlay: cloneSourceOverlayIdentity(sourceOverlay),
        };
        const content = contentOf(metadata, decisionFiles);
        // The engine first: a version that another deployment stores and registers between the two questions is then in the store.
        const untilEpochMs = Math.min(toldByEpochMs, Date.now() + engineAskedMs);
        const engineHas = await engineVersions(this.#compiler, untilEpochMs);
        const { versions, unreadable } = engineHas;
        const stored = await this.#repository.storedNumbers(processId);
        const plan = planNumber(content, asVersion, versions, stored);
        if (plan === null) throw new DefinitionNotRestorableError({ processId, version: asVersion! });
        // One that the platform lost comes back whatever its form loses, since its instances run already.
        const lostField = plan.restore !== null ? null : lostFieldRefusal(catalog.catalog, compilation.userTasks);
        const counterFields = plan.restore !== null ? [] : counterFieldRefusals(compilation.userTasks);
        if (counterFields.length > 0) return { status: DefinitionDeploymentStatus.Rejected, source, diagnostics: counterFields, definition: undefined };
        if (lostField !== null) {
          return { status: DefinitionDeploymentStatus.Rejected, source, diagnostics: [catalogRejection(lostField).diagnostic], definition: undefined };
        }
        // A version waits for a called process that is on its way. It is refused now for any other that does not fit: it would wait for good.
        // One that the platform lost is taken up as it is: the engine has it, with the versions it calls, and its instances run already.
        const processes = compilation.processes;
        const called = processes?.called ?? [];
        const unfit = plan.restore !== null ? [] : (processes?.unbound ?? []).filter(({ curedBy }) => !curedBy.some((each) => pending.isAwaited(processId, each)));
        if (unfit.length > 0) {
          return { status: DefinitionDeploymentStatus.Rejected, source, definition: undefined, diagnostics: unfit.map(({ code, evidence, curedBy }) => ({
            code, element: null, evidence: curedBy.reduce((words, each) => {
              const by = pending.heldBack(processId, each);
              return by === null ? words : `${words} ${heldBackWords(each, by)}`;
            }, evidence),
          })) };
        }
        const unrecordedAfter = async (above: number): Promise<number> => await unrecordedNumber(this.#compiler, content, above, untilEpochMs);
        let unrecorded = unreadable.length === 0 ? null : await unrecordedAfter(Math.max(plan.above, ...stored.all));
        for (const { sha256, bytes } of [{ sha256: source.sha256, bytes: sourceBytes }, ...sourceOverlay === null ? [] : [sourceOverlay], ...resources]) {
          const { status } = await this.#artifacts.put({ sha256, bytes });
          if (status === ArtifactPutStatus.Repaired) {
            this.#reportFailure(new DiagnosedFailure(FailureDiagnosis.DefinitionFileRepaired, { entry: { kind: DamagedEntryKind.DefinitionFile, processId, sha256 } }));
          }
        }
        // Where the platform lost this version, or the one it follows without saying what it wants, the engine tells the timer's state.
        const afterLoss = plan.restore !== null || (timerChoice === null && plan.current?.lost === true);
        const timerStart = this.#timerStarts?.ofNewVersion(timerChoice, compilation.timerStartSchedule, afterLoss);
        let definition: DefinitionMetadata | null = null;
        if (plan.restore !== null) {
          const place = { processId, version: plan.restore };
          definition = await this.#repository.allocateAt(metadata, catalog.catalog, decisionFiles, plan.restore, timerStart, processes, compilation.historyDays) ?? await this.#repository.get(place);
          // Stored under that number already, by a request whose answer was lost or by another server: it is answered again.
          if (definition === null || !sameContent(contentOf(definition, await this.#repository.decisionFiles(place)), content)) {
            if (asVersion !== null) throw new DefinitionNotRestorableError(place);
            definition = null;
          }
        }
        while (definition === null && unrecorded !== null) {
          definition = await this.#repository.allocateAt(metadata, catalog.catalog, decisionFiles, unrecorded, timerStart, processes, compilation.historyDays);
          // Another server took the number in the meantime.
          if (definition === null) unrecorded = await unrecordedAfter(unrecorded);
        }
        definition ??= await this.#repository.allocateNext(metadata, catalog.catalog, decisionFiles, plan.above, timerStart, processes, compilation.historyDays);
        const { registration, registered } = await this.#registerStored(definition, beganEpochMs + this.#answeredByMs)
          .catch((error: unknown) => { throw withFailureOfCalled(error, pending, failures); });
        if (registration.state === "refused") {
          throw new DefinitionEngineRegistrationError(definition, registration.code, registration.evidence);
        }
        const runningOut = deploymentsRunningOut(processId, engineHas, definition.version === plan.restore ? 0 : 1);
        if (runningOut !== null) this.#reportFailure(new DiagnosedFailure(FailureDiagnosis.EngineDeploymentsRunningOut));
        const followedTimer = await this.#timerStarts?.followRegistration(definition) ?? null;
        return {
          status: DefinitionDeploymentStatus.Deployed,
          source,
          diagnostics: [],
          notices: [...modelNotices(compilation), ...numberNotices(processId, definition.version, plan, unreadable),
            ...runningOut === null ? [] : [runningOut], ...callNotices(registered), ...heldBackNotices(processId, called, pending, registered)],
          historyDays: compilation.historyDays,
          timerStart: followedTimer,
          callersBehind: await this.#callersBehind(processId, registered),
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
   * Compiles a file with the processes it calls. The pending versions of those are asked for once more before it is bound without them or
   * waits for them: since the last question a deployment can have ended what kept them back. `pending` is what is left of them then, and
   * `failures` tells by process why one was not taken. Without `asksAgain` nothing is asked: a lost version that comes back under its number
   * has its calls already, and after a restore a pending version may come into use only once the lost ones are back.
   */
  async #compileWithCalled(request: Parameters<DefinitionCompiler["compileDefinition"]>[0], asksAgain: boolean): Promise<Readonly<{
    compilation: DefinitionCompilationResult; pending: PendingVersions; failures: ReadonlyMap<string, unknown>;
  }>> {
    // The compiler gets bytes of its own each time.
    const compile = async (): Promise<DefinitionCompilationResult> => await this.#compiler.compileDefinition({
      ...request, bytes: Uint8Array.from(request.bytes),
      sourceOverlay: request.sourceOverlay === null || request.sourceOverlay === undefined ? null : { ...request.sourceOverlay, bytes: Uint8Array.from(request.sourceOverlay.bytes) },
      resources: (request.resources ?? []).map((resource) => ({ ...resource, bytes: Uint8Array.from(resource.bytes) })),
    });
    const compilation = await compile();
    const called = compilation.status === DefinitionCompilationStatus.Accepted ? compilation.processes?.called ?? [] : [];
    const held = new PendingVersions(called.length === 0 ? [] : await this.#repository.pendingProcesses(this.#reportFailure));
    const asked = asksAgain && compilation.status === DefinitionCompilationStatus.Accepted ? held.behind(compilation.definition.processId, called) : [];
    if (asked.length === 0) return { compilation, pending: held, failures: new Map() };
    const failures = await this.#askAgain(asked, Date.now() + engineAskedMs);
    const pending = new PendingVersions(await this.#repository.pendingProcesses(this.#reportFailure));
    return { compilation: held.hasEnded(asked.map(({ processId }) => processId), pending) ? await compile() : compilation, pending, failures };
  }

  /** Asks the engine for each of `versions` in turn until `untilEpochMs`; one whose answer comes later is recorded all the same. The recovery tells the operator of the failures. */
  async #askAgain(versions: readonly DefinitionReference[], untilEpochMs: number): Promise<ReadonlyMap<string, unknown>> {
    const failures = new Map<string, unknown>();
    const order = this.#order(UnproducibleVersion.LeavePending, this.#reportFailure);
    for (const { processId, version } of versions) {
      if (Date.now() >= untilEpochMs) break;
      try {
        await answeredBy(registerInVersionOrder(order, processId, version), untilEpochMs);
      } catch (error: unknown) {
        failures.set(processId, error);
      }
    }
    return failures;
  }

  /**
   * Registers every pending version with the engine (`recoverPendingRegistrations`). A version the engine has no room for
   * or did not answer holds up only its own process, is asked for again and stays pending without failing the caller. One
   * the engine refused without deciding about the version, as for a wrong setting, or whose row or retained source cannot
   * be read or registered as it is, is not asked for again before the next recovery. One of no usable number holds up
   * every version of its process, and while one does not even tell its process, no version registers. A silent engine
   * ends the caller's wait but not the reconciliation, which records an answer that comes later. It may be repeated: of each version one
   * failure is reported in all, and none is asked for while an earlier question is still out.
   */
  async reconcileAll(options: RoundOptions): Promise<void> {
    await recoverPendingRegistrations({
      definitions: this.#repository,
      register: async (processId, beforeEach) => await registerInVersionOrder(this.#order(UnproducibleVersion.LeavePending, options.reportFailure), processId, undefined, beforeEach),
      wait: this.#wait,
      memory: this.#recoveryMemory,
    }, options);
  }

  /** The versions that the engine has and this platform lost, and the engine's numbers of those whose version nobody can tell. */
  async listLostVersions(): Promise<Readonly<{ versions: readonly LostDefinitionVersion[]; unreadable: readonly number[] }>> {
    const { versions, unreadable } = await engineVersions(this.#compiler, Date.now() + engineAskedMs);
    return { versions: await lostVersions(versions, this.#repository), unreadable };
  }

  /** The current version of each process, and of how many processes it cannot be read. */
  async listLatestDefinitions(): Promise<Readonly<{ definitions: ReadonlyArray<DefinitionMetadata>; unnamed: number }>> {
    const { readable, unnamed } = await countingDamaged(this.#reportFailure, async (passOver) => await this.#repository.listLatest(passOver));
    return { definitions: readable.map(cloneDefinitionMetadata), unnamed };
  }

  /** Every version but those that the engine refused, the numbers of those it has not taken yet, and how many cannot be read. */
  async listDefinitionVersions(processId: string): Promise<Readonly<{ versions: ReadonlyArray<DefinitionMetadata>; pending: readonly number[]; unnamed: number }>> {
    const { readable, unnamed } = await countingDamaged(this.#reportFailure, async (passOver) => await this.#repository.listVersions(processId, passOver));
    const versions = readable.map(cloneDefinitionMetadata);
    const pending = new Set((await this.#repository.listPendingEngineRegistrations(processId)).map(({ version }) => version));
    return { versions, pending: versions.flatMap(({ version }) => pending.has(version) ? [version] : []), unnamed };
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
    return await readRetainedSourceBytes(this.#artifacts, definition);
  }

  /** What a stored version calls in other files and who calls it; `null` for a version not stored. */
  async getCalls(reference: DefinitionReference): Promise<DefinitionCallsResponse | null> {
    return await readDefinitionCalls(this.#repository, reference, async (earlier) => await this.#readDeclared(earlier), this.#reportFailure);
  }

  /** The version whose file brought `called` into the program of `hosting`, `null` where the store does not have it; `undefined` for a `hosting` not stored. */
  async getCalledDefinition(hosting: DefinitionReference, called: PublicCalledProcess): Promise<DefinitionMetadata | null | undefined> {
    if (await this.#repository.get(hosting) === null) return undefined;
    const file = await readCalledDefinition(this.#repository, hosting, called);
    return file === null ? null : await this.getDefinitionMetadata(file);
  }

  /** The callers in force of the processes of a stored version's file after `cursor`; `null` for a version not stored. */
  async getCallers(reference: DefinitionReference, cursor: string | null): Promise<DefinitionCallersResponse | null> {
    return await readDefinitionCallers(this.#repository, reference, cursor, async (earlier) => await this.#readDeclared(earlier), this.#reportFailure);
  }

  /** The DMN files of a stored version with the other holders of their decisions; `null` for a version not stored. */
  async getDecisionFiles(reference: DefinitionReference): Promise<Readonly<{
    files: ReadonlyArray<StoredDecisionFile>; elsewhere: ReadonlyArray<DecisionElsewhere>;
  }> | null> {
    if (await this.#repository.get(reference) === null) return null;
    const files = await this.#repository.decisionFiles(reference);
    return { files, elsewhere: files.length === 0 ? [] : await this.#repository.decisionsElsewhere(reference) };
  }

  /**
   * The notices about the model of a stored version, from its retained files, so a version tells them however long ago it
   * was deployed; `null` for a version not stored. All of them come from reading the files, so whether the engine still accepts
   * the version is not asked. `isRegisteredOtherwise` says that the engine holds it with another program than the files give now, so
   * that its instances need not do what the notices say. The answer's `notices` are `null` where it cannot read the files as it is set up now, as after a
   * change of its reader, its profiles or its limits, and where a stored file is missing or damaged, which is reported: trying again does not
   * change that, while a failure to answer is thrown. `historyDays` is told in each case. It is what the store has of the version, by
   * which its ended instances are to go. Local mode keeps none and tells what the file says now.
   */
  async getNotices(reference: DefinitionReference): Promise<Readonly<{ notices: ReadonlyArray<DefinitionNotice> | null; historyDays: VersionHistoryDays; isRegisteredOtherwise?: true; messageNames?: readonly PublicMessageName[] }> | null> {
    const definition = await this.#repository.get(reference);
    if (definition === null) return null;
    const stored = await this.#storedHistoryDays(reference);
    const reading = await this.#readRetained(definition, definition.version).catch((error: unknown) => {
      if (!(error instanceof DefinitionArtifactIntegrityError)) throw error;
      this.#reportFailure(error);
      return null;
    });
    const historyDays = stored ?? reading?.historyDays ?? { kind: "notRead" };
    if (reading === null) return { notices: null, historyDays };
    const { messageNames } = reading;
    return { notices: modelNotices(reading), historyDays, ...(reading.isRegisteredOtherwise === true ? { isRegisteredOtherwise: true } : {}), ...(messageNames.length === 0 ? {} : { messageNames }) };
  }

  /** Damage in them keeps back none of the notices, and a version whose days nobody can tell is as one that nobody has read: its instances stay. */
  async #storedHistoryDays(reference: DefinitionReference): Promise<VersionHistoryDays | null> {
    try {
      return await this.#repository.historyDays(reference);
    } catch (error: unknown) {
      if (!(error instanceof UndecodableValueError)) throw error;
      this.#reportFailure(error);
      return { kind: "notRead" };
    }
  }

  /** What the engine tells of a stored version from its retained files, `null` where it cannot read them as it is set up now. */
  async #readRetained(definition: DefinitionMetadata, asRegistered?: number): Promise<DefinitionNoticesReading | null> {
    return await readRetainedDefinition(this.#compiler, this.#artifacts, this.#repository, definition, asRegistered);
  }

  /** The processes of the file of a stored version, from the file itself. */
  async #readDeclared(reference: DefinitionReference): Promise<readonly string[] | null> {
    const known = this.#declared.get(versionKey(reference));
    if (known !== undefined) return known;
    const definition = await this.#repository.get(reference);
    const reading = definition === null ? null : await this.#readRetained(definition).catch((error: unknown) => {
      // The page tells the rest without the file, and what reads the file itself reports that it is damaged.
      if (error instanceof DefinitionArtifactIntegrityError) return null;
      throw error;
    });
    if (reading !== null) this.#declared.set(versionKey(reference), reading.declared);
    return reading?.declared ?? null;
  }

  /** The exact deployed bytes of one DMN file of a version; `null` where the version has none of that name. */
  async getDecisionFile(reference: DefinitionReference, name: string): Promise<DefinitionResourceSelection | null> {
    const file = (await this.#repository.decisionFiles(reference)).find((stored) => stored.name === name);
    return file === undefined ? null
      : { name, sha256: file.sha256, bytes: await readRetainedDecisionFile(this.#artifacts, reference, file) };
  }

  /** One read; its failure changes nothing about the version, which the engine has, so the answer says only that nobody counted. */
  async #callersBehind(processId: string, registered: RegisteredDefinition | null): Promise<number | null> {
    try {
      const names = new Set([processId, ...registered?.numbers.map((number) => number.processId) ?? []]);
      return (await this.#repository.callersInForce([...names], null, 0)).behind;
    } catch (error: unknown) {
      this.#reportFailure(error);
      return null;
    }
  }

  /** The engine's answer for a version just stored; every failure to get one in time is told as the version's being stored and pending. */
  async #registerStored(definition: DefinitionMetadata, untilEpochMs: number): Promise<EngineAnswer> {
    try {
      return await answeredBy(this.#registerThrough(definition), untilEpochMs);
    } catch (error: unknown) {
      throw new DefinitionVersionPendingError(definition, error);
    }
  }

  /**
   * Registers the earlier pending versions of `definition`'s process, then `definition` itself, and answers its
   * registration. It registers even when a concurrent deploy of a later version registered it first, since the engine
   * answers a repeated registration as the first.
   */
  async #registerThrough(definition: DefinitionMetadata): Promise<EngineAnswer> {
    const { processId, version } = definition;
    let own: EngineAnswer | null = null;
    // Its sender is told why the version itself is kept back; an earlier one of another sender is the operator's to know of.
    const order = this.#order(UnproducibleVersion.Refuse, (error) => { if (error.cause.definition.version !== version) this.#reportFailure(error); });
    const record: RegistrationOrderOwners["record"] = async (each, answer) => {
      await order.record(each, answer);
      if (each.version === version) own = answer;
    };
    const kept = (await registerInVersionOrder({ ...order, record }, processId, version)).get(version);
    if (kept !== undefined) throw kept;
    if (own === null) await record(definition, await order.ask(definition));
    return own!;
  }

  /** How this service asks the engine for a stored version from its retained exact bytes, and records its answer. */
  #order(unproducible: UnproducibleVersion, reportHeldBack: (error: HeldBackFailure) => void): RegistrationOrderOwners {
    return {
      definitions: this.#repository,
      engine: this.#compiler,
      ask: async (definition) => await registerRetainedDefinitionVersion(
        this.#compiler, definition, await readRetainedDefinitionArtifacts(this.#artifacts, this.#repository, definition), unproducible),
      record: async ({ processId, version }, { registration, registered }) => {
        await this.#repository.recordEngineRegistration({ processId, version }, registration, registered);
      },
      keepBack: async (definition, refusal) => {
        await this.#repository.recordCallRefusal(definition, refusal);
        if (refusal !== null) reportHeldBack(heldBackFailure(definition, refusal));
      },
    };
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
        return catalogRejection(projection.evidence === "renderingPlacement"
          ? "A structured form cannot be used as it is written. It works only on a User Task directly in the process, " +
            "not inside a Sub-Process, as the only rendering of its task, and written exactly in the form's own format."
          : `Human Task catalog is invalid: ${projection.evidence}`);
      case "formInOtherProcess":
        return catalogRejection(
          `User Task ${projection.elementId} of process ${projection.processId} has a structured form. ` +
          `Structured forms work only in the deployed process, ${processId}, and not in another process of its file. ` +
          "Remove that form to deploy the file.",
        );
      case "hiddenFieldWithoutItem":
        return catalogRejection(
          `The form of User Task ${projection.elementId} hides the field ${projection.field} for some of its actions. ` +
          "A hidden field keeps its stored value, which works only where its Data Output is copied to exactly one item and " +
          "no other Data Output of the task is copied to that item. Give the field one item of its own, or show it for every action.",
        );
      case "formOnRepeatedTask":
        return catalogRejection(
          `User Task ${projection.elementId} is repeated and has a structured form. ` +
          "One repetition gives back one value alone, but a form gives back its fields and the chosen action, so nobody could complete it. " +
          "Remove the repetition: let a gateway lead back to the task, or give each person a task of their own.",
        );
    }
  }
}

/** What the store keeps of the files sent: each the engine answered to have read, with its decisions, and no other. */
/** The engine's `answer`, for which its caller waits until `untilEpochMs`. A failure that comes later is the recovery's to tell. */
async function answeredBy<Answer>(answer: Promise<Answer>, untilEpochMs: number): Promise<Answer> {
  const ended = new AbortController();
  try {
    return await Promise.race([
      answer,
      sleep(Math.max(0, untilEpochMs - Date.now()), undefined, { signal: ended.signal })
        .then((): never => { throw new Error("the engine did not answer the registration in time"); }),
    ]);
  } catch (error: unknown) {
    answer.catch(() => undefined);
    throw error;
  } finally {
    ended.abort();
  }
}

/** `error`, which says that a version stays pending, with the failure of the one that it waits for in the end, where that was asked for just before. */
function withFailureOfCalled(error: unknown, pending: PendingVersions, failures: ReadonlyMap<string, unknown>): unknown {
  if (!(error instanceof DefinitionVersionPendingError) || !(error.cause instanceof DefinitionCallsUnfitError) || error.cause.unfit.kind !== "pending") return error;
  const { definition, unfit } = error.cause;
  const failure = failures.get(pending.lastWaitedFor(unfit.by).processId);
  return failure === undefined ? error : new DefinitionVersionPendingError(definition, new DefinitionCallsUnfitError(definition, { ...unfit, failure }));
}

function storedDecisionFiles(
  sent: ReadonlyArray<DefinitionResourceSelection>, read: ReadonlyArray<DefinitionDecisionFile>,
): ReadonlyArray<StoredDecisionFile> {
  if (read.length !== sent.length) throw new DefinitionDeploymentIntegrityError();
  return read.map(({ name, sha256, decisions }) => {
    const file = sent.find((resource) => resource.name === name);
    if (file?.sha256 !== sha256) throw new DefinitionDeploymentIntegrityError();
    return { name, sha256, byteLength: file.bytes.byteLength, decisions: [...decisions] };
  });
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

/** Everything told about a model, by its deployment and later with its version. */
function modelNotices({ notices, userTasks }: Pick<DefinitionNoticesReading, "notices" | "userTasks">): readonly DefinitionNotice[] {
  return [...notices.map(cloneNotice), ...claimNotices(userTasks), ...lostEntryNotices(userTasks)];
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
