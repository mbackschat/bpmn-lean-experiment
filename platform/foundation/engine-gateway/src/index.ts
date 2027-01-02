/** Product 2's only entry into the BPMN engine contract. */
import {
  EngineDefinitionCompilationStatus,
  EngineDefinitionStartStatus,
  EngineDeploymentIntegrityCode,
  EngineDeploymentStatus,
  EngineStartDescriptionStatus,
  EngineStartReadinessStatus,
  compileDefinitionForDeployment,
  createEngineHostRuntime,
  engineProcessWorkflowId,
  describeBpmnDefinitionVersionStart,
  prepareBpmnDefinitionVersionStart,
  readDefinitionNotices,
  readyBpmnDefinitionVersionStart,
  registerEngineDeployment,
  registeredOtherwise,
  serializeEngineProcessLocator,
  startBpmnDefinitionVersion,
  type EngineDefinitionCompilationRequest,
  type EngineDefinitionStartPreparationResult,
  type EngineDefinitionStartRequest,
  type EngineDefinitionStartResult,
  type EngineDefinitionNotice,
  type EngineHistoryTimeToLive,
  type EngineDeploymentScope,
  type EngineDiagnostic,
  type EngineHost,
  type EngineHostRuntime,
  type EngineHostRuntimeOptions,
  type EngineIntent,
  type EngineProfile,
  type EngineServedRequirements,
  type EngineDecisionFile,
  type EngineResourceSelection,
  type EngineSourceOverlaySelection,
  type EngineStartReadiness,
  type TemporalTls,
} from "@bpmn-lean/engine-api";
import { withoutPerson } from "@bpmn-lean/platform-contracts";
import type {
  ExactPublicSourceIdentity,
  InPersonsTime,
  PublicMessageName,
  TimerStartSchedule,
  VariableBinding as PlatformVariableBinding,
} from "@bpmn-lean/platform-contracts";

import { contentNotices, startMessageNames } from "./definition-capabilities.js";
import type { DefinitionStartCapabilities } from "./definition-capabilities.js";
import { platformCompilationResult, rejectedCompilation } from "./definition-compilation-result.js";
import { BpmnDefinitionCorrelatedMessageGateway } from "./definition-correlated-message-host.js";
import { BpmnDefinitionMessageStartGateway } from "./definition-message-start-gateway.js";
import { BpmnDefinitionScheduleGateway } from "./definition-schedule-gateway.js";
import {
  engineBindings,
  gatewayContext,
  platformIdentity,
  platformSource,
  requireNonempty,
  resolveProfile,
  storedProfile,
  withHolder,
  type DefinitionIdentity,
  type GatewayContext,
  type GatewayLimits,
  type HeldDefinition,
  type ProfileRelations,
} from "./gateway-context.js";
import { describedRefusal, refusedStart, type RefusedStart } from "./refused-start.js";
import { registeredDefinition } from "./registered-definition.js";
import { askedForPerson } from "./asked-for-a-person.js";
import { diagnosedPopulation } from "./diagnosed-population.js";
import {
  RegisteredVersions, recordedVersion, type NumberedDefinition, type RecordedDefinitionVersion, type RegisteredDefinitionVersion, type RegisteredDefinitionVersions,
} from "./registered-versions.js";
import { BpmnProcessOperationsGateway } from "./process-operations-gateway.js";
import {
  BpmnProcessExecutionPublicationGateway,
  BpmnProcessFlowNodeOccurrenceGateway,
} from "./process-publication-gateway.js";
import { BpmnProcessReadingGateway } from "./process-reading-gateway.js";
import { BpmnProcessWorkGateway, type RefusedCompletion } from "./process-work-gateway.js";
import { BpmnMessageGateway } from "./message-gateway.js";
import { BpmnSignalGateway } from "./signal-gateway.js";
import { BpmnTimerStartGateway } from "./timer-start-gateway.js";
import { BpmnDefinitionUserTaskGateway, definitionUserTask, type DefinitionUserTask } from "./user-task-gateway.js";

export const DefinitionCompilationStatus = EngineDefinitionCompilationStatus;
export const DefinitionStartStatus = EngineDefinitionStartStatus;
export const DefinitionStartDescriptionStatus = EngineStartDescriptionStatus;

export type DefinitionSourceOverlaySelection = EngineSourceOverlaySelection;
/** A DMN file of a definition version: its name, its exact bytes and their digest. */
export type DefinitionResourceSelection = EngineResourceSelection;
/** A DMN file the engine read with a definition, with the ids of its decisions. */
export type DefinitionDecisionFile = EngineDecisionFile;
export type DefinitionStartIntent = EngineIntent;
/** The deployment the engine registered a stored version under, as a start's preparation answers it; passed on unread. */
export type DefinitionDeploymentScope = EngineDeploymentScope;
export type DefinitionDiagnostic = EngineDiagnostic;
export type DefinitionNotice = EngineDefinitionNotice;

/** What the Process of a source says of the days that the history of an ended instance is kept; a value that the engine cannot read is not "none". */
export type DefinitionHistoryDays = EngineHistoryTimeToLive;
export type {
  DefinitionIdentity, EngineHostRuntime, HeldDefinition, NumberedDefinition, ProfileRelations, RecordedDefinitionVersion, RegisteredDefinitionVersion, RegisteredDefinitionVersions,
};

/** A process that the engine has, by its key and the engine's own number, with the version that Product 2 deployed it as: `null` where the engine cannot tell. */
export type EngineNumberedProcess = Readonly<{
  processId: string;
  version: number;
  deployedAs: Readonly<{ processId: string; version: number; sourceSha256: string }> | null;
}>;

/**
 * A Call of a registered version, or of a process it carries, with the version that it reaches for as long as the version exists. One
 * `within` a deployment reaches a process of the caller's own file, so nobody deploys that by itself, but it can lead on to another file.
 */
export type DefinitionCall = Readonly<{ caller: EngineNumberedProcess; element: string; called: EngineNumberedProcess; within: boolean }>;

/** What the engine tells of a version it registered: its own number of each process of the file, and the calls, `null` where it lost them. */
export type RegisteredDefinition = Readonly<{
  numbers: readonly Readonly<{ processId: string; version: number }>[];
  calls: readonly DefinitionCall[] | null;
}>;

/**
 * The processes of an accepted source, its own first, and the ones it calls and does not contain. `unbound` says why the engine would
 * not take it as those are now, once for each that does not fit, with the processes of which a newer version can change that.
 */
export type DefinitionProcesses = Readonly<{
  declared: readonly string[];
  called: readonly string[];
  unbound: readonly Readonly<{ code: string; evidence: string; curedBy: readonly string[] }>[];
}>;

/** The refusal of a definition whose profile the deployment's catalog does not hold. */
export const unknownProfileCode = "platform.profileUnknown";

export type DefinitionCompilationResult =
  | Readonly<{
      status: EngineDefinitionCompilationStatus.Accepted;
      source: ExactPublicSourceIdentity;
      diagnostics: readonly [];
      /** What the engine accepted but does not execute; empty when there is nothing to tell the author. */
      notices: readonly DefinitionNotice[];
      historyDays: DefinitionHistoryDays;
      definition: DefinitionIdentity;
      startCapabilities: DefinitionStartCapabilities;
      /** When its Timer start is due, `null` without one. */
      timerStartSchedule: TimerStartSchedule | null;
      /** In the order of their names; `definition` does not tell them, so Product 2 stores them with the version. */
      resources: readonly DefinitionDecisionFile[];
      userTasks: readonly DefinitionUserTask[];
      /** Absent for a source of one process that calls none of another file. */
      processes?: DefinitionProcesses;
    }>
  | Readonly<{
      status: EngineDefinitionCompilationStatus.Rejected;
      source: ExactPublicSourceIdentity;
      diagnostics: readonly DefinitionDiagnostic[];
      definition: undefined;
    }>;

/** How long the notices of a version wait for how the engine holds it. */
const registrationAskedMs = 1_000;

/** The notices of a source, its User Tasks and its days of history, as an accepted compilation holds them. */
export type DefinitionNoticesReading = Pick<Extract<DefinitionCompilationResult, { status: EngineDefinitionCompilationStatus.Accepted }>, "notices" | "userTasks" | "historyDays"> & Readonly<{
  /** The processes of the source, its own first. */
  declared: readonly string[];
  /** Of the Messages that start a process of the source. */
  messageNames: readonly PublicMessageName[];
  /** There where the engine holds the version with another program than its files give now. */
  isRegisteredOtherwise?: true;
}>;

/** An engine start result in Product 2's terms: the source and definition identity as Product 2 names them. */
type PlatformStart<R> = R extends Readonly<{ definition: unknown }>
  ? Omit<R, "definition" | "locator" | "source" | "verdict"> &
    Readonly<{ source: ExactPublicSourceIdentity; definition: DefinitionIdentity }>
  : never;

export type DefinitionStartResult = PlatformStart<EngineDefinitionStartResult> & RefusedStart;

export type DefinitionStartPreparationResult =
  | (PlatformStart<Extract<EngineDefinitionStartPreparationResult, { status: EngineDefinitionStartStatus.Admitted }>> &
      Readonly<{ locator: string }>)
  | PlatformStart<Exclude<EngineDefinitionStartPreparationResult, { status: EngineDefinitionStartStatus.Admitted }>>;

export const DefinitionStartReadinessStatus = EngineStartReadinessStatus;

/** Whether a stored start can be sent now, or why not, before anything of it is sent (`EngineStartReadiness`). */
export type DefinitionStartReadiness<Answer = DefinitionStartResult> = EngineStartReadiness<Answer>;

export type DefinitionStartDescriptionResult = Readonly<{
  status: EngineStartDescriptionStatus;
  /** Told with `divergent` alone, when the start that holds the address retained its definition. */
  held?: HeldDefinition;
}> & RefusedStart;

export type DefinitionCompilationRequest = Readonly<{
  bytes: Uint8Array;
  sourceId: string;
  semanticProfile: string;
  expectedSha256: string | undefined;
  sourceOverlay?: DefinitionSourceOverlaySelection | null;
  /** The version's DMN files. */
  resources: readonly DefinitionResourceSelection[];
}>;

export type DefinitionVersionStartRequest = Readonly<{
  bytes: Uint8Array;
  sourceId: string;
  expectedSha256: string;
  semanticProfile: string;
  expectedProcessId: string;
  /** The deployed version Product 2 stored the definition under; the engine names the started definition by it. */
  version: number;
  processInstanceId: string;
  initialVariables: readonly PlatformVariableBinding[];
  sourceOverlay?: DefinitionSourceOverlaySelection | null;
  /** The version's DMN files. */
  resources: readonly DefinitionResourceSelection[];
  /** The Timer start at which a start by hand begins; `null` for a version without one, which begins at its None start. No process has both (PC-BASIC-01). */
  startEventId?: string | null;
  /** The instance's business key; absent for none, so that the intent of a start without one never changes. */
  businessKey?: string;
  /**
   * Who starts the instance, for the variable that the model names with `camunda:initiator`; it belongs to the intent of such a start. The
   * readiness of a start that was prepared without it takes it, too, and sends that start as it is.
   */
  starter?: string | null;
}>;

/** A start prepared earlier, with the `deployment` its preparation read, or `null` to read it again. */
export type PreparedDefinitionVersionStartRequest = DefinitionVersionStartRequest & Readonly<{
  expectedIntent: DefinitionStartIntent;
  deployment: DefinitionDeploymentScope | null;
}>;

export type DefinitionVersionStartDescriptionRequest = Readonly<{
  processInstanceId: string;
  /** `null` asks only whether the instance's address is free: `missing` says so, and `divergent` is any start there. */
  expectedIntent: DefinitionStartIntent | null;
}>;

/** A stored definition version, named as Product 2 stored it, to register with the engine's population. */
export type DefinitionVersionRegistrationRequest = Omit<DefinitionVersionStartRequest, "processInstanceId" | "initialVariables" | "startEventId" | "businessKey" | "starter">;

export const DefinitionRegistrationStatus = EngineDeploymentStatus;

/** The code of a refused registration whose version the population holds with other DMN files. */
export const definitionDecisionFilesDriftCode: string = EngineDeploymentIntegrityCode.DecisionFilesDrift;

/** The code of a refused registration with a Message start whose name another process has. */
export const definitionMessageNameTakenCode = "deployment.messageStartName";

/** The code of an undecided registration for whose Message starts a name has no place left, which a new version of another process can free. */
export { engineMessageStartersFullCode as definitionMessageStartersFullCode } from "@bpmn-lean/engine-api";

/** The codes of a refused registration whose stored file the engine reads otherwise than it was stored, or no more. */
export const definitionStoredFileUnfitCodes: ReadonlySet<string> = new Set([EngineDeploymentIntegrityCode.IdentityDrift, EngineDeploymentIntegrityCode.CompilationRejected]);

/** The code of a registration in whose reading of the called processes another file was deployed each time. */
export { engineCalledOvertakenCode as definitionCalledOvertakenCode } from "@bpmn-lean/engine-api";

export { engineCallersOf as instanceCallersOf, engineCallersWithin as instanceCallersWithin, engineCallsWithin as instanceCallsWithin } from "@bpmn-lean/engine-api";

export { askForPerson, isUnanswered } from "./asked-for-a-person.js";

export { EnginePopulationTrouble, needsOperator as notTakenNeedsOperator, populationTrouble } from "./diagnosed-population.js";

/** Ends the program that calls it, never a library, if its main thread hangs. */
export { endWhenHung } from "@bpmn-lean/engine-api";

/** How many deployments an engine takes in all, by its own numbers, and the code of every registration after the last. */
export { engineDeploymentCapacity, engineDeploymentCapacityCode as definitionDeploymentsFullCode } from "@bpmn-lean/engine-api";

/** The code of an undecided registration whose population another version of the project made. */
export { EngineListRefusedError, engineConfigurationConflictCode as definitionRegistrationOtherVersionCode, sendingBefore } from "@bpmn-lean/engine-api";
/**
 * The codes of the starts that end with a registration's arrival, and with another deployment of the document, of the sent
 * start whose address another one holds, and of one that gives the variable of its starter a value of its own.
 */
export {
  engineDefinitionNotDeployedCode as definitionUnregisteredCode, engineProgramChangedCode as definitionProgramChangedCode,
  engineStartAddressTakenCode as definitionStartAddressTakenCode, engineStarterValueCode as definitionStarterValueCode,
} from "@bpmn-lean/engine-api";

/**
 * `registered`, or the engine's refusal for good (the population's code, or an integrity failure of the stored version).
 * Three answers decide nothing about the version: `notTaken`, for which the population had no room at that moment,
 * `undecided`, which an operator or another deployment ends, and never waiting alone, and `calledUnfit`, which another deployment of
 * a process that it calls ends.
 */
export type DefinitionVersionRegistrationResult =
  | Readonly<{ status: EngineDeploymentStatus.Registered; registered: RegisteredDefinition }>
  | Readonly<{
      status: EngineDeploymentStatus.Refused | EngineDeploymentStatus.Undecided | EngineDeploymentStatus.Unproducible |
        EngineDeploymentStatus.CalledUnfit | EngineDeploymentStatus.IntegrityFailure;
      failure: Readonly<{ code: string; evidence: string }>;
    }>
  | Readonly<{ status: EngineDeploymentStatus.NotTaken; code: string }>
  | Readonly<{ status: EngineDeploymentStatus.Passed; by: number }>;

/**
 * Registers a deployed definition version with the engine, which every start of the version and every publication to
 * it needs (`definition-not-deployed` otherwise); a repeated registration answers as the first.
 */
export interface DefinitionVersionRegistrar {
  registerDefinitionVersion(request: DefinitionVersionRegistrationRequest): Promise<DefinitionVersionRegistrationResult>;
  /** What the engine registered so far, whether its caller knows of it or not; what gives no answer before `sendBeforeEpochMs` is thrown. */
  registeredVersions(sendBeforeEpochMs: number): Promise<RegisteredDefinitionVersions>;
  /** What the engine recorded for one version, `null` where it has no record of it; without an answer in time as above. */
  recordedVersion(version: NumberedDefinition, sendBeforeEpochMs: number): Promise<RecordedDefinitionVersion | null>;
}

export interface DefinitionCompiler {
  compileDefinition(request: DefinitionCompilationRequest): Promise<DefinitionCompilationResult>;
  /**
   * What the engine tells the author of a source, without checking whether it accepts it, so no busy or slow check keeps it back.
   * `null` where it cannot read the source under its profile and limits, which asking again does not change. Of a stored `version` it
   * also tells whether the engine holds it otherwise, unless the engine does not say so within a second.
   */
  readDefinitionNotices(request: DefinitionCompilationRequest, version?: number): Promise<DefinitionNoticesReading | null>;
}

export interface DefinitionVersionStarter {
  prepareDefinitionVersion(request: DefinitionVersionStartRequest): Promise<DefinitionStartPreparationResult>;
  /** Compiles and checks a start prepared earlier and sends nothing; its `send` does nothing but send. */
  readyDefinitionVersionStart(request: PreparedDefinitionVersionStartRequest): Promise<DefinitionStartReadiness>;
  describeDefinitionVersionStart(request: DefinitionVersionStartDescriptionRequest): Promise<DefinitionStartDescriptionResult>;
  startDefinitionVersion(request: DefinitionVersionStartRequest): Promise<DefinitionStartResult>;
}

export type BpmnEngineGatewayOptions = GatewayLimits & Readonly<{
  host: EngineHost;
  profileRelations: ProfileRelations;
}>;

export class BpmnEngineGateway implements DefinitionCompiler, DefinitionVersionRegistrar, DefinitionVersionStarter {
  readonly #context: GatewayContext;
  readonly #registered: RegisteredVersions;

  constructor(options: BpmnEngineGatewayOptions) {
    this.#context = gatewayContext(options, options.host, options.profileRelations);
    this.#registered = new RegisteredVersions(options.host);
  }

  registeredVersions(sendBeforeEpochMs: number): Promise<RegisteredDefinitionVersions> {
    return this.#registered.all(sendBeforeEpochMs);
  }

  recordedVersion(version: NumberedDefinition, sendBeforeEpochMs: number): Promise<RecordedDefinitionVersion | null> {
    return recordedVersion(this.#context.host, version, sendBeforeEpochMs);
  }

  async compileDefinition(request: DefinitionCompilationRequest): Promise<DefinitionCompilationResult> {
    const profile = resolveProfile(this.#context, request.semanticProfile);
    const bytes = Uint8Array.from(request.bytes);
    if (profile === null) {
      return rejectedCompilation({
        kind: "bpmnSource", id: request.sourceId, sha256: "", byteLength: bytes.byteLength, declaredEncoding: null, decodedAs: null,
      },
        { code: unknownProfileCode, element: null, evidence: `The profile catalog does not hold ${request.semanticProfile}.` });
    }
    // Product 2 compiles a source to deploy it, so the population's registered deployments classify a Call refusal.
    return platformCompilationResult(await compileDefinitionForDeployment({ ...this.#compilationRequest(request, profile), host: this.#context.host }));
  }

  async readDefinitionNotices(request: DefinitionCompilationRequest, version?: number): Promise<DefinitionNoticesReading | null> {
    const profile = resolveProfile(this.#context, request.semanticProfile);
    if (profile === null) return null;
    const read = await readDefinitionNotices(this.#compilationRequest(request, profile));
    if (!("notices" in read)) return null;
    const isOtherwise = version !== undefined && await this.#isRegisteredOtherwise(read.compiled, version);
    return { notices: [...read.notices, ...contentNotices(read.compiled.compilation)], userTasks: read.userTasks.map(definitionUserTask), historyDays: read.compiled.compilation.historyTimeToLive, declared: read.declaredProcesses, messageNames: startMessageNames(read.compiled.compilation.capabilities), ...(isOtherwise ? { isRegisteredOtherwise: true } : {}) };
  }

  /** `false` also where the engine does not say it in time: the notices are not kept back for it. */
  async #isRegisteredOtherwise(compiled: Parameters<typeof registeredOtherwise>[1], version: number): Promise<boolean> {
    const { promise: late, resolve } = Promise.withResolvers<null>();
    const timer = setTimeout(resolve, registrationAskedMs, null);
    try {
      return await Promise.race([registeredOtherwise(this.#context.host, compiled, version).catch(() => null), late]) === true;
    } finally {
      clearTimeout(timer);
    }
  }

  async registerDefinitionVersion(request: DefinitionVersionRegistrationRequest): Promise<DefinitionVersionRegistrationResult> {
    const profile = resolveProfile(this.#context, request.semanticProfile);
    if (profile === null) {
      return { status: EngineDeploymentStatus.Undecided, failure: { code: unknownProfileCode,
        evidence: `The profile catalog does not hold ${request.semanticProfile}.` } };
    }
    const result = await registerEngineDeployment({
      host: this.#context.host,
      bytes: request.bytes,
      sourceId: request.sourceId,
      expectedSha256: request.expectedSha256,
      profile,
      sourceOverlay: request.sourceOverlay ?? null,
      resources: request.resources,
      expectedProcessId: request.expectedProcessId,
      version: request.version,
      limits: this.#context.limits,
    });
    return result.status === EngineDeploymentStatus.Registered ? { status: result.status, registered: registeredDefinition(result) } : result;
  }

  async startDefinitionVersion(request: DefinitionVersionStartRequest): Promise<DefinitionStartResult> {
    return startResult(await startBpmnDefinitionVersion(this.#engineRequest(request)));
  }

  async prepareDefinitionVersion(request: DefinitionVersionStartRequest): Promise<DefinitionStartPreparationResult> {
    const result = await prepareBpmnDefinitionVersionStart(this.#engineRequest(request));
    if (result.status !== EngineDefinitionStartStatus.Admitted) return platformStart(result);
    const { locator, definition, source, ...admitted } = result;
    return {
      ...admitted,
      source: platformSource(source),
      definition: platformIdentity(definition),
      locator: serializeEngineProcessLocator(locator),
    };
  }

  async readyDefinitionVersionStart(request: PreparedDefinitionVersionStartRequest): Promise<DefinitionStartReadiness> {
    const readiness = await readyBpmnDefinitionVersionStart({
      ...this.#engineRequest(request),
      expectedIntent: request.expectedIntent,
      deployment: request.deployment,
    });
    return readiness.status === EngineStartReadinessStatus.Ready
      ? { status: readiness.status, send: async () => startResult(await readiness.send()) }
      : readiness;
  }

  async describeDefinitionVersionStart(
    request: DefinitionVersionStartDescriptionRequest,
  ): Promise<DefinitionStartDescriptionResult> {
    const { host } = this.#context;
    const status = await describeBpmnDefinitionVersionStart({ host, processInstanceId: request.processInstanceId, expectedIntent: request.expectedIntent });
    const workflowId = engineProcessWorkflowId(host.population.population, request.processInstanceId);
    return { ...await withHolder(host, status, workflowId), ...await describedRefusal(host, status, workflowId) };
  }

  #compilationRequest(request: DefinitionCompilationRequest, profile: EngineProfile): EngineDefinitionCompilationRequest {
    return {
      bytes: Uint8Array.from(request.bytes),
      sourceId: request.sourceId,
      ...(request.expectedSha256 === undefined ? {} : { expectedSha256: request.expectedSha256 }),
      profile,
      sourceOverlay: request.sourceOverlay ?? null,
      resources: request.resources,
      limits: this.#context.limits,
    };
  }

  #engineRequest(request: DefinitionVersionStartRequest): EngineDefinitionStartRequest {
    return {
      host: this.#context.host,
      bytes: request.bytes,
      sourceId: request.sourceId,
      expectedSha256: request.expectedSha256,
      profile: storedProfile(this.#context, request.semanticProfile),
      sourceOverlay: request.sourceOverlay ?? null,
      resources: request.resources,
      expectedProcessId: request.expectedProcessId,
      version: request.version,
      processInstanceId: request.processInstanceId,
      startEventId: request.startEventId ?? null,
      businessKey: request.businessKey ?? null,
      starter: request.starter ?? null,
      initialVariables: engineBindings(request.initialVariables),
      limits: this.#context.limits,
    };
  }
}

function startResult(result: EngineDefinitionStartResult): DefinitionStartResult {
  if (!("verdict" in result)) return platformStart(result);
  const { verdict, ...refused } = result;
  return { ...platformStart(refused), ...refusedStart({ verdict }) };
}

function platformStart<R extends EngineDefinitionStartResult | EngineDefinitionStartPreparationResult>(
  result: R & Readonly<{ status: Exclude<EngineDefinitionStartStatus, EngineDefinitionStartStatus.Admitted> }>,
): PlatformStart<R> {
  return {
    ...result,
    source: platformSource(result.source),
    definition: platformIdentity(result.definition),
  } as PlatformStart<R>;
}

export type BpmnEngineGatewayRuntimeOptions = GatewayLimits & Readonly<{
  temporalAddress: string;
  /** `null` for a connection in the clear. */
  temporalTls: TemporalTls | null;
  temporalNamespace: string;
  temporalTaskQueue: string;
  temporalConnectTimeoutMs: number;
  /** `EngineHostRuntimeOptions.earlierPublicationWaitMs`. */
  earlierPublicationWaitMs?: number;
  /** The deployment's profile catalog. */
  profileRelations: ProfileRelations;
  /** What the deployment's Workers serve; a definition needing more is refused before it starts. */
  servedRequirements: EngineServedRequirements;
  /** Ends the questions about instances that a person waits for. Absent where nobody waits, as in a recovery Worker. */
  inPersonsTime?: InPersonsTime;
  /** Told why the engine host failed a read that the engine answers as unavailable. */
  reportFailure: (error: unknown) => void;
  /** Told each refused completion of a task (`BpmnProcessWorkGateway`). */
  reportRefusedCompletion: (refused: RefusedCompletion) => void;
  /**
   * The engine host to run against instead of a Temporal connection opened from the options above, such as the
   * in-process host of `@bpmn-lean/platform-engine-gateway/testing`; it must serve `temporalTaskQueue`,
   * and tells the reporter it was made with. A function makes it from the options the connection would be opened with.
   */
  engineHostRuntime?: EngineHostRuntime | ((options: EngineHostRuntimeOptions) => EngineHostRuntime);
}>;

/** Composition-facing owner of the gateway's collaborators and their shared lazy Temporal connection. */
export class BpmnEngineGatewayRuntime {
  readonly gateway: BpmnEngineGateway;
  readonly scheduleHost: BpmnDefinitionScheduleGateway;
  readonly timerStarts: BpmnTimerStartGateway;
  readonly messages: BpmnMessageGateway;
  readonly signals: BpmnSignalGateway;
  readonly messageStartHost: BpmnDefinitionMessageStartGateway;
  readonly correlatedMessageHost: BpmnDefinitionCorrelatedMessageGateway;
  readonly userTasks: BpmnDefinitionUserTaskGateway;
  readonly processWork: BpmnProcessWorkGateway;
  readonly processOperations: BpmnProcessOperationsGateway;
  readonly processExecution: BpmnProcessExecutionPublicationGateway;
  readonly processFlowNodeOccurrences: BpmnProcessFlowNodeOccurrenceGateway;
  readonly processReading: BpmnProcessReadingGateway;
  readonly #runtime: EngineHostRuntime;

  constructor(options: BpmnEngineGatewayRuntimeOptions) {
    requireNonempty(options.temporalTaskQueue, "temporalTaskQueue");
    const { engineHostRuntime: given = createEngineHostRuntime } = options;
    this.#runtime = typeof given !== "function" ? given : given({
      address: options.temporalAddress,
      tls: options.temporalTls,
      namespace: options.temporalNamespace,
      taskQueue: options.temporalTaskQueue,
      connectTimeoutMs: options.temporalConnectTimeoutMs,
      ...(options.earlierPublicationWaitMs === undefined ? {} : { earlierPublicationWaitMs: options.earlierPublicationWaitMs }),
      served: options.servedRequirements,
      reportFailure: options.reportFailure,
    });
    if (this.#runtime.host.taskQueue !== options.temporalTaskQueue) throw new TypeError("engineHostRuntime must serve temporalTaskQueue");
    const host = { ...this.#runtime.host, population: diagnosedPopulation(this.#runtime.host.population, options.reportFailure) };
    // What begins an instance is ended by nobody here: its request has an answer of its own for that, and goes on, since the same request again is safe.
    const context = gatewayContext(options, host, options.profileRelations);
    const asked = askedForPerson(host, options.inPersonsTime ?? withoutPerson);
    this.gateway = new BpmnEngineGateway({ ...options, host });
    this.scheduleHost = new BpmnDefinitionScheduleGateway(context);
    this.timerStarts = new BpmnTimerStartGateway(host);
    this.messages = new BpmnMessageGateway(host);
    this.signals = new BpmnSignalGateway(host);
    this.messageStartHost = new BpmnDefinitionMessageStartGateway(context);
    this.correlatedMessageHost = new BpmnDefinitionCorrelatedMessageGateway(context);
    this.userTasks = new BpmnDefinitionUserTaskGateway(context);
    this.processWork = new BpmnProcessWorkGateway(asked, options.reportRefusedCompletion);
    this.processOperations = new BpmnProcessOperationsGateway(asked);
    this.processExecution = new BpmnProcessExecutionPublicationGateway(asked);
    this.processFlowNodeOccurrences = new BpmnProcessFlowNodeOccurrenceGateway(asked);
    this.processReading = new BpmnProcessReadingGateway(asked);
  }

  /** The engine population this runtime serves, named by its Task Queue; it scopes every process-instance address. */
  get population(): string {
    return this.#runtime.host.population.population;
  }

  /** Proves the shared lazy Temporal connection before this runtime is declared ready. */
  ensureConnected(): Promise<void> {
    return this.#runtime.ensureConnected();
  }

  close(): Promise<void> {
    return this.#runtime.close();
  }
}

export function createBpmnEngineGatewayRuntime(options: BpmnEngineGatewayRuntimeOptions): BpmnEngineGatewayRuntime {
  return new BpmnEngineGatewayRuntime(options);
}

export {
  engineTimerSchedule,
  mapDefinitionStartCapabilities,
  sameStartCapabilities,
  startMessageNames,
  unaddressableMessageStartCode,
  type DefinitionMessageStartCapability,
  type DefinitionOperationMessageChannel,
  type DefinitionStartCapabilities,
  type DefinitionTimerStartCapability,
  type StartCapabilityMapping,
} from "./definition-capabilities.js";
export * from "./definition-correlated-message-host.js";
export {
  BpmnDefinitionMessageStartGateway,
  DefinitionMessageStartDescriptionStatus,
  DefinitionMessageStartStatus,
  type DefinitionMessageStartDescribeRequest,
  type DefinitionMessageStartDescriptionResult,
  type DefinitionMessageStartHost,
  type DefinitionMessageStartIntent,
  type DefinitionMessageStartPreparationResult,
  type DefinitionMessageStartReadinessRequest,
  type DefinitionMessageStartRequest,
  type DefinitionMessageStartResult,
} from "./definition-message-start-gateway.js";
export {
  definitionScheduleHostId,
  type DefinitionSchedulePublicReference,
} from "./definition-schedule-address.js";
export {
  definitionStartProcessInstanceId,
  type DefinitionStartPublicReference,
} from "./definition-start-address.js";
export {
  BpmnDefinitionScheduleGateway,
  DefinitionScheduleHostPhase,
  type DefinitionScheduleHost,
  type DefinitionScheduleHostRequest,
  type DefinitionScheduleHostResult,
  type DefinitionTimerOccurrence,
  type DefinitionTimerOccurrencesRequest,
  type DefinitionTimerOccurrencesResult,
  type DefinitionTimerStartRequest,
  type DefinitionScheduleValidationRequest,
  type DefinitionScheduleValidationResult,
} from "./definition-schedule-gateway.js";
export { BpmnDefinitionUserTaskGateway, type DefinitionUserTask, type DefinitionUserTasksRequest } from "./user-task-gateway.js";
export {
  BpmnTimerStartGateway,
  type DefinitionTimer,
  type DefinitionTimerAnswer,
  type DefinitionTimerHost,
  type DefinitionTimerOrder,
} from "./timer-start-gateway.js";
export { BpmnMessageGateway, messageCommandId, type MessageHost, type MessageSending } from "./message-gateway.js";
export { BpmnSignalGateway } from "./signal-gateway.js";
export { engineRefusalReason } from "./refusal-reason.js";
export { TemporalSettingsError, readTemporalTls, type TemporalTls } from "@bpmn-lean/engine-api";
export {
  decodeEngineDeployment,
  engineDeploymentEnvironmentVariable,
  engineDeploymentRuntimeOptions,
  EngineDeploymentError,
  readEngineDeploymentEnvironment,
  type EngineDeployment,
} from "./engine-deployment.js";
export {
  engineDefinitionIdentity,
  gatewayContext,
  platformSource,
  type GatewayContext,
  type GatewayLimits,
} from "./gateway-context.js";
export {
  messageStartPublicationCommandId,
  messageStartPublicationProcessInstanceId,
  messageStartPublicationWorkflowId,
} from "./message-start-publication-address.js";
export type { ProcessCommandOutcome, ProcessCommandResult } from "./process-command-result.js";
export {
  BpmnProcessOperationsGateway,
  ProcessIncidentObservationStatus,
  processHeldStep,
  processIncident,
  type ProcessCancellationRequest,
  type ProcessCancellationResult,
  type ProcessHeldStepReleaseRequest,
  type ProcessIncident,
  type ProcessIncidentId,
  type ProcessIncidentObservationRequest,
  type ProcessIncidentObservationResult,
  type ProcessIncidentOperationRequest,
  type ProcessIncidentOperationResult,
  type ProcessIncidentOperationStimulus,
  type SerializedProcessOperationsLocator,
} from "./process-operations-gateway.js";
export {
  BpmnProcessExecutionPublicationGateway,
  BpmnProcessFlowNodeOccurrenceGateway,
  type ProcessExecutionPublicationObservationResult,
  type ProcessFlowNodeOccurrenceObservationResult,
  type ProcessPublicationObservationRequest,
  type SerializedProcessPublicationLocator,
} from "./process-publication-gateway.js";
export { BpmnProcessReadingGateway, type ProcessReading } from "./process-reading-gateway.js";
export {
  BpmnProcessWorkGateway,
  ProcessWorkDetailStatus,
  ProcessWorkObservationStatus,
  processWorkTask,
  type ProcessWorkCompletionRequest,
  type ProcessWorkCompletionResult,
  type ProcessWorkCompletionValue,
  type ProcessWorkDetailRequest,
  type ProcessWorkDetailResult,
  type ProcessWorkObservationRequest,
  type ProcessWorkObservationResult,
  type ProcessWorkTask,
  type RefusedCompletion,
  type SerializedProcessWorkLocator,
} from "./process-work-gateway.js";
