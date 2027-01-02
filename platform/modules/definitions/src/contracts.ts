import type { NumberedProcess } from "./called-ways.js";
import type { PassOver } from "./damaged-entries.js";
import type {
  ArtifactPutRequest,
  ArtifactPutResult,
} from "@bpmn-lean/platform-artifact-store";
import type {
  DefinitionCompilationResult,
  DefinitionProcesses,
  DefinitionSourceOverlaySelection,
  RegisteredDefinition,
} from "@bpmn-lean/platform-engine-gateway";
import { DamagedEntryKind, DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import { definitionDeploymentsFullCode } from "@bpmn-lean/platform-engine-gateway";
import type {
  HumanTaskCatalogV1,
  PublicMessageStartCapability,
  PublicSourceOverlayIdentity,
  PublicTimerStart,
  EngineRefusal,
  TimerStartWish,
  PublicationDefinitionIdentity,
  StatedHistoryDays,
  VersionHistoryDays,
} from "@bpmn-lean/platform-contracts";

import type { NewTimerStart } from "./definition-timer-start-contracts.js";

export const DefinitionDeploymentStatus = {
  Deployed: "deployed",
  Rejected: "rejected",
} as const;

export type DefinitionDeploymentStatus =
  typeof DefinitionDeploymentStatus[keyof typeof DefinitionDeploymentStatus];

export type DefinitionDeploymentRequest = Readonly<{
  /** Caller-owned exact source bytes, snapshotted synchronously by `deploy`. */
  bytes: Uint8Array;
  sourceId: string;
  semanticProfile: string;
  expectedSha256: string | undefined;
  sourceOverlay?: DefinitionSourceOverlaySelection | null;
  /** The DMN files deployed with the source, whose digests `deploy` computes. */
  decisionFiles: ReadonlyArray<Readonly<{ name: string; bytes: Uint8Array }>>;
  /** Whether the version starts instances by its timer; without a choice as the version before, or as the installation is set. */
  timerStart?: TimerStartWish | null;
  /** The number of a version that the engine has and this platform lost, to store the file under it again; none makes a new version. */
  asVersion?: number | null;
}>;

export type DefinitionReference = Readonly<{
  processId: string;
  version: number;
}>;

/** `durationMs` is the delay the engine resolves for the Timer start, `null` while it resolves none. */
export type DefinitionTimerStartCapability = Readonly<{
  startEventId: string;
  durationMs: number | null;
}>;

/** The Timer start a schedule fires an occurrence of, as the version publishes it. */
export type DefinitionScheduledTimerStart = Readonly<{
  startEventId: string;
  durationMs: number | null;
}>;

export type DefinitionMessageStartCapability = PublicMessageStartCapability;

export type DefinitionStartCapabilities = Readonly<{
  messageStarts: ReadonlyArray<DefinitionMessageStartCapability>;
  timerStarts: ReadonlyArray<DefinitionTimerStartCapability>;
}>;

export type DefinitionMetadata = Readonly<{
  processId: string;
  version: number;
  source: DefinitionSourceIdentity;
  semanticProfile: string;
  startCapabilities: DefinitionStartCapabilities;
  sourceOverlay: PublicSourceOverlayIdentity | null;
}>;

export type NewDefinitionMetadata = Readonly<{
  processId: string;
  source: DefinitionSourceIdentity;
  semanticProfile: string;
  startCapabilities: DefinitionStartCapabilities;
  sourceOverlay: PublicSourceOverlayIdentity | null;
}>;

/**
 * A DMN file of a stored version, with the ids of its decisions in the file's order. It stands beside the metadata and
 * not in it: neither the engine's identity of the version nor a copy of the metadata, as a schedule or an instance keeps
 * one, names the files, so whoever compiles a stored version reads them by its process and number.
 */
export type StoredDecisionFile = Readonly<{
  name: string;
  sha256: string;
  byteLength: number;
  decisions: ReadonlyArray<string>;
}>;

/** The processes a version declares, its own first, and the ones of other files that it calls. */
export type StoredProcesses = Pick<DefinitionProcesses, "declared" | "called">;

type RejectedCompilation = Extract<
  DefinitionCompilationResult,
  { status: "rejected" }
>;

type AcceptedCompilation = Extract<
  DefinitionCompilationResult,
  { status: "accepted" }
>;

/** What the engine accepted but does not execute: answered with the deployment, stored with no version and read again from its files. */
export type DefinitionNotice = AcceptedCompilation["notices"][number];

export type DefinitionSourceIdentity = DefinitionCompilationResult["source"];
export type DefinitionDiagnostic =
  | RejectedCompilation["diagnostics"][number]
  | Readonly<{
      code: "unsupportedHumanTaskCatalog";
      element: null;
      evidence: string;
    }>;

export type DeployedDefinitionDeployment = Readonly<{
  status: typeof DefinitionDeploymentStatus.Deployed;
  source: DefinitionSourceIdentity;
  diagnostics: readonly [];
  notices: ReadonlyArray<DefinitionNotice>;
  historyDays: StatedHistoryDays;
  definition: DefinitionMetadata;
  /** The version's timer after the engine was asked; `null` for a version without one. */
  timerStart: PublicTimerStart | null;
  /** The processes in use that call an older version of one of the file's, `null` where they could not be counted. */
  callersBehind: number | null;
}>;

export type RejectedDefinitionDeployment = Readonly<{
  status: typeof DefinitionDeploymentStatus.Rejected;
  source: DefinitionSourceIdentity;
  diagnostics: ReadonlyArray<DefinitionDiagnostic>;
  definition: undefined;
}>;

export type DefinitionDeploymentResult =
  | DeployedDefinitionDeployment
  | RejectedDefinitionDeployment;

export const DefinitionVersionStartStatus = {
  Started: "started",
  /** Refused before the engine was given the start, which may be sent again. */
  Rejected: "rejected",
  /** The engine took the start and refused it: nothing runs under this identity, and nothing ever will. */
  Refused: "refused",
  NotFound: "notFound",
  Conflict: "conflict",
} as const;

export type DefinitionVersionStartStatus =
  typeof DefinitionVersionStartStatus[keyof typeof DefinitionVersionStartStatus];

export type DefinitionStartFailure = Readonly<{
  code: string;
  evidence: string;
}>;

export type DefinitionProcessInstanceIdentity = Readonly<{
  processInstanceId: string;
  definition: DefinitionMetadata;
}>;

export type StartedDefinitionVersionStart = Readonly<{
  status: typeof DefinitionVersionStartStatus.Started;
  /** Whether this request sent the start, not an earlier one of the same identity. */
  created: boolean;
  /** `false` where an instance began under this identity and its values were not kept, so that none could be compared. */
  contentCompared: boolean;
  instance: DefinitionProcessInstanceIdentity;
}>;

export type RejectedDefinitionVersionStart = Readonly<{
  status: typeof DefinitionVersionStartStatus.Rejected;
  definition: DefinitionMetadata;
  failure: DefinitionStartFailure;
}>;

export type RefusedDefinitionVersionStart = Readonly<{
  status: typeof DefinitionVersionStartStatus.Refused;
  definition: DefinitionMetadata;
  /** `null` where the engine does not tell why any more. */
  refusal: EngineRefusal | null;
}>;

export type MissingDefinitionVersionStart = Readonly<{
  status: typeof DefinitionVersionStartStatus.NotFound;
  reference: DefinitionReference;
}>;

/** What is known of the other start that holds the address of a refused one. */
export const HeldStartAddress = {
  /** It is of the same definition, or its definition is not known. */
  OtherStart: "otherStart",
  /** It was sent under the same version number while that number held another file, profile or overlay, as before a database was restored. */
  OtherDefinition: "otherDefinition",
  /** Another person sent it, so its original details are nothing that whoever asks now could send. */
  OtherPerson: "otherPerson",
  /** The engine once held it there and keeps it no longer. */
  Gone: "gone",
  /** The engine refused it: no instance runs there, and none ever does. */
  Refused: "refused",
} as const;

export type HeldStartAddress = typeof HeldStartAddress[keyof typeof HeldStartAddress];

/** The identity belongs to another start, so nothing was started. */
export type ConflictingDefinitionVersionStart = Readonly<{
  status: typeof DefinitionVersionStartStatus.Conflict;
  held: HeldStartAddress;
  reference: DefinitionReference;
}>;

export type DefinitionVersionStartResult =
  | StartedDefinitionVersionStart
  | RejectedDefinitionVersionStart
  | RefusedDefinitionVersionStart
  | MissingDefinitionVersionStart
  | ConflictingDefinitionVersionStart;

/** Exact-byte capability consumed by the definitions business workflow. */
export interface ExactArtifactStore {
  put(request: ArtifactPutRequest): Promise<ArtifactPutResult>;
  get(sha256: string): Promise<Uint8Array | null>;
}

/** Metadata capability consumed by the definitions business workflow. */
export interface DefinitionRepository {
  /** Stores a version under the number after the highest one given of its process and after `above`, the highest one used elsewhere. */
  allocateNext(
    metadata: NewDefinitionMetadata,
    humanTaskCatalog: HumanTaskCatalogV1 | null,
    decisionFiles: ReadonlyArray<StoredDecisionFile>,
    above?: number,
    timerStart?: NewTimerStart,
    /** Absent for a version of one process that calls none of another file. */
    processes?: StoredProcesses,
    /** Of the version's file; without them it counts as not read. */
    historyDays?: StatedHistoryDays,
  ): Promise<DefinitionMetadata>;
  /** Both lists tell which version cannot be read to `passOver` and go on, and fail without it. */
  listLatest(passOver?: PassOver): Promise<ReadonlyArray<DefinitionMetadata>>;
  listVersions(processId: string, passOver?: PassOver): Promise<ReadonlyArray<DefinitionMetadata>>;
  get(reference: DefinitionReference): Promise<DefinitionMetadata | null>;
  /** The DMN files of a version in the order of their names; none for a version without any, or one not stored. */
  decisionFiles(reference: DefinitionReference): Promise<ReadonlyArray<StoredDecisionFile>>;
  /**
   * For each decision of a version's files, the other processes whose newest listed version has a decision of the same id
   * in a file with another digest, by decision and then process identifier.
   */
  decisionsElsewhere(reference: DefinitionReference): Promise<ReadonlyArray<DecisionElsewhere>>;
}

export interface DefinitionEngineNames {
  /**
   * What the engine names a version by, `null` for one not stored. Nothing else of the record is read, so that damage there does not keep
   * anybody from asking the engine.
   */
  engineName(reference: DefinitionReference): Promise<PublicationDefinitionIdentity | null>;
}

export type DecisionElsewhere = Readonly<{ decision: string; processId: string; version: number }>;

/** The engine's recorded answer to registering a stored version: registered, or refused with the engine's code. */
export type DefinitionEngineRegistration =
  | Readonly<{ state: "registered" }>
  | Readonly<{ state: "refused"; code: string; /** The platform's words for a refusal of its own (`versionReplacedCode`). */ evidence?: string }>;

/** A pending version by its identity; `version` is `null` where the stored number is none a version can have. */
export type PendingDefinitionReference = Readonly<{ processId: string; version: number | null }>;

/** Why the engine did not take a version with the processes it calls as they were, in the engine's words. */
export type CallRefusal = Readonly<{ code: string; evidence: string }>;

/**
 * What a pending version declares and calls, and its `refusal` by the engine when it was last asked; `null` before, and while the version
 * waits for another one. One stored before the store kept it declares its own process alone and calls none. `unreadable` tells why a record
 * cannot be read: what it calls is unknown then, and perhaps which processes it declares besides its own.
 */
export type PendingProcesses = PendingDefinitionReference & StoredProcesses & Readonly<{ refusal: CallRefusal | null; unreadable?: DiagnosedFailure }>;

/**
 * The engine registration of stored versions. A version with no recorded answer is pending: allocated, but not yet
 * answered by the engine, because the deploy that allocated it has not reached the engine yet or failed in transport.
 * `listLatest` and `listVersions` omit a refused version, so it is never offered for a start.
 */
export interface DefinitionEngineRegistrationRepository {
  /**
   * The pending versions, of every process or of `processId` only, by process identifier and then version, one of no
   * number a version can have first (`unplacedFirst`), by identity alone, so that one that does not decode holds up its
   * own process only. It rejects when a process identifier cannot be
   * read: that version may be of any process, and the engine takes no version of a process back behind a later one.
   */
  listPendingEngineRegistrations(processId?: string): Promise<ReadonlyArray<PendingDefinitionReference>>;
  /**
   * The pending versions of every process with what they declare and call, for the order in which the engine is asked, one whose record cannot be read as well. One
   * whose process identifier cannot be read is told to `passOver`, for a page or a deployment; without it, as for that order, it rejects like the list above.
   */
  pendingProcesses(passOver?: PassOver): Promise<ReadonlyArray<PendingProcesses>>;
  /**
   * The newest version of one of the processes `declared` of a pending version, where it came with another file saved after it (`saved_order`);
   * `null` for none. A version from before the platform kept that order counts as saved before every other, and two such stand in none.
   */
  replacingFile(reference: DefinitionReference, declared: readonly string[]): Promise<StoredFileProcess | null>;
  /** Keeps why the engine did not take a pending version for its calls, or that there is no such reason any more. */
  recordCallRefusal(reference: DefinitionReference, refusal: CallRefusal | null): Promise<void>;
  /** The engine's recorded answer for one version, read without any other; `null` for one pending or not stored. */
  engineRegistration(reference: DefinitionReference): Promise<DefinitionEngineRegistration | null>;
  /** Whether the engine has registered any stored version, so that the store belongs to that engine. */
  hasRegisteredVersion(): Promise<boolean>;
  /** Records the engine's answer for a stored version, with what it told of one it registered; an answer once recorded is kept. */
  recordEngineRegistration(reference: DefinitionReference, registration: DefinitionEngineRegistration, registered?: RegisteredDefinition | null): Promise<void>;
}

/** A process with the version of the file it came with. */
export type StoredFileProcess = Readonly<{ processId: string; file: DefinitionReference }>;

/**
 * A registered version with the engine's numbers of the processes of its file and the versions that its calls reach; `null` where the
 * engine lost those. `isWhole` is false for a version from before the store kept them, of which only what a later caller calls is known.
 */
export type RegisteredProcesses = Readonly<{ reference: DefinitionReference; isWhole: boolean }> & RegisteredDefinition;

/** A registered file by its processes and by what those call directly in other files; `null` where the engine lost the calls. */
export type RegisteredFile = Readonly<{ reference: DefinitionReference; declared: readonly string[]; direct: readonly NumberedProcess[] | null }>;

/** The version of a process with the engine's highest number, which calls and starts of the process use, and the file it came with. */
export type NewestProcess = NumberedProcess & Readonly<{
  /** `null` where the record of what it calls is damaged. */
  file: RegisteredFile | null;
}>;

/** A process by the engine's number that calls another, itself or through others, with the version of the file it came with. */
export type StoredCaller = NumberedProcess & Readonly<{ file: DefinitionReference }>;

/** A caller of the kind that calls and starts use. One is behind where it calls an older version than the newest of a process asked for. */
export type CallerInForce = StoredCaller & Readonly<{ isBehind: boolean }>;

/** A place in the order of the callers in force: those behind first, then by name. */
export type CallerPlace = Readonly<{ processId: string; isBehind: boolean }>;

export interface DefinitionHistoryDaysRepository {
  /** What is stored of the days of history of a version, `notRead` where a shared store has nothing of it; `null` in local mode alone, which keeps none since it deletes nothing. */
  historyDays(reference: DefinitionReference): Promise<VersionHistoryDays | null>;
}

/**
 * What registered versions call. A version from before the store kept it calls nothing, and is in an answer once a later caller calls
 * it. Only calls out of a file count as calls of a process.
 */
export interface DefinitionCallRepository {
  registeredProcesses(reference: DefinitionReference): Promise<RegisteredProcesses | null>;
  /** Those of several versions, in any order. It tells which one cannot be read to `passOver` and goes on, and fails without it. */
  registeredProcessesOf(references: readonly DefinitionReference[], passOver?: PassOver): Promise<ReadonlyArray<RegisteredProcesses>>;
  /** The newest version of each of `processIds` that has one, in any order. One whose file cannot be read is told to `passOver` and is in the answer without it. */
  newestProcesses(processIds: readonly string[], passOver?: PassOver): Promise<ReadonlyArray<NewestProcess>>;
  /** Every version in another file that the newest version of each of `processIds` reaches, each once for it. */
  reachedByNewest(processIds: readonly string[]): Promise<ReadonlyArray<Readonly<{ by: string; reached: NumberedProcess }>>>;
  /** The first `limit` callers in force of one of `called` after `after`, and how many there are in all and behind. */
  callersInForce(called: readonly string[], after: CallerPlace | null, limit: number): Promise<Readonly<{ callers: ReadonlyArray<CallerInForce>; total: number; behind: number }>>;
  /** The first `limit` of all other callers of one of `called`, by process and with later versions first, and how many there are. */
  olderCallers(called: readonly string[], limit: number, passOver?: PassOver): Promise<Readonly<{ callers: ReadonlyArray<StoredCaller>; total: number }>>;
  /** The digests of the files of those of `references` that are stored, by `versionKey`. */
  storedSources(references: readonly DefinitionReference[]): Promise<ReadonlyMap<string, string>>;
  /** The latest stored version of a process with exactly this file, whatever the engine made of it, one with a Human Task catalog before any other. */
  versionOfSource(processId: string, sourceSha256: string): Promise<DefinitionReference | null>;
}

export const versionKey = ({ processId, version }: DefinitionReference): string => JSON.stringify([processId, version]);

export type UnregisteredVersion = DefinitionReference & Readonly<{ registration: "pending" | "refused" }>;

/** The number under which an engine, named by its first Run, registered each stored version: all that an instance it began by itself tells of its version. An engine put back to an older state gives numbers out again. */
export interface DefinitionDeploymentNumberRepository {
  versionOfDeployment(engineRunId: string, deploymentId: number): Promise<DefinitionMetadata | null>;
  /** Records a number for a stored version, in the place of what was recorded for either. */
  recordDeployment(engineRunId: string, reference: DefinitionReference, deploymentId: number): Promise<void>;
  forgetDeployment(engineRunId: string, reference: DefinitionReference): Promise<void>;
  /** A stored version with this file that the engine did not register, one it may still answer for before one it refused. */
  unregisteredVersion(processId: string, sourceSha256: string): Promise<UnregisteredVersion | null>;
}

export type StoredNumbers = Readonly<{ all: ReadonlySet<number>; refused: ReadonlySet<number> }>;

/** The numbers of a process's stored versions, and the way back for one that the store lost, as a restored one did. */
export interface DefinitionNumberRepository {
  /** Every number stored, a pending and a refused version's too, but none that no version can have, and which of them the engine refused. */
  storedNumbers(processId: string): Promise<StoredNumbers>;
  /** Stores a version under `version`, or answers `null` where one is stored under it. */
  allocateAt(
    metadata: NewDefinitionMetadata,
    humanTaskCatalog: HumanTaskCatalogV1 | null,
    decisionFiles: ReadonlyArray<StoredDecisionFile>,
    version: number,
    timerStart?: NewTimerStart,
    processes?: StoredProcesses,
    historyDays?: StatedHistoryDays,
  ): Promise<DefinitionMetadata | null>;
}

/** Exact source-bound catalog lookup consumed by Product 2 Work. */
export interface HumanTaskCatalogRepository {
  getHumanTaskCatalog(
    reference: DefinitionReference,
  ): Promise<HumanTaskCatalogV1 | null>;
}

/** Raised when a stored file of a version is missing or is not the one that was deployed. The log names the version and the file. */
export class DefinitionArtifactIntegrityError extends DiagnosedFailure {
  readonly definition: DefinitionReference;
  readonly sourceSha256: string;
  readonly expectedByteLength: number | null;
  readonly actualByteLength: number | null;
  /** What was found, in words for a stored record; the message is the operator's. */
  readonly evidence: string;

  constructor(
    definition: DefinitionReference,
    sourceSha256: string,
    lengths: Readonly<{
      expected: number;
      actual: number;
    }> | null = null,
  ) {
    super(FailureDiagnosis.DefinitionFileDamaged, {
      entry: { kind: DamagedEntryKind.DefinitionFile, processId: definition.processId, version: definition.version, sha256: sourceSha256 },
    });
    this.evidence = lengths === null
      ? `definition ${definition.processId}/${definition.version} references missing artifact ${sourceSha256}`
      : `definition ${definition.processId}/${definition.version} artifact ${sourceSha256} has ${lengths.actual} bytes instead of ${lengths.expected}`;
    this.name = "DefinitionArtifactIntegrityError";
    this.definition = { processId: definition.processId, version: definition.version };
    this.sourceSha256 = sourceSha256;
    this.expectedByteLength = lengths?.expected ?? null;
    this.actualByteLength = lengths?.actual ?? null;
  }
}

/** Raised when engine start does not preserve the selected stored definition binding. */
export class DefinitionStartIntegrityError extends Error {
  readonly definition: DefinitionReference;

  constructor(definition: DefinitionReference, options?: ErrorOptions) {
    super(
      `definition ${definition.processId}/${definition.version} did not remain identity-bound during start`,
      options,
    );
    this.name = "DefinitionStartIntegrityError";
    this.definition = { processId: definition.processId, version: definition.version };
  }
}

/** Raised for a start whose outcome nobody knows yet: its row is open, or the engine gave no answer about its address. */
export class DefinitionStartUndecidedError extends Error {
  constructor(definition: DefinitionReference, options?: ErrorOptions) {
    super(`the outcome of a start of definition ${definition.processId}/${definition.version} is open`, options);
    this.name = "DefinitionStartUndecidedError";
  }
}

/** What is known of a start that the engine did not get from this request, by what was looked up after that failed. */
export const KeptBackStart = {
  /** Its row is stored and nobody has sent it. */
  Unsent: "unsent",
  /** Neither the platform nor the engine holds a start of its identity. */
  None: "none",
  /** This request stored and sent nothing, and whether an earlier one of its identity did is not known. */
  Unknown: "unknown",
} as const;
export type KeptBackStart = typeof KeptBackStart[keyof typeof KeptBackStart];

/**
 * Raised for a direct start, a Message start or a planned date that the engine did not get, because of something that only whoever runs
 * the platform ends, which `cause` tells.
 */
export class StartKeptBackError extends Error {
  readonly start: KeptBackStart;

  constructor(start: KeptBackStart, cause: unknown) {
    super("the engine takes no start before an operator acts", { cause });
    this.name = "StartKeptBackError";
    this.start = start;
  }
}

/** Raised for a start that stays open because the engine took it and fails again and again to carry its instance on. */
export class DefinitionStartFailingError extends Error {
  constructor(definition: DefinitionReference, options?: ErrorOptions) {
    super(`the engine fails again and again at a start of definition ${definition.processId}/${definition.version}`, options);
    this.name = "DefinitionStartFailingError";
  }
}

/**
 * Raised after a version was stored when the engine refused it for good with `code`: the refusal is recorded, no listing
 * offers the version, and every start of it and publication to it is the engine's `definition-not-deployed`.
 */
export class DefinitionEngineRegistrationError extends Error {
  readonly definition: DefinitionReference;
  readonly code: string;

  /** The platform's words for a refusal of its own. */
  readonly evidence: string | null;

  constructor(definition: DefinitionReference, code: string, evidence: string | null = null) {
    super(`definition ${definition.processId}/${definition.version} was not registered with the engine: ${code}`,
      code === definitionDeploymentsFullCode ? { cause: new DiagnosedFailure(FailureDiagnosis.EngineDeploymentsFull) } : undefined);
    this.name = "DefinitionEngineRegistrationError";
    this.definition = { processId: definition.processId, version: definition.version };
    this.code = code;
    this.evidence = evidence;
  }
}

/**
 * Raised when the engine had no room for a registration at that moment (`code`). It decides nothing about the version,
 * which stays pending, with every later version of its process, until the engine takes a repeated registration.
 */
export class DefinitionRegistrationNotTakenError extends Error {
  readonly definition: DefinitionReference;
  readonly code: string;

  constructor(definition: DefinitionReference, code: string) {
    super(`the engine could not register definition ${definition.processId}/${definition.version} at that moment: ${code}`);
    this.name = "DefinitionRegistrationNotTakenError";
    this.definition = { processId: definition.processId, version: definition.version };
    this.code = code;
  }
}

/**
 * Raised when the engine refused a registration (`code`) for this deployment's settings, for what the population held or
 * for its own reading limits. It decides nothing about the version, whose earlier sending may be registering meanwhile:
 * the version stays pending, with every later version of its process, until a repeated registration is answered. Waiting
 * does not end it, so the message tells the operator what does.
 */
export class DefinitionRegistrationUndecidedError extends DiagnosedFailure {
  readonly definition: DefinitionReference;
  readonly code: string;
  /** What the engine says of a Message name that no further process may begin with, where that is the cause: whoever deploys ends it, and not the operator. */
  readonly startersFull: string | null;

  constructor(definition: DefinitionReference, code: string, diagnosis: FailureDiagnosis, startersFull: string | null = null) {
    super(diagnosis);
    this.name = "DefinitionRegistrationUndecidedError";
    this.definition = { processId: definition.processId, version: definition.version };
    this.code = code;
    this.startersFull = startersFull;
  }
}

/** Raised for a pending version whose stored row cannot be read or names nothing a registration can, past which no later one of its process may register. */
export class PendingVersionUnreadableError extends Error {
  /** `damaged` names the version. */
  constructor(damaged: DiagnosedFailure) {
    super(damaged.cause instanceof Error ? damaged.cause.message : damaged.message, { cause: damaged });
    this.name = "PendingVersionUnreadableError";
  }
}

/** What keeps the engine from taking a version for the processes it calls. */
export type UnfitCall =
  /**
   * An earlier sent file of a called process is not taken itself yet; `version` is `null` where its number is unreadable. `failure` is
   * why that one, or the one it waits for in its turn, was not taken when it was asked for just now.
   */
  | Readonly<{ kind: "pending"; called: string; by: PendingDefinitionReference; failure?: unknown }>
  /** The engine's own words for the ones it has now. */
  | (Readonly<{ kind: "refused" }> & CallRefusal);

/**
 * Raised when a version cannot be registered with the processes of other files that it calls as they are now. It decides nothing
 * about the version: a deployment of one of those can end it, and until then it is asked for again. A file saved later that contains
 * one of its processes may pass it, which then ends it (`versionReplacedCode`).
 */
export class DefinitionCallsUnfitError extends Error {
  readonly definition: DefinitionReference;
  readonly unfit: UnfitCall;

  constructor(definition: DefinitionReference, unfit: UnfitCall) {
    super(`definition ${definition.processId}/${definition.version} is not registered with the processes it calls: ` +
      (unfit.kind === "pending" ? `${unfit.called} is pending` : unfit.code));
    this.name = "DefinitionCallsUnfitError";
    this.definition = { processId: definition.processId, version: definition.version };
    this.unfit = unfit;
  }
}

/** The recorded end of a pending version one of whose processes came into force with a file saved later, which would lose its place to it. */
export const versionReplacedCode = "platform.version.replaced";

/** Raised after a version was stored whose registration has no answer yet, with the reason as its cause. It stays pending and is asked for again. */
export class DefinitionVersionPendingError extends Error {
  readonly definition: DefinitionReference;

  constructor(definition: DefinitionReference, cause: unknown) {
    super(`definition ${definition.processId}/${definition.version} is stored and not registered yet: ${cause instanceof Error ? cause.message : String(cause)}`, { cause });
    this.name = "DefinitionVersionPendingError";
    this.definition = { processId: definition.processId, version: definition.version };
  }
}

/** Raised when a file was sent as the version `definition`, which the engine does not have or has with something else. */
export class DefinitionNotRestorableError extends Error {
  readonly definition: DefinitionReference;

  constructor(definition: DefinitionReference) {
    super(`the engine has no definition ${definition.processId}/${definition.version} of the file sent`);
    this.name = "DefinitionNotRestorableError";
    this.definition = { processId: definition.processId, version: definition.version };
  }
}

/** Raised when the engine did not tell which versions it has, so that no number was given and nothing stored. */
export class DefinitionEngineVersionsUntoldError extends DiagnosedFailure {
  constructor(cause: unknown) {
    super(cause instanceof DiagnosedFailure ? cause.diagnosis : FailureDiagnosis.EngineVersionsUntold, { cause });
    this.name = "DefinitionEngineVersionsUntoldError";
  }
}

/** Raised before publication when compilation changes the captured content selection. */
export class DefinitionDeploymentIntegrityError extends Error {
  constructor() {
    super("compiled definition identity differs from the captured deployment selection");
    this.name = "DefinitionDeploymentIntegrityError";
  }
}
