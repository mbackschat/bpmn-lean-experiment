import type { DefinitionResourceSelection, DefinitionSourceOverlaySelection, HeldDefinition } from "@bpmn-lean/platform-engine-gateway";
import type { FailureReport } from "@bpmn-lean/platform-recovery-runtime";
import type {
  MessageStartPublication,
  PutMessageStartPublicationRequest,
  EngineRefusal,
} from "@bpmn-lean/platform-contracts";

import type {
  DefinitionMessageStartCapability,
  DefinitionMetadata,
  DefinitionRepository,
  DefinitionStartCapabilities,
  ExactArtifactStore,
  HeldStartAddress,
} from "./contracts.js";
import type {
  ProcessWorkLocatorFactory,
} from "./confirmed-process-instance-contracts.js";
import type {
  ConfirmedProcessInstancePublicationService,
} from "./confirmed-process-instance-publication-service.js";
import type { UnsentStarts } from "./unsent-starts.js";

export const MessageStartPublicationState = {
  Reserved: "reserved",
  Starting: "starting",
  Accepted: "accepted",
  Indeterminate: "indeterminate",
  IntegrityFailure: "integrityFailure",
  /** The engine holds another start at the address. The row is no publication, and one proven to be that start takes its place. */
  AddressTaken: "addressTaken",
} as const;

export type MessageStartPublicationState =
  typeof MessageStartPublicationState[keyof typeof MessageStartPublicationState];

export type MessageStartPublicationPrivateIdentity = Readonly<{
  processInstanceId: string;
  commandId: string;
  workflowId: string;
}>;

export type MessageStartPublicationIntent = Readonly<{
  protocol: string;
  intentSha256: string;
}>;

export type NewMessageStartPublicationRecord = Readonly<{
  publicationId: string;
  definition: DefinitionMetadata;
  messageStart: DefinitionMessageStartCapability;
  businessKey?: string;
  /** The name of the person or program that sent this start, which the engine is not told; none where it is not known. */
  startedBy?: string;
  identity: MessageStartPublicationPrivateIdentity;
  intent: MessageStartPublicationIntent;
}>;

export type MessageStartPublicationRecord =
  NewMessageStartPublicationRecord & Readonly<{
    state: MessageStartPublicationState;
  }>;

export type MessageStartPublicationReservation = Readonly<{
  inserted: boolean;
  record: MessageStartPublicationRecord;
}>;

/** Atomic publication persistence operations; no call may span a host await. */
export interface MessageStartPublicationRepository {
  reserve(
    record: NewMessageStartPublicationRecord,
  ): Promise<MessageStartPublicationReservation>;
  get(publicationId: string): Promise<MessageStartPublicationRecord | null>;
  /**
   * The publication IDs of the open rows, so that one that does not decode is found and reported by itself; an ID that
   * itself cannot be read goes to `reportUnreadable`.
   */
  listForReconciliation(reportUnreadable: (error: unknown) => void): Promise<ReadonlyArray<string>>;
  /** Moves the row only while it is exactly `judged`, whose every field its caller may have relied on; `null` when it is another. */
  compareAndSet(
    judged: MessageStartPublicationRecord,
    next: MessageStartPublicationState,
  ): Promise<MessageStartPublicationRecord | null>;
  /**
   * Puts `held`, a start the engine confirmed under its address, as `accepted` in the place of `judged`, which is not `accepted`,
   * while the row is exactly that; `null` when it is another.
   */
  takeOver(
    judged: MessageStartPublicationRecord,
    held: NewMessageStartPublicationRecord,
  ): Promise<MessageStartPublicationRecord | null>;
}

export type MessageStartPublicationIdentityPolicy = Readonly<{
  processInstanceId: (publicationId: string) => string;
  commandId: (publicationId: string) => string;
  workflowId: (processInstanceId: string) => string;
}>;

export type MessageStartPublicationHostRequest = Readonly<{
  bytes: Uint8Array;
  sourceOverlay?: DefinitionSourceOverlaySelection | null;
  resources: ReadonlyArray<DefinitionResourceSelection>;
  definition: Readonly<{
    processId: string;
    version: number;
    source: Readonly<{
      id: string;
      sha256: string;
      byteLength: number;
    }>;
    semanticProfile: string;
    startCapabilities: DefinitionStartCapabilities;
  }>;
  messageStart: DefinitionMessageStartCapability;
  businessKey?: string;
  starter?: string;
  processInstanceId: string;
  commandId: string;
  workflowId: string;
}>;

export type MessageStartPublicationPreparationResult =
  | Readonly<{
      status: "admitted";
      intent: MessageStartPublicationIntent;
    }>
  | Readonly<{
      status: "rejected" | "integrityFailure";
      evidence: string;
    }>;

export type MessageStartPublicationHostStartResult =
  /** `found`: as of a direct start (`DirectProcessInstanceDispatchResult`). */
  | Readonly<{ status: "started"; found?: true }>
  | Readonly<{ status: "addressTaken" }>
  | Readonly<{
      status: "rejected" | "integrityFailure";
      evidence: string;
      /** As of a direct start (`DirectProcessInstanceDispatchResult`). */
      refusal?: EngineRefusal | null;
    }>;

/**
 * `send` does nothing but send the start. `undecided` names what the deployment, and not the publication, keeps back, so a
 * stored row stays `reserved`; the other refusals are ones the engine would meet again.
 */
export type MessageStartPublicationReadiness =
  | Readonly<{ status: "ready"; send: () => Promise<MessageStartPublicationHostStartResult> }>
  | Readonly<{
      status: "undecided" | "rejected" | "integrityFailure";
      failure: Readonly<{ code: string; evidence: string }>;
    }>;

/**
 * `matching` only once the retained start committed; before its verdict it is `pending`, and ended uncommitted `notCommitted`.
 * It is `failing` while the engine fails again and again to carry the instance on, which says nothing of its verdict.
 */
export type MessageStartPublicationDescriptionResult = Readonly<{
  status: "matching" | "pending" | "failing" | "notCommitted" | "missing" | "divergent" | "unavailable";
  /** With `divergent` alone: the version the start at the address runs, where it retained one. */
  held?: HeldDefinition;
  /** With `notCommitted` alone: why the engine refused the start, `null` where its chain does not tell. */
  refusal?: EngineRefusal | null;
}>;

/**
 * Closed, handle-free Product 1 host capability consumed by the publication lifecycle. Its members are properties, not
 * methods, so their parameters are checked contravariantly: a host requiring a field this request lacks fails to type
 * instead of reading `undefined`.
 */
export interface MessageStartPublicationHost {
  readonly prepare: (
    request: MessageStartPublicationHostRequest,
  ) => Promise<MessageStartPublicationPreparationResult>;
  /**
   * Compiles the start `expectedIntent` was prepared for, finds the registration it runs under and sends nothing. A
   * stored publication is dispatched once only, so whatever can fail without having sent it fails here.
   */
  readonly ready: (
    request: MessageStartPublicationHostRequest & Readonly<{ expectedIntent: MessageStartPublicationIntent }>,
  ) => Promise<MessageStartPublicationReadiness>;
  /** Without an intent it tells only whether the address is free: `missing` says so, and `divergent` is any start there. */
  readonly describe: (request: Readonly<{
    workflowId: string;
    expectedIntent: MessageStartPublicationIntent | null;
  }>) => Promise<MessageStartPublicationDescriptionResult>;
}

export type MessageStartPublicationServiceDependencies = Readonly<{
  artifacts: ExactArtifactStore;
  definitions: DefinitionRepository;
  publications: MessageStartPublicationRepository;
  host: MessageStartPublicationHost;
  identities: MessageStartPublicationIdentityPolicy;
  confirmedInstances: ConfirmedProcessInstancePublicationService;
  locators: ProcessWorkLocatorFactory;
  /** Told why a sent start had no answer, after which the engine is asked what became of it. */
  reportFailure: FailureReport;
  /** Told of each publication that stays stored and unsent, or may, where nothing else finds it by its row. */
  unsent?: Pick<UnsentStarts, "add">;
}>;

export type PutMessageStartPublicationResult = Readonly<{
  created: boolean;
  publication: MessageStartPublication;
}>;

export class MessageStartPublicationConflictError extends Error {
  readonly held: HeldStartAddress;

  constructor(held: HeldStartAddress) {
    super("publication identity is already bound to another immutable request");
    this.name = "MessageStartPublicationConflictError";
    this.held = held;
  }
}

/** The engine took the start of `record` and refused it, so that nothing runs; its row ends as `integrityFailure`. */
export class MessageStartPublicationRefusedError extends Error {
  readonly record: NewMessageStartPublicationRecord;
  readonly refusal: EngineRefusal | null;

  constructor(record: NewMessageStartPublicationRecord, refusal: EngineRefusal | null) {
    super(`the engine refused the start of publication ${record.publicationId}: ${refusal === null ? "its reason is no longer known" : `${refusal.outcome} ${refusal.code ?? ""}`.trimEnd()}`);
    this.name = "MessageStartPublicationRefusedError";
    this.record = record;
    this.refusal = refusal;
  }
}

export class MessageStartPublicationIntegrityError extends Error {
  constructor(message: string) {
    super(message);
    this.name = "MessageStartPublicationIntegrityError";
  }
}

export class MessageStartPublicationNotFoundError extends Error {
  readonly definition: PutMessageStartPublicationRequest["definition"];

  constructor(definition: PutMessageStartPublicationRequest["definition"]) {
    super(`definition ${definition.processId}/${definition.version} was not found`);
    this.name = "MessageStartPublicationNotFoundError";
    this.definition = { ...definition };
  }
}

export class MessageStartPublicationValidationError extends Error {
  constructor(message: string) {
    super(message);
    this.name = "MessageStartPublicationValidationError";
  }
}

/**
 * The engine does not hold the version's registration, so nothing was reserved: the same publication succeeds once the
 * version is registered, and never for a version the engine refused.
 */
export class MessageStartPublicationUnregisteredError extends Error {
  constructor() {
    super("The engine does not hold the definition version's registration.");
    this.name = "MessageStartPublicationUnregisteredError";
  }
}

/**
 * The program sent for the version is not the registered one, so nothing was reserved: only a new version can start. The
 * message is the engine's, which alone knows whether it compiles otherwise since or was sent other DMN files.
 */
export class MessageStartPublicationProgramChangedError extends Error {
  constructor(evidence: string) {
    super(evidence);
    this.name = "MessageStartPublicationProgramChangedError";
  }
}

/** A look at a publication that is not stored, while this process works on a request for it: no failure, and no proof that there is none. */
export class MessageStartPublicationUnderWayError extends Error {
  constructor() {
    super("a request for this Message Start publication is still under way");
    this.name = "MessageStartPublicationUnderWayError";
  }
}

export class MessageStartPublicationDeliveryUnavailableError extends Error {
  constructor() {
    super("Message Start publication delivery evidence is unavailable");
    this.name = "MessageStartPublicationDeliveryUnavailableError";
  }
}
