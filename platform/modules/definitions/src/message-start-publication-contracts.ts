import type { DefinitionDeploymentScope, DefinitionSourceOverlaySelection, DefinitionStartDeploymentRefusal } from "@bpmn-lean/platform-engine-gateway";
import type {
  MessageStartPublication,
  PutMessageStartPublicationRequest,
} from "@bpmn-lean/platform-contracts";

import type {
  DefinitionMessageStartCapability,
  DefinitionMetadata,
  DefinitionRepository,
  DefinitionStartCapabilities,
  ExactArtifactStore,
} from "./contracts.js";
import type {
  ProcessWorkLocatorFactory,
} from "./confirmed-process-instance-contracts.js";
import type {
  ConfirmedProcessInstancePublicationService,
} from "./confirmed-process-instance-publication-service.js";

export const MessageStartPublicationState = {
  Reserved: "reserved",
  Starting: "starting",
  Accepted: "accepted",
  Indeterminate: "indeterminate",
  IntegrityFailure: "integrityFailure",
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
  compareAndSet(
    publicationId: string,
    expected: MessageStartPublicationState,
    next: MessageStartPublicationState,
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
  | Readonly<{ status: "started" }>
  | Readonly<{
      status: "rejected" | "integrityFailure";
      evidence: string;
    }>;

/** `matching` only once the retained start committed; before its verdict it is `pending`, and ended uncommitted `notCommitted`. */
export type MessageStartPublicationDescriptionResult = Readonly<{
  status: "matching" | "pending" | "notCommitted" | "missing" | "divergent" | "unavailable";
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
   * The deployment the engine registered the request's definition version under, or why it starts nothing: no
   * registration, or one of another program than the version compiles to now. A stored publication is dispatched once only, so this reading, which may fail, precedes the dispatch.
   */
  readonly deployment: (
    request: MessageStartPublicationHostRequest,
  ) => Promise<DefinitionDeploymentScope | DefinitionStartDeploymentRefusal>;
  readonly start: (
    request: MessageStartPublicationHostRequest & Readonly<{
      expectedIntent: MessageStartPublicationIntent;
      deployment: DefinitionDeploymentScope;
    }>,
  ) => Promise<MessageStartPublicationHostStartResult>;
  readonly describe: (request: Readonly<{
    workflowId: string;
    expectedIntent: MessageStartPublicationIntent;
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
}>;

export type PutMessageStartPublicationResult = Readonly<{
  created: boolean;
  publication: MessageStartPublication;
}>;

export class MessageStartPublicationConflictError extends Error {
  constructor(message: string) {
    super(message);
    this.name = "MessageStartPublicationConflictError";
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
 * The engine compiles the version to another program than the registered one, so nothing was reserved: only a new
 * version of the same document can start.
 */
export class MessageStartPublicationProgramChangedError extends Error {
  constructor() {
    super("The engine compiles the definition version to another program than the registered one.");
    this.name = "MessageStartPublicationProgramChangedError";
  }
}

export class MessageStartPublicationDeliveryUnavailableError extends Error {
  constructor() {
    super("Message Start publication delivery evidence is unavailable");
    this.name = "MessageStartPublicationDeliveryUnavailableError";
  }
}
