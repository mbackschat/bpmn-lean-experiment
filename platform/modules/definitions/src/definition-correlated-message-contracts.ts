import type {
  DefinitionCorrelatedMessageCapabilities,
  DefinitionCorrelatedMessagePublication,
  PutDefinitionCorrelatedMessagePublicationRequest,
} from "@bpmn-lean/platform-contracts";
import type {
  DefinitionCorrelatedMessageHost,
} from "@bpmn-lean/platform-engine-gateway";

import type {
  DefinitionReference,
  DefinitionRepository,
  ExactArtifactStore,
} from "./contracts.js";

export type DefinitionCorrelatedMessagePublishCommand = PutDefinitionCorrelatedMessagePublicationRequest & Readonly<{
  definition: DefinitionReference;
  commandId: string;
}>;

export const DefinitionCorrelatedMessagePublishStatus = {
  Resolved: "resolved",
  DefinitionNotFound: "definitionNotFound",
  CapabilityNotFound: "capabilityNotFound",
  IdentityConflict: "identityConflict",
} as const;

export type DefinitionCorrelatedMessagePublishStatus =
  typeof DefinitionCorrelatedMessagePublishStatus[
    keyof typeof DefinitionCorrelatedMessagePublishStatus
  ];

export type DefinitionCorrelatedMessagePublishResult =
  | Readonly<{
      status: typeof DefinitionCorrelatedMessagePublishStatus.Resolved;
      publication: DefinitionCorrelatedMessagePublication;
      /** What the engine threw where nobody knows what became of the publication. It is for the log alone. */
      cause?: unknown;
    }>
  | Readonly<{
      status: typeof DefinitionCorrelatedMessagePublishStatus.DefinitionNotFound;
    }>
  | Readonly<{
      status: typeof DefinitionCorrelatedMessagePublishStatus.CapabilityNotFound;
    }>
  | Readonly<{
      status: typeof DefinitionCorrelatedMessagePublishStatus.IdentityConflict;
    }>;

export type DefinitionCorrelatedMessageServiceDependencies = Readonly<{
  repository: DefinitionRepository;
  artifacts: ExactArtifactStore;
  host: DefinitionCorrelatedMessageHost;
}>;

export interface DefinitionCorrelatedMessageOperations {
  describe(
    reference: DefinitionReference,
  ): Promise<DefinitionCorrelatedMessageCapabilities | null>;
  publish(
    command: DefinitionCorrelatedMessagePublishCommand,
  ): Promise<DefinitionCorrelatedMessagePublishResult>;
}

/**
 * Raised when the engine cannot serve correlated Messages; `code` is its stable refusal code. The request was not
 * delivered, so the caller may repeat it once the engine serves correlation.
 */
export class DefinitionCorrelatedMessageUnavailableError extends Error {
  readonly code: string;

  constructor(code: string, evidence: string) {
    super(evidence);
    this.name = "DefinitionCorrelatedMessageUnavailableError";
    this.code = code;
  }
}

/** Raised when durable definition state and reconstructed engine state disagree. */
export class DefinitionCorrelatedMessageIntegrityError extends Error {
  constructor(evidence: string, options?: ErrorOptions) {
    super(evidence, options);
    this.name = "DefinitionCorrelatedMessageIntegrityError";
  }
}
