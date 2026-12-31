/**
 * The port Product 2's correlated Message service consumes: target-free capability discovery and publication over
 * exact admitted definition bytes, and its realization over the engine's Message publication.
 *
 * Discovery lists each operation channel and correlation key that a correlated catch of the definition waits for
 * (`correlatedChannels`) once, with the elements that do. A publication is the engine's executions-only publication on that channel to the
 * stored version's deployment, with that key as its one criterion, which the engine delivers to the one instance
 * whose key matches at delivery time. A deployment that serves no Messages answers both operations `unavailable` with
 * its host refusal code.
 */
import {
  EngineMessagePublicationMode,
  EnginePopulationCommandStatus,
  EnginePopulationResolutionKind,
  engineHostRefusalCodes,
  publishEngineMessage,
  registeredCorrelatedChannels,
  type EngineAcceptedDefinitionCompilation,
  type EngineProcessCorrelatedChannels,
  type EnginePopulationCommandAnswer,
  type EngineResourceSelection,
  type EngineSourceOverlaySelection,
} from "@bpmn-lean/engine-api";
import { messageCatchKey } from "@bpmn-lean/platform-contracts";
import type { PublicMessageCatch, PublicSourceOverlayIdentity } from "@bpmn-lean/platform-contracts";

import { calledProcessOf } from "./entry-facts.js";
import type { GatewayContext } from "./gateway-context.js";
import { recompileStoredDefinition, type StoredDefinitionVersion } from "./stored-definition.js";

type DefinitionSourceOverlaySelection = EngineSourceOverlaySelection;

export type DefinitionCorrelationIdentity = StoredDefinitionVersion & Readonly<{
  sourceOverlay?: PublicSourceOverlayIdentity | null;
}>;

export type DefinitionCorrelatedMessageCapability = Readonly<{
  /** The elements that wait for it, each named once. */
  catches: readonly [PublicMessageCatch, ...PublicMessageCatch[]];
  channel: Readonly<{
    kind: "operationMessage";
    interfaceId: string;
    interfaceOperationId: string;
    messageId: string;
  }>;
  correlationKeyId: string;
}>;

export type DefinitionCorrelatedMessagePayload = Readonly<{
  kind: "string";
  value: string;
}>;

export type DefinitionCorrelatedMessageDescribeRequest = Readonly<{
  bytes: Uint8Array;
  sourceOverlay?: DefinitionSourceOverlaySelection | null;
  /** The version's DMN files. */
  resources: readonly EngineResourceSelection[];
  definition: DefinitionCorrelationIdentity;
}>;

/** `message` is the capability the service selected from this definition's described capabilities. */
export type DefinitionCorrelatedMessagePublishRequest =
  DefinitionCorrelatedMessageDescribeRequest & Readonly<{
    message: DefinitionCorrelatedMessageCapability;
    commandId: string;
    payload: DefinitionCorrelatedMessagePayload;
  }>;

export enum DefinitionCorrelatedMessageCapabilityStatus {
  Available = "available",
  Unavailable = "unavailable",
  IntegrityFailure = "integrityFailure",
}

/** The engine cannot serve correlated Messages; `code` is its stable refusal code. */
export type DefinitionCorrelationUnavailable = Readonly<{ code: string; evidence: string }>;

export type DefinitionCorrelatedMessageCapabilityResult =
  | Readonly<{
      status: DefinitionCorrelatedMessageCapabilityStatus.Available;
      messages: readonly DefinitionCorrelatedMessageCapability[];
    }>
  | (Readonly<{ status: DefinitionCorrelatedMessageCapabilityStatus.Unavailable }> & DefinitionCorrelationUnavailable)
  | Readonly<{
      status: DefinitionCorrelatedMessageCapabilityStatus.IntegrityFailure;
      evidence: string;
    }>;

export enum DefinitionCorrelatedMessagePublicationStatus {
  Resolved = "resolved",
  CapabilityNotFound = "capabilityNotFound",
  IdentityConflict = "identityConflict",
  Unavailable = "unavailable",
  IntegrityFailure = "integrityFailure",
}

export enum DefinitionCorrelatedMessageResolutionKind {
  Semantic = "semantic",
  Capacity = "capacity",
  InfrastructureIndeterminate = "infrastructureIndeterminate",
}

export enum DefinitionCorrelatedMessageSemanticOutcomeKind {
  Committed = "committed",
  RejectedNoMatch = "rejectedNoMatch",
  RejectedAmbiguous = "rejectedAmbiguous",
}

export type DefinitionCorrelatedMessageResolution =
  | Readonly<{
      kind: DefinitionCorrelatedMessageResolutionKind.Semantic;
      commandId: string;
      ingressOrdinal: number;
      outcome:
        | { kind: DefinitionCorrelatedMessageSemanticOutcomeKind.RejectedNoMatch }
        | { kind: DefinitionCorrelatedMessageSemanticOutcomeKind.RejectedAmbiguous }
        | {
            kind: DefinitionCorrelatedMessageSemanticOutcomeKind.Committed;
            target: Readonly<{ processInstanceId: string }>;
          };
    }>
  | Readonly<{
      kind: DefinitionCorrelatedMessageResolutionKind.Capacity;
      commandId: string;
      ingressOrdinal: null;
      failure: Readonly<{
        kind: "publicationQueue" | "publicationLedger";
        measure: "count" | "canonicalBytes";
        configuredBound: number;
        observedValue: number;
      }>;
    }>
  | Readonly<{
      kind: DefinitionCorrelatedMessageResolutionKind.InfrastructureIndeterminate;
      commandId: string;
      ingressOrdinal: number | null;
      phase:
        | "ingressResolution"
        | "candidateFanout"
        | "targetDelivery"
        | "resultRecovery";
      target: null;
      failure:
        | Readonly<{ kind: "unconfirmed" }>
        | Readonly<{
            kind: "capacity";
            boundary:
              | "activityRequest"
              | "activityResult"
              | "queryResponse"
              | "continuation";
            configuredBound: number;
            observedValue: number;
          }>
        | Readonly<{
            kind: "runCapacity";
            configuredBound: number;
            observedValue: number;
          }>;
    }>
  | Readonly<{
      kind: DefinitionCorrelatedMessageResolutionKind.InfrastructureIndeterminate;
      commandId: string;
      ingressOrdinal: number | null;
      phase: "targetDelivery";
      target: Readonly<{ processInstanceId: string }>;
      failure: Readonly<{ kind: "targetInconsistent" }>;
    }>;

export type DefinitionCorrelatedMessagePublicationResult =
  | Readonly<{
      status: DefinitionCorrelatedMessagePublicationStatus.Resolved;
      resolution: DefinitionCorrelatedMessageResolution;
    }>
  | Readonly<{
      status: DefinitionCorrelatedMessagePublicationStatus.CapabilityNotFound;
    }>
  | Readonly<{
      status: DefinitionCorrelatedMessagePublicationStatus.IdentityConflict;
    }>
  | (Readonly<{ status: DefinitionCorrelatedMessagePublicationStatus.Unavailable }> & DefinitionCorrelationUnavailable)
  | Readonly<{
      status: DefinitionCorrelatedMessagePublicationStatus.IntegrityFailure;
      evidence: string;
    }>;

export interface DefinitionCorrelatedMessageHost {
  describe(
    request: DefinitionCorrelatedMessageDescribeRequest,
  ): Promise<DefinitionCorrelatedMessageCapabilityResult>;
  publish(
    request: DefinitionCorrelatedMessagePublishRequest,
  ): Promise<DefinitionCorrelatedMessagePublicationResult>;
}

const unserved: DefinitionCorrelationUnavailable = {
  code: engineHostRefusalCodes.messages,
  evidence: "The deployment does not serve Messages.",
};

/**
 * What every correlated catch waits for, an operation channel with exactly one criterion, the shape admission admits
 * (`message.correlation.channel`, `message.correlation.keys`); `null` when the engine publishes another.
 */
function correlatedMessages(processes: readonly EngineProcessCorrelatedChannels[]): DefinitionCorrelatedMessageCapability[] | null {
  const messages = new Map<string, DefinitionCorrelatedMessageCapability>();
  const waits = processes.flatMap(({ definition, channels }) => channels.map((one) => ({ ...one, called: calledProcessOf({ definition }) })));
  for (const { channel, catches, called } of waits) {
    for (const { elementId, criteria } of catches) {
      const [criterion] = criteria;
      if (channel.kind !== "operationMessage" || criterion === undefined || criteria.length !== 1) return null;
      const key = JSON.stringify([channel.interfaceId, channel.interfaceOperationId, channel.messageId, criterion.key]);
      const awaiting = { elementId, ...called };
      const known = messages.get(key)?.catches ?? [awaiting];
      messages.set(key, {
        catches: known.some((one) => messageCatchKey(one) === messageCatchKey(awaiting)) ? known : [...known, awaiting],
        channel: { ...channel },
        correlationKeyId: criterion.key,
      });
    }
  }
  return [...messages.values()];
}

function semantic(commandId: string, ingressOrdinal: number,
  outcome: Extract<DefinitionCorrelatedMessageResolution, { kind: DefinitionCorrelatedMessageResolutionKind.Semantic }>["outcome"],
): DefinitionCorrelatedMessagePublicationResult {
  return {
    status: DefinitionCorrelatedMessagePublicationStatus.Resolved,
    resolution: { kind: DefinitionCorrelatedMessageResolutionKind.Semantic, commandId, ingressOrdinal, outcome },
  };
}

function resolution(commandId: string, published: EnginePopulationCommandAnswer): DefinitionCorrelatedMessagePublicationResult {
  switch (published.status) {
    case EnginePopulationCommandStatus.IdentityConflict:
      return { status: DefinitionCorrelatedMessagePublicationStatus.IdentityConflict };
    case EnginePopulationCommandStatus.Refused:
      return { status: DefinitionCorrelatedMessagePublicationStatus.Unavailable, ...published.failure };
    case EnginePopulationCommandStatus.Resolved:
      break;
  }
  const { ingressOrdinal, resolution: answered } = published.result;
  switch (answered.kind) {
    case EnginePopulationResolutionKind.Committed:
      return semantic(commandId, ingressOrdinal, {
        kind: DefinitionCorrelatedMessageSemanticOutcomeKind.Committed,
        target: { processInstanceId: answered.target.processInstanceId },
      });
    case EnginePopulationResolutionKind.Failed:
      // The sole match refused the delivery when it rechecked it: no rematch, the target is reported.
      return {
        status: DefinitionCorrelatedMessagePublicationStatus.Resolved,
        resolution: {
          kind: DefinitionCorrelatedMessageResolutionKind.InfrastructureIndeterminate,
          commandId,
          ingressOrdinal,
          phase: "targetDelivery",
          target: { processInstanceId: answered.target.processInstanceId },
          failure: { kind: "targetInconsistent" },
        },
      };
    case EnginePopulationResolutionKind.NoMatch:
      return semantic(commandId, ingressOrdinal, { kind: DefinitionCorrelatedMessageSemanticOutcomeKind.RejectedNoMatch });
    case EnginePopulationResolutionKind.Ambiguous:
      return semantic(commandId, ingressOrdinal, { kind: DefinitionCorrelatedMessageSemanticOutcomeKind.RejectedAmbiguous });
    case EnginePopulationResolutionKind.Rejected:
    case EnginePopulationResolutionKind.Unsupported:
      return {
        status: DefinitionCorrelatedMessagePublicationStatus.IntegrityFailure,
        evidence: `The population refused the publication (${answered.kind} ${answered.code}).`,
      };
    case EnginePopulationResolutionKind.FanOut:
      return {
        status: DefinitionCorrelatedMessagePublicationStatus.IntegrityFailure,
        evidence: "An executions-only publication answered with a fan-out.",
      };
  }
}

export class BpmnDefinitionCorrelatedMessageGateway implements DefinitionCorrelatedMessageHost {
  readonly #context: GatewayContext;

  constructor(context: GatewayContext) {
    this.#context = context;
  }

  async describe(request: DefinitionCorrelatedMessageDescribeRequest): Promise<DefinitionCorrelatedMessageCapabilityResult> {
    const resolved = await recompileStoredDefinition(
      this.#context, request.bytes, request.sourceOverlay ?? null, request.resources, request.definition);
    if (resolved.kind === "integrityFailure") {
      return { status: DefinitionCorrelatedMessageCapabilityStatus.IntegrityFailure, evidence: resolved.evidence };
    }
    if (!this.#context.host.served.messages) return { status: DefinitionCorrelatedMessageCapabilityStatus.Unavailable, ...unserved };
    const messages = correlatedMessages(await this.#channels(resolved.compilation, request.definition.version));
    if (messages === null) {
      return {
        status: DefinitionCorrelatedMessageCapabilityStatus.IntegrityFailure,
        evidence: "The engine published a correlated catch outside an operation channel with one correlation key.",
      };
    }
    return { status: DefinitionCorrelatedMessageCapabilityStatus.Available, messages };
  }

  /**
   * The document tells the channels of its own processes. Of one that it calls from another file the instances run in those of this
   * version, so its channels are here and not at the called version. A version whose program Temporal lost keeps its own.
   */
  async #channels({ calledElsewhere, capabilities, definition }: EngineAcceptedDefinitionCompilation, version: number) {
    const registered = calledElsewhere.length === 0 ? null
      : await registeredCorrelatedChannels(this.#context.host, { ...definition, ref: { ...definition.ref, version } });
    return registered ?? [{ definition: null, channels: capabilities.correlatedChannels }];
  }

  async publish(request: DefinitionCorrelatedMessagePublishRequest): Promise<DefinitionCorrelatedMessagePublicationResult> {
    const resolved = await recompileStoredDefinition(
      this.#context, request.bytes, request.sourceOverlay ?? null, request.resources, request.definition);
    if (resolved.kind === "integrityFailure") {
      return { status: DefinitionCorrelatedMessagePublicationStatus.IntegrityFailure, evidence: resolved.evidence };
    }
    const messages = correlatedMessages(await this.#channels(resolved.compilation, request.definition.version)) ?? [];
    if (!messages.some((message) => message.correlationKeyId === request.message.correlationKeyId &&
        message.channel.messageId === request.message.channel.messageId &&
        message.channel.interfaceId === request.message.channel.interfaceId &&
        message.channel.interfaceOperationId === request.message.channel.interfaceOperationId)) {
      return { status: DefinitionCorrelatedMessagePublicationStatus.CapabilityNotFound };
    }
    const { ref, profile, sourceOverlay } = resolved.compilation.definition;
    // The payload is the correlation value, carried as the criterion of the catch's one key; a correlated catch writes
    // no payload (`message.correlation.output`).
    const published = await publishEngineMessage({
      host: this.#context.host,
      commandId: request.commandId,
      message: { kind: "channel", channel: { ...request.message.channel } },
      definition: { kind: "version", definition: { ref: { ...ref, version: request.definition.version }, profile, sourceOverlay } },
      criteria: [{ target: { kind: "processVariable", name: request.message.correlationKeyId }, expected: { ...request.payload } }],
      payload: null,
      variables: [],
      businessKey: null,
      mode: EngineMessagePublicationMode.ExecutionsOnly,
    });
    return resolution(request.commandId, published);
  }
}
