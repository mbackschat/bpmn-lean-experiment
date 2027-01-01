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
  engineHostRefusalCodes,
  engineInstanceIdAt,
  engineKeyUnreadableCodes,
  publishEngineMessage,
  registeredCorrelatedChannels,
  type EngineAcceptedDefinitionCompilation,
  type EngineProcessCorrelatedChannels,
  type EnginePopulationCommandAnswer,
  type EngineResourceSelection,
  type EngineSourceOverlaySelection,
} from "@bpmn-lean/engine-api";
import { DefinitionCorrelatedMessageResolutionKind, DefinitionCorrelatedMessageSemanticOutcomeKind, messageCatchKey } from "@bpmn-lean/platform-contracts";
import type {
  DefinitionCorrelatedMessageOutcome, DefinitionCorrelatedMessageResolution, PublicMessageCatch, PublicSourceOverlayIdentity,
} from "@bpmn-lean/platform-contracts";

import { calledProcessOf } from "./entry-facts.js";
import type { GatewayContext } from "./gateway-context.js";
import { messageAnswer, publicCode, thrownMessageAnswer, type MetReceiver, type SettledMessage, type UnsettledMessage } from "./message-answer.js";
import { recompileStoredDefinition, type StoredDefinitionVersion } from "./stored-definition.js";

/** How long the answer to a Message waits for the name of the instance that kept it from all. */
const keylessAskedMs = 2_000;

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
  Unknown = "unknown",
  CapabilityNotFound = "capabilityNotFound",
  IdentityConflict = "identityConflict",
  Unavailable = "unavailable",
  IntegrityFailure = "integrityFailure",
}

export type DefinitionCorrelatedMessagePublicationResult =
  | Readonly<{
      status: DefinitionCorrelatedMessagePublicationStatus.Resolved;
      resolution: DefinitionCorrelatedMessageResolution;
    }>
  /** The engine threw `cause` instead of an answer; `resolution` says what that tells of the publication. */
  | Readonly<{
      status: DefinitionCorrelatedMessagePublicationStatus.Unknown;
      resolution: DefinitionCorrelatedMessageResolution;
      cause: unknown;
    }>
  | Readonly<{ status: DefinitionCorrelatedMessagePublicationStatus.CapabilityNotFound | DefinitionCorrelatedMessagePublicationStatus.IdentityConflict }>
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

function resolved(resolution: DefinitionCorrelatedMessageResolution): DefinitionCorrelatedMessagePublicationResult {
  return { status: DefinitionCorrelatedMessagePublicationStatus.Resolved, resolution };
}

function publicationResult(commandId: string, published: EnginePopulationCommandAnswer, keyless: string | null): DefinitionCorrelatedMessagePublicationResult {
  const answer = messageAnswer(published);
  switch (answer.kind) {
    case "identityConflict":
      return { status: DefinitionCorrelatedMessagePublicationStatus.IdentityConflict };
    case "notAccepted":
      return answer.code === unserved.code ? { status: DefinitionCorrelatedMessagePublicationStatus.Unavailable, ...unserved }
        : resolved(unsettledResolution(commandId, answer));
    case "notTaken":
      return resolved(unsettledResolution(commandId, answer));
    case "settled": {
      const outcome = outcomeOf(answer.settled, keyless);
      return outcome === null
        ? { status: DefinitionCorrelatedMessagePublicationStatus.IntegrityFailure, evidence: "An executions-only publication answered with a fan-out." }
        : resolved({ kind: DefinitionCorrelatedMessageResolutionKind.Semantic, commandId, ingressOrdinal: answer.ordinal, outcome });
    }
  }
}

function unsettledResolution(commandId: string, answer: UnsettledMessage): DefinitionCorrelatedMessageResolution {
  switch (answer.kind) {
    case "notTaken": return { kind: DefinitionCorrelatedMessageResolutionKind.NotTaken, commandId, code: publicCode(answer) };
    case "notAccepted": return { kind: DefinitionCorrelatedMessageResolutionKind.NotAccepted, commandId, code: publicCode(answer) };
    case "held": return { kind: DefinitionCorrelatedMessageResolutionKind.Held, commandId, code: publicCode(answer) };
    case "unknown": return { kind: DefinitionCorrelatedMessageResolutionKind.Indeterminate, commandId };
  }
}

/** The engine's settled answer, with the instance `keyless` that waits without a readable key; `null` for a fan-out, which no publication to one waiting instance has. */
function outcomeOf(settled: SettledMessage, keyless: string | null): DefinitionCorrelatedMessageOutcome | null {
  const kinds = DefinitionCorrelatedMessageSemanticOutcomeKind;
  const met = ({ target: { processInstanceId } }: MetReceiver) => ({ target: { processInstanceId } });
  switch (settled.kind) {
    case "delivered": return { kind: kinds.Committed, ...met(settled) };
    case "instanceFull": return { kind: kinds.RejectedInstanceFull, ...met(settled) };
    case "noLongerWaiting": return { kind: kinds.RejectedNoLongerWaiting, ...met(settled) };
    case "noMatch": return { kind: kinds.RejectedNoMatch };
    case "ambiguous": return { kind: kinds.RejectedAmbiguous };
    case "refused":
      if (settled.target !== null) return { kind: kinds.Refused, ...met(settled), refusal: settled.refusal };
      return engineKeyUnreadableCodes.includes(settled.code)
        ? { kind: kinds.RejectedKeyUnreadable, target: keyless === null ? null : { processInstanceId: keyless } }
        : { kind: kinds.Refused, target: null, refusal: settled.refusal };
    case "fanOut": return null;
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
    const publication = publishEngineMessage({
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
    let published: EnginePopulationCommandAnswer;
    try {
      published = await publication;
    } catch (cause: unknown) {
      return {
        status: DefinitionCorrelatedMessagePublicationStatus.Unknown, cause,
        resolution: unsettledResolution(request.commandId, thrownMessageAnswer(cause)),
      };
    }
    return publicationResult(request.commandId, published, await this.#keyless(published));
  }

  /** The instance whose wait has no readable key and so kept the Message from all; the answer stands without it where nobody tells. */
  async #keyless(published: EnginePopulationCommandAnswer): Promise<string | null> {
    if (published.status !== EnginePopulationCommandStatus.Resolved) return null;
    const { resolution } = published.result;
    return "code" in resolution && engineKeyUnreadableCodes.includes(resolution.code) && resolution.locator !== undefined
      ? await engineInstanceIdAt(this.#context.host, resolution.locator, keylessAskedMs) : null;
  }
}
