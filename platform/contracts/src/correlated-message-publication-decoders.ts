import { decodeCalledProcess } from "./called-process.js";
import { decodeDeployedDefinitionVersion } from "./deployed-definition-decoder.js";
import {
  readOwn,
  requireExactKeys,
  requireNonemptyString,
  requireObject,
  requirePositiveSafeInteger,
} from "./decoder-primitives.js";
import { decodeEngineRefusal } from "./engine-refusals.js";
import {
  DefinitionCorrelatedMessageResolutionKind,
  DefinitionCorrelatedMessageSemanticOutcomeKind,
} from "./correlated-message-publications.js";
import type {
  DefinitionCorrelatedMessageCapabilities,
  DefinitionCorrelatedMessageOutcome,
  DefinitionCorrelatedMessagePublication,
  DefinitionCorrelatedMessageResolution,
  PublicCorrelatedMessageAddress,
  PublicCorrelatedMessageCapability,
  PublicMessageCatch,
  PutDefinitionCorrelatedMessagePublicationRequest,
} from "./correlated-message-publications.js";
import { decodePublicOperationMessageChannel } from "./deployed-definition-decoder.js";

/** Decodes one closed definition-scoped correlated Message capability. */
export function decodePublicCorrelatedMessageCapability(
  value: unknown,
  label = "correlated Message capability",
): PublicCorrelatedMessageCapability {
  requireObject(value, label);
  requireExactKeys(value, label, ["catches", "channel", "correlationKeyId"]);
  const catches = readOwn(value, "catches");
  if (!Array.isArray(catches)) throw new TypeError(`${label}.catches must be an array`);
  const [first, ...rest] = Array.from(catches, (one: unknown, index) => decodeMessageCatch(one, `${label}.catches[${index}]`));
  if (first === undefined || new Set([first, ...rest].map(messageCatchKey)).size !== catches.length) {
    throw new TypeError(`${label}.catches must name each waiting element once`);
  }
  return { catches: [first, ...rest], ...decodeAddress(value, label) };
}

/** Tells an element from one with the same ID in another file or another version of it. */
export function messageCatchKey({ elementId, calledProcess }: PublicMessageCatch): string {
  return JSON.stringify([elementId, ...(calledProcess === undefined ? [] : [calledProcess.processId, calledProcess.version, calledProcess.sourceSha256])]);
}

function decodeMessageCatch(value: unknown, label: string): PublicMessageCatch {
  requireObject(value, label);
  const isCalled = Object.hasOwn(value, "calledProcess");
  requireExactKeys(value, label, [...(isCalled ? ["calledProcess"] : []), "elementId"]);
  return {
    elementId: requireNonemptyString(readOwn(value, "elementId"), `${label}.elementId`),
    ...(isCalled ? { calledProcess: decodeCalledProcess(readOwn(value, "calledProcess"), `${label}.calledProcess`) } : {}),
  };
}

function decodeAddress(value: object, label: string): PublicCorrelatedMessageAddress {
  return {
    channel: decodePublicOperationMessageChannel(readOwn(value, "channel"), `${label}.channel`),
    correlationKeyId: requireNonemptyString(readOwn(value, "correlationKeyId"), `${label}.correlationKeyId`),
  };
}

/** Whether a publication on one reaches exactly the waits that one on the other does. */
export function isSameCorrelatedMessageAddress(left: PublicCorrelatedMessageAddress, right: PublicCorrelatedMessageAddress): boolean {
  return left.correlationKeyId === right.correlationKeyId &&
    left.channel.kind === right.channel.kind &&
    left.channel.interfaceId === right.channel.interfaceId &&
    left.channel.interfaceOperationId === right.channel.interfaceOperationId &&
    left.channel.messageId === right.channel.messageId;
}

/** Decodes all target-free Message capabilities for one exact definition version. */
export function decodeDefinitionCorrelatedMessageCapabilities(
  value: unknown,
): DefinitionCorrelatedMessageCapabilities {
  requireObject(value, "correlated Message capabilities");
  requireExactKeys(value, "correlated Message capabilities", ["definition", "messages"]);
  const messagesValue = readOwn(value, "messages");
  if (!Array.isArray(messagesValue)) {
    throw new TypeError("messages must be an array");
  }
  const messages = Array.from(messagesValue, (message, index) =>
    decodePublicCorrelatedMessageCapability(
      message,
      `messages[${index}] correlated Message capability`,
    )
  );
  if (messages.some((message, index) => messages.slice(0, index).some((earlier) => isSameCorrelatedMessageAddress(earlier, message)))) {
    throw new TypeError("messages must not repeat a channel with one correlation key");
  }
  return {
    definition: decodeDeployedDefinitionVersion(
      readOwn(value, "definition"),
      "definition",
    ),
    messages,
  };
}

/** Decodes the bounded target-free correlated Message publication request. */
export function decodePutDefinitionCorrelatedMessagePublicationRequest(
  value: unknown,
): PutDefinitionCorrelatedMessagePublicationRequest {
  requireObject(value, "correlated Message publication request");
  requireExactKeys(value, "correlated Message publication request", ["channel", "correlationKeyId", "payload"]);
  const payload = readOwn(value, "payload");
  requireObject(payload, "payload");
  requireExactKeys(payload, "payload", ["kind", "value"]);
  const kind = readOwn(payload, "kind");
  if (kind !== "string") {
    throw new TypeError("payload.kind must be string");
  }
  return {
    ...decodeAddress(value, "correlated Message publication request"),
    payload: {
      kind,
      value: requireNonemptyString(readOwn(payload, "value"), "payload.value"),
    },
  };
}

/** Decodes one closed correlated Message resolution and its public context. */
export function decodeDefinitionCorrelatedMessagePublication(
  value: unknown,
): DefinitionCorrelatedMessagePublication {
  requireObject(value, "correlated Message publication");
  requireExactKeys(value, "correlated Message publication", [
    "correlatedMessage",
    "definition",
    "resolution",
  ]);
  return {
    definition: decodeDeployedDefinitionVersion(
      readOwn(value, "definition"),
      "definition",
    ),
    correlatedMessage: decodePublicCorrelatedMessageCapability(
      readOwn(value, "correlatedMessage"),
    ),
    resolution: decodeResolution(readOwn(value, "resolution")),
  };
}

function decodeResolution(value: unknown): DefinitionCorrelatedMessageResolution {
  requireObject(value, "correlated Message resolution");
  const kind = readOwn(value, "kind");
  const commandId = (): string => requireNonemptyString(readOwn(value, "commandId"), "commandId");
  switch (kind) {
    case DefinitionCorrelatedMessageResolutionKind.Semantic:
      requireExactKeys(value, "semantic resolution", ["commandId", "ingressOrdinal", "kind", "outcome"]);
      return {
        kind, commandId: commandId(), ingressOrdinal: requirePositiveSafeInteger(readOwn(value, "ingressOrdinal"), "ingressOrdinal"),
        outcome: decodeOutcome(readOwn(value, "outcome")),
      };
    case DefinitionCorrelatedMessageResolutionKind.NotTaken:
    case DefinitionCorrelatedMessageResolutionKind.NotAccepted:
    case DefinitionCorrelatedMessageResolutionKind.Held:
      requireExactKeys(value, `${kind} resolution`, ["code", "commandId", "kind"]);
      return { kind, commandId: commandId(), code: requireNonemptyString(readOwn(value, "code"), "code") };
    case DefinitionCorrelatedMessageResolutionKind.Indeterminate:
      requireExactKeys(value, `${kind} resolution`, ["commandId", "kind"]);
      return { kind, commandId: commandId() };
    default:
      throw new TypeError("correlated Message resolution.kind is not public");
  }
}

function decodeOutcome(value: unknown): DefinitionCorrelatedMessageOutcome {
  requireObject(value, "semantic outcome");
  const kind = readOwn(value, "kind");
  switch (kind) {
    case DefinitionCorrelatedMessageSemanticOutcomeKind.RejectedNoMatch:
    case DefinitionCorrelatedMessageSemanticOutcomeKind.RejectedAmbiguous:
      requireExactKeys(value, `${kind} outcome`, ["kind"]);
      return { kind };
    case DefinitionCorrelatedMessageSemanticOutcomeKind.RejectedKeyUnreadable:
      requireExactKeys(value, `${kind} outcome`, ["kind", "target"]);
      return { kind, target: decodeTargetOrNone(readOwn(value, "target"), `${kind} target`) };
    case DefinitionCorrelatedMessageSemanticOutcomeKind.Committed:
    case DefinitionCorrelatedMessageSemanticOutcomeKind.RejectedNoLongerWaiting:
    case DefinitionCorrelatedMessageSemanticOutcomeKind.RejectedInstanceFull:
      requireExactKeys(value, `${kind} outcome`, ["kind", "target"]);
      return { kind, target: decodeTarget(readOwn(value, "target"), `${kind} target`) };
    case DefinitionCorrelatedMessageSemanticOutcomeKind.Refused: {
      requireExactKeys(value, `${kind} outcome`, ["kind", "refusal", "target"]);
      return { kind, target: decodeTargetOrNone(readOwn(value, "target"), `${kind} target`), refusal: decodeEngineRefusal(readOwn(value, "refusal"), "refusal") };
    }
    default:
      throw new TypeError("semantic outcome.kind is not public");
  }
}

function decodeTargetOrNone(value: unknown, label: string): Readonly<{ processInstanceId: string }> | null {
  return value === null ? null : decodeTarget(value, label);
}

function decodeTarget(value: unknown, label: string): Readonly<{ processInstanceId: string }> {
  requireObject(value, label);
  requireExactKeys(value, label, ["processInstanceId"]);
  return { processInstanceId: requireNonemptyString(readOwn(value, "processInstanceId"), `${label}.processInstanceId`) };
}
