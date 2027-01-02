import {
  MessageStartPublicationStatus,
} from "@bpmn-lean/platform-contracts";
import type {
  MessageStartPublication,
  PublicMessageStartCapability,
  PutMessageStartPublicationRequest,
} from "@bpmn-lean/platform-contracts";

import type { DefinitionMessageStartCapability } from "./contracts.js";
import {
  MessageStartPublicationIntegrityError,
  MessageStartPublicationState,
  MessageStartPublicationValidationError,
} from "./message-start-publication-contracts.js";
import type {
  MessageStartPublicationRecord,
  MessageStartPublicationRefusedError,
  NewMessageStartPublicationRecord,
} from "./message-start-publication-contracts.js";
import { toPublicDefinition } from "./definition-public-values.js";

export function projectMessageStartPublication(
  record: MessageStartPublicationRecord,
): MessageStartPublication {
  const definition = toPublicDefinition(record.definition);
  const base = {
    publicationId: record.publicationId,
    definition,
    messageStart: toPublicMessageStart(record.messageStart),
  };
  switch (record.state) {
    case MessageStartPublicationState.Reserved:
    case MessageStartPublicationState.Starting:
      return {
        ...base,
        status: MessageStartPublicationStatus.Pending,
        instance: null,
      };
    case MessageStartPublicationState.Accepted:
      return {
        ...base,
        status: MessageStartPublicationStatus.Accepted,
        instance: {
          processInstanceId: record.identity.processInstanceId,
          definition,
        },
      };
    case MessageStartPublicationState.Indeterminate:
      return {
        ...base,
        status: MessageStartPublicationStatus.Indeterminate,
        instance: null,
      };
    case MessageStartPublicationState.IntegrityFailure:
    case MessageStartPublicationState.AddressTaken:
      throw new MessageStartPublicationIntegrityError(
        "a failed publication has no public projection",
      );
    default:
      return assertNever(record.state);
  }
}

/** The publication whose start the engine refused. */
export function refusedMessageStartPublication({ record, refusal }: MessageStartPublicationRefusedError): MessageStartPublication {
  return {
    publicationId: record.publicationId,
    definition: toPublicDefinition(record.definition),
    messageStart: toPublicMessageStart(record.messageStart),
    status: MessageStartPublicationStatus.Refused,
    instance: null,
    refusal,
  };
}

export function clonePutMessageStartPublicationRequest(
  request: PutMessageStartPublicationRequest,
): PutMessageStartPublicationRequest {
  requireIdentity(request.definition.processId, "processId");
  if (!Number.isSafeInteger(request.definition.version) || request.definition.version <= 0) {
    throw new MessageStartPublicationValidationError(
      "version must be a positive safe integer",
    );
  }
  return {
    definition: { ...request.definition },
    messageStart: cloneMessageStart(request.messageStart),
    ...(request.businessKey === undefined ? {} : { businessKey: request.businessKey }),
  };
}

export function cloneMessageStart(
  value: DefinitionMessageStartCapability,
): DefinitionMessageStartCapability {
  requireIdentity(value.startEventId, "startEventId");
  if (value.channel.kind === "operationMessage") {
    requireIdentity(value.channel.interfaceId, "interfaceId");
    requireIdentity(value.channel.interfaceOperationId, "interfaceOperationId");
  }
  requireIdentity(value.channel.messageId, "messageId");
  return {
    startEventId: value.startEventId,
    channel: { ...value.channel },
  };
}

/** The stored channel of a Message start: two columns name the Operation, and both are empty where the start names none. */
export function storedMessageChannel(messageId: string, interfaceId: string | null, interfaceOperationId: string | null): DefinitionMessageStartCapability["channel"] {
  if (interfaceId === null && interfaceOperationId === null) return { kind: "directMessage", messageId };
  if (!interfaceId || !interfaceOperationId) throw new TypeError("a stored Message start names an Interface and an Operation, or neither");
  return { kind: "operationMessage", interfaceId, interfaceOperationId, messageId };
}

/** The Operation of a Message start as its two columns hold it. */
export function storedOperation({ channel }: DefinitionMessageStartCapability): readonly [interfaceId: string | null, interfaceOperationId: string | null] {
  return channel.kind === "operationMessage" ? [channel.interfaceId, channel.interfaceOperationId] : [null, null];
}

/** Refuses a take-over that no evidence can bring about: an accepted publication is final, and an identity has one address. */
export function requireTakeOver(judged: MessageStartPublicationRecord, held: NewMessageStartPublicationRecord): void {
  if (judged.state === MessageStartPublicationState.Accepted || judged.publicationId !== held.publicationId) {
    throw new MessageStartPublicationIntegrityError("only another start of the same address takes the place of an unaccepted publication");
  }
}

/** The row a store returned for `publicationId`; one stored under another identity may not be followed, moved or answered from. */
export function requireOwnPublication(
  publicationId: string,
  record: MessageStartPublicationRecord,
): MessageStartPublicationRecord {
  if (record.publicationId !== publicationId) {
    throw new MessageStartPublicationIntegrityError("the store answered with another publication's row");
  }
  return record;
}

export function requirePublicationId(publicationId: string): void {
  requireIdentity(publicationId, "publicationId");
}

function toPublicMessageStart(
  messageStart: DefinitionMessageStartCapability,
): PublicMessageStartCapability {
  return {
    startEventId: messageStart.startEventId,
    channel: { ...messageStart.channel },
  };
}

function requireIdentity(value: string, name: string): void {
  if (typeof value !== "string" || value.length === 0 || !value.isWellFormed()) {
    throw new MessageStartPublicationValidationError(
      `${name} must be nonempty well-formed Unicode`,
    );
  }
}

function assertNever(value: never): never {
  throw new TypeError(`Unsupported Message Start publication state: ${String(value)}`);
}
