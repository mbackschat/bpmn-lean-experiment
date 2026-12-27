import type { DefinitionMetadata } from "./contracts.js";
import { equalDefinitionMetadata } from "./definition-values.js";
import type {
  MessageStartPublicationIdentityPolicy,
  MessageStartPublicationPrivateIdentity,
  MessageStartPublicationRecord,
} from "./message-start-publication-contracts.js";
import { MessageStartPublicationIntegrityError, MessageStartPublicationState } from "./message-start-publication-contracts.js";
import { equalMessageStart } from "./message-start-publication-values.js";

/**
 * Why a stored publication may not be used. Only a `proven` corruption of the row ends it; any other finding may be the
 * reader's own fault or pass, so the row stays as it is stored.
 */
export type MessageStartRowFault = Readonly<{ proven: boolean; evidence: string }>;

export function messageStartPrivateIdentity(
  publicationId: string,
  identities: MessageStartPublicationIdentityPolicy,
): MessageStartPublicationPrivateIdentity {
  const processInstanceId = identities.processInstanceId(publicationId);
  const identity = {
    processInstanceId,
    commandId: identities.commandId(publicationId),
    workflowId: identities.workflowId(processInstanceId),
  };
  for (const [name, value] of Object.entries(identity)) {
    if (value.length === 0 || !value.isWellFormed()) {
      throw new MessageStartPublicationIntegrityError(`${name} must be nonempty well-formed Unicode`);
    }
  }
  return identity;
}

/**
 * Judges the row by itself, in every state. The host address also depends on the population the reader is configured
 * for, so another address proves nothing about the row.
 */
export function messageStartRowFault(
  record: MessageStartPublicationRecord,
  identities: MessageStartPublicationIdentityPolicy,
): MessageStartRowFault | null {
  const derived = messageStartPrivateIdentity(record.publicationId, identities);
  if (
    record.identity.processInstanceId !== derived.processInstanceId ||
    record.identity.commandId !== derived.commandId
  ) {
    return { proven: true, evidence: "stored publication private identity drifted" };
  }
  const selected = record.definition.startCapabilities.messageStarts
    .filter((candidate) => equalMessageStart(candidate, record.messageStart));
  if (selected.length !== 1) {
    return { proven: true, evidence: "stored publication does not select one Message Start of its definition" };
  }
  return record.identity.workflowId === derived.workflowId
    ? null
    : { proven: false, evidence: "stored publication is addressed in another engine population" };
}

/** Whether `current` is the row sent as `starting`, moved on by nobody but a reader who found no start yet. */
export function isOnlyUndecidedSince(
  starting: MessageStartPublicationRecord,
  current: MessageStartPublicationRecord,
): boolean {
  return current.state === MessageStartPublicationState.Indeterminate &&
    JSON.stringify({ ...current, state: starting.state }) === JSON.stringify(starting);
}

/** Compares an open row with the immutable version it names, as the catalog answered it. */
export function messageStartDefinitionFault(
  record: MessageStartPublicationRecord,
  catalogued: DefinitionMetadata | null,
): MessageStartRowFault | null {
  if (
    catalogued === null ||
    catalogued.processId !== record.definition.processId ||
    catalogued.version !== record.definition.version
  ) {
    return { proven: false, evidence: "the catalog did not answer the publication's exact definition version" };
  }
  return equalDefinitionMetadata(record.definition, catalogued)
    ? null
    : { proven: true, evidence: "stored publication snapshot drifted" };
}
