import type { RetainedDefinitionArtifacts } from "./definition-artifacts.js";
import { cloneDefinitionMetadata } from "./definition-values.js";
import type {
  MessageStartPublicationHostRequest,
  NewMessageStartPublicationRecord,
} from "./message-start-publication-contracts.js";
import { cloneMessageStart } from "./message-start-publication-values.js";

/** Reconstructs the exact retained host request without repeating preparation. Whoever started the publication goes along, for a model that asks for it. */
export function messageStartPublicationHostRequest(
  { bytes, sourceOverlay, resources }: RetainedDefinitionArtifacts,
  { definition, messageStart, businessKey, startedBy, identity }: Pick<NewMessageStartPublicationRecord, "definition" | "messageStart" | "businessKey" | "startedBy" | "identity">,
): MessageStartPublicationHostRequest {
  return {
    bytes: Uint8Array.from(bytes),
    sourceOverlay: sourceOverlay === null ? null : { ...sourceOverlay, bytes: Uint8Array.from(sourceOverlay.bytes) },
    resources: resources.map((resource) => ({ ...resource, bytes: Uint8Array.from(resource.bytes) })),
    definition: {
      processId: definition.processId,
      version: definition.version,
      source: {
        id: definition.source.id,
        sha256: definition.source.sha256,
        byteLength: definition.source.byteLength,
      },
      semanticProfile: definition.semanticProfile,
      startCapabilities: cloneDefinitionMetadata(definition).startCapabilities,
    },
    messageStart: cloneMessageStart(messageStart),
    ...(businessKey === undefined ? {} : { businessKey }),
    ...(startedBy === undefined ? {} : { starter: startedBy }),
    processInstanceId: identity.processInstanceId,
    commandId: identity.commandId,
    workflowId: identity.workflowId,
  };
}
