import type { RetainedDefinitionArtifacts } from "./definition-artifacts.js";
import { cloneDefinitionMetadata } from "./definition-values.js";
import type {
  MessageStartPublicationHostRequest,
  NewMessageStartPublicationRecord,
} from "./message-start-publication-contracts.js";
import { cloneMessageStart } from "./message-start-publication-values.js";

/** Reconstructs the exact retained host request without repeating preparation. */
export function messageStartPublicationHostRequest(
  { bytes, sourceOverlay, resources }: RetainedDefinitionArtifacts,
  { definition, messageStart, businessKey, identity }: Pick<NewMessageStartPublicationRecord, "definition" | "messageStart" | "businessKey" | "identity">,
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
    processInstanceId: identity.processInstanceId,
    commandId: identity.commandId,
    workflowId: identity.workflowId,
  };
}
