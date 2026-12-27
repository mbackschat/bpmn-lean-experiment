import type { PublicSourceOverlayIdentity } from "@bpmn-lean/platform-contracts";

import type {
  DefinitionMetadata,
  DefinitionSourceIdentity,
  DefinitionStartCapabilities,
} from "./contracts.js";
import {
  cloneDefinitionStartCapabilities,
  equalDefinitionStartCapabilities,
} from "./definition-capabilities.js";

/** The version number a row stores, as SQLite's bigint or PostgreSQL's decimal text, or `null` where no version can have it. */
export function storedVersionNumber(stored: unknown): number | null {
  const version = Number(stored);
  return Number.isSafeInteger(version) && version > 0 ? version : null;
}

export function cloneDefinitionMetadata(
  definition: DefinitionMetadata,
): DefinitionMetadata {
  return {
    processId: definition.processId,
    version: definition.version,
    source: cloneDefinitionSource(definition.source),
    semanticProfile: definition.semanticProfile,
    startCapabilities: cloneDefinitionStartCapabilities(
      definition.startCapabilities,
    ),
    sourceOverlay: cloneSourceOverlayIdentity(definition.sourceOverlay),
  };
}

export function cloneDefinitionSource(
  source: DefinitionSourceIdentity,
): DefinitionSourceIdentity {
  return {
    kind: source.kind,
    id: source.id,
    sha256: source.sha256,
    byteLength: source.byteLength,
    declaredEncoding: source.declaredEncoding,
    decodedAs: source.decodedAs,
  };
}

export function equalDefinitionMetadata(
  left: DefinitionMetadata,
  right: DefinitionMetadata,
): boolean {
  return left.processId === right.processId &&
    left.version === right.version &&
    left.semanticProfile === right.semanticProfile &&
    equalDefinitionSource(left.source, right.source) &&
    equalSourceOverlayIdentity(left.sourceOverlay, right.sourceOverlay) &&
    equalDefinitionStartCapabilities(
      left.startCapabilities,
      right.startCapabilities,
    );
}

export function equalDefinitionSource(
  left: DefinitionSourceIdentity,
  right: DefinitionSourceIdentity,
): boolean {
  return left.kind === right.kind &&
    left.id === right.id &&
    left.sha256 === right.sha256 &&
    left.byteLength === right.byteLength &&
    left.declaredEncoding === right.declaredEncoding &&
    left.decodedAs === right.decodedAs;
}

export function cloneSourceOverlayIdentity(value: PublicSourceOverlayIdentity | null): PublicSourceOverlayIdentity | null {
  return value === null ? null : { id: value.id, sha256: value.sha256 };
}

export function equalSourceOverlayIdentity(left: PublicSourceOverlayIdentity | null, right: PublicSourceOverlayIdentity | null): boolean {
  return left === null || right === null ? left === right : left.id === right.id && left.sha256 === right.sha256;
}
