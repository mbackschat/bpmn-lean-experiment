import { createHash } from "node:crypto";
import { ArtifactConflictError } from "@bpmn-lean/platform-artifact-store";
import type { DefinitionCompiler, DefinitionNoticesReading, DefinitionResourceSelection, DefinitionSourceOverlaySelection } from "@bpmn-lean/platform-engine-gateway";
import { DefinitionArtifactIntegrityError } from "./contracts.js";
import type { DefinitionMetadata, DefinitionReference, DefinitionRepository, ExactArtifactStore, StoredDecisionFile } from "./contracts.js";

/** A version's source and overlay, for an operation that only names the version to the engine and compiles nothing. */
export type RetainedDefinitionSource = Readonly<{
  bytes: Uint8Array;
  sourceOverlay: DefinitionSourceOverlaySelection | null;
}>;

/** All a version compiles from. */
export type RetainedDefinitionArtifacts = RetainedDefinitionSource & Readonly<{ resources: ReadonlyArray<DefinitionResourceSelection> }>;

async function readArtifact(
  artifacts: ExactArtifactStore,
  definition: DefinitionReference,
  sha256: string,
): Promise<Uint8Array | null> {
  try {
    return await artifacts.get(sha256);
  } catch (error) {
    if (error instanceof ArtifactConflictError) {
      throw new DefinitionArtifactIntegrityError(definition, sha256);
    }
    throw error;
  }
}

/**
 * Everything the exact version or reservation compiles from. Its DMN files are read by its process and number, since a
 * reservation's copy of the metadata does not name them; the row of a version never changes.
 */
export async function readRetainedDefinitionArtifacts(
  artifacts: ExactArtifactStore,
  definitions: Pick<DefinitionRepository, "decisionFiles">,
  definition: DefinitionMetadata,
): Promise<RetainedDefinitionArtifacts> {
  const source = await readRetainedDefinitionSource(artifacts, definition);
  const resources: DefinitionResourceSelection[] = [];
  for (const file of await definitions.decisionFiles({ processId: definition.processId, version: definition.version })) {
    resources.push({ name: file.name, sha256: file.sha256, bytes: await readRetainedDecisionFile(artifacts, definition, file) });
  }
  return { ...source, resources };
}

/** What the engine tells of a stored version from its retained files, `null` where it cannot read them as it is set up now. */
export async function readRetainedDefinition(
  compiler: Pick<DefinitionCompiler, "readDefinitionNotices">,
  artifacts: ExactArtifactStore,
  definitions: Pick<DefinitionRepository, "decisionFiles">,
  definition: DefinitionMetadata,
  asRegistered?: number,
): Promise<DefinitionNoticesReading | null> {
  const { bytes, sourceOverlay, resources } = await readRetainedDefinitionArtifacts(artifacts, definitions, definition);
  const { semanticProfile, source } = definition;
  return await compiler.readDefinitionNotices({
    bytes, sourceId: source.id, semanticProfile, expectedSha256: source.sha256, sourceOverlay, resources,
  }, asRegistered);
}

/** The exact bytes of a version's DMN file. */
export async function readRetainedDecisionFile(
  artifacts: ExactArtifactStore,
  definition: DefinitionReference,
  file: StoredDecisionFile,
): Promise<Uint8Array> {
  const artifact = await readArtifact(artifacts, definition, file.sha256);
  if (artifact === null) throw new DefinitionArtifactIntegrityError(definition, file.sha256);
  const bytes = Uint8Array.from(artifact);
  if (bytes.byteLength !== file.byteLength) {
    throw new DefinitionArtifactIntegrityError(definition, file.sha256, { expected: file.byteLength, actual: bytes.byteLength });
  }
  if (createHash("sha256").update(bytes).digest("hex") !== file.sha256) throw new DefinitionArtifactIntegrityError(definition, file.sha256);
  return bytes;
}

/** The exact bytes of a version's BPMN file. */
export async function readRetainedSourceBytes(artifacts: ExactArtifactStore, definition: DefinitionMetadata): Promise<Uint8Array> {
  const source = await readArtifact(artifacts, definition, definition.source.sha256);
  if (source === null) throw new DefinitionArtifactIntegrityError(definition, definition.source.sha256);
  const bytes = Uint8Array.from(source);
  if (bytes.byteLength !== definition.source.byteLength) {
    throw new DefinitionArtifactIntegrityError(definition, definition.source.sha256, {
      expected: definition.source.byteLength, actual: bytes.byteLength,
    });
  }
  return bytes;
}

/** Reconstructs only the source and overlay named by an exact version or reservation. */
export async function readRetainedDefinitionSource(
  artifacts: ExactArtifactStore,
  definition: DefinitionMetadata,
): Promise<RetainedDefinitionSource> {
  const bytes = await readRetainedSourceBytes(artifacts, definition);
  if (definition.sourceOverlay === null) return { bytes, sourceOverlay: null };
  const identity = { ...definition.sourceOverlay };
  const artifact = await readArtifact(artifacts, definition, identity.sha256);
  if (artifact === null) throw new DefinitionArtifactIntegrityError(definition, identity.sha256);
  const overlayBytes = Uint8Array.from(artifact);
  if (createHash("sha256").update(overlayBytes).digest("hex") !== identity.sha256) {
    throw new DefinitionArtifactIntegrityError(definition, identity.sha256);
  }
  return { bytes, sourceOverlay: { ...identity, bytes: overlayBytes } };
}
