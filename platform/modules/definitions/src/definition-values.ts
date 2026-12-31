import { UndecodableValueError } from "@bpmn-lean/platform-contracts";
import type { PublicSourceOverlayIdentity } from "@bpmn-lean/platform-contracts";
import type { HeldDefinition } from "@bpmn-lean/platform-engine-gateway";
import { withExactTexts } from "@bpmn-lean/platform-recovery-runtime";

import { HeldStartAddress } from "./contracts.js";
import type {
  DefinitionEngineRegistration,
  DefinitionEngineRegistrationRepository,
  DefinitionMetadata,
  DefinitionRepository,
  DefinitionSourceIdentity,
  DefinitionStartCapabilities,
  PendingDefinitionReference,
  StoredNumbers,
} from "./contracts.js";
import { decodeRefusal } from "./definition-processes.js";
import {
  cloneDefinitionStartCapabilities,
  equalDefinitionStartCapabilities,
} from "./definition-capabilities.js";

/** The version number a row stores, as SQLite's bigint or PostgreSQL's decimal text, or `null` where no version can have it. */
/** `withExactTexts`, whose refusal says here that a stored value cannot be read. */
export function storedTexts<Row extends Readonly<Record<string, unknown>>>(row: Row, ...columns: readonly (keyof Row & string)[]): Row {
  try {
    return withExactTexts(row, ...columns);
  } catch (error: unknown) {
    throw new UndecodableValueError(`stored ${String(columns)} is no exact text`, { cause: error });
  }
}

export function storedVersionNumber(stored: unknown): number | null {
  const version = Number(stored);
  return Number.isSafeInteger(version) && version > 0 ? version : null;
}

/** The numbers in `rows` of a version and the state of its registration, without those that no version can have. */
export function storedNumbersOf(rows: readonly Readonly<Record<string, unknown>>[]): StoredNumbers {
  const all = new Set<number>();
  const refused = new Set<number>();
  for (const { version, state } of rows) {
    const number = storedVersionNumber(version);
    if (number === null) continue;
    all.add(number);
    if (state === "refused") refused.add(number);
  }
  return { all, refused };
}

/**
 * `pending`, ordered by process and version, with a process's versions of no usable number before its others. Which version
 * such a one was nobody can tell, so whoever registers a process's versions in this order meets it before sending any.
 */
export function unplacedFirst(pending: readonly PendingDefinitionReference[]): readonly PendingDefinitionReference[] {
  return [...Map.groupBy(pending, ({ processId }) => processId).values()].flatMap((versions) =>
    [...versions.filter(({ version }) => version === null), ...versions.filter(({ version }) => version !== null)]);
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

/**
 * A stored version with the engine's answer to its registration, `null` for one not stored. The engine refuses a version that it
 * holds with the same BPMN file, profile and overlay and other DMN files, as after a restore, so no instance it has is one of a
 * version refused, nor surely one of a version pending.
 */
export async function storedVersionRegistration(
  definitions: Pick<DefinitionRepository, "get"> & Pick<DefinitionEngineRegistrationRepository, "engineRegistration">,
  processId: string, version: number,
): Promise<Readonly<{ definition: DefinitionMetadata; registration: "registered" | "refused" | "pending" }> | null> {
  const definition = await definitions.get({ processId, version });
  if (definition === null) return null;
  return { definition, registration: (await definitions.engineRegistration({ processId, version }))?.state ?? "pending" };
}

/** A recorded answer of the engine as both stores keep it; no row is a version it has not answered. */
export function decodeEngineRegistration(row: Readonly<Record<string, unknown>> | undefined): DefinitionEngineRegistration | null {
  if (row === undefined) return null;
  const { state, refusal_code: code } = row;
  const own = decodeRefusal(row.refusal_json);
  if (state === "registered" && code === null) return { state };
  if (state === "refused" && typeof code === "string" && code.length > 0) return { state, code, ...own?.code === code ? { evidence: own.evidence } : {} };
  throw new UndecodableValueError("a stored engine registration is invalid");
}

/** Whether the start that holds an address runs another definition under the number of `definition`. */
export function heldStartAddress(held: HeldDefinition | undefined, definition: DefinitionMetadata): HeldStartAddress {
  return held !== undefined && held.processId === definition.processId && held.version === definition.version &&
      (held.sourceSha256 !== definition.source.sha256 || held.semanticProfile !== definition.semanticProfile || !equalSourceOverlayIdentity(held.sourceOverlay, definition.sourceOverlay))
    ? HeldStartAddress.OtherDefinition
    : HeldStartAddress.OtherStart;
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
