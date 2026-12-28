/**
 * Shapes and checks every engine operation shares: definition identity, values in the scenario contract's form,
 * occurrence identity, and the content digest that binds a prepared operation to what it later dispatches.
 */
import { createHash } from "node:crypto";

import { nestsTooDeep } from "@bpmn-lean/kernel";
import { canonicalJson, type JsonValue } from "@bpmn-lean/temporal-host/host";

export type { JsonValue };

/**
 * A definition: its key (the root Process id), its source digest and the platform's deployed version. The version is
 * `null` only on a compilation, which precedes deployment; every start and publication names the stored version.
 */
export type EngineDefinitionRef = Readonly<{
  definitionKey: string;
  version: number | null;
  sha256: string;
}>;

export type EngineSourceOverlayIdentity = Readonly<{ id: string; sha256: string }>;

/** An overlay selection: the exact bytes, snapshotted before any asynchronous work. */
export type EngineSourceOverlaySelection = Readonly<{ id: string; sha256: string; bytes: Uint8Array }>;

/** A file deployed with a BPMN source: its name in the deployment, its exact bytes and the SHA-256 digest they must have. */
export type EngineResourceSelection = Readonly<{ name: string; sha256: string; bytes: Uint8Array }>;

export type EngineResourceIdentity = Readonly<{ name: string; sha256: string }>;

/**
 * A semantic profile as data: its identifier, which is identity only, and the CIB relation identifiers that select the
 * kernel's options ([register](../../../docs/CIB-BPMN-RELATION-REGISTER.md)). The caller resolves it from the catalog.
 */
export type EngineProfile = Readonly<{ id: string; relations: readonly string[] }>;

/**
 * Everything that distinguishes one deployed definition from another: definitions whose keys agree but whose source,
 * overlay or profile differ are distinct. It does not name the DMN files, so one version must always be deployed and started
 * with the same ones: a registration with others is refused, and so is a start.
 */
export type EngineDefinitionIdentity = Readonly<{
  ref: EngineDefinitionRef;
  profile: string;
  sourceOverlay: EngineSourceOverlayIdentity | null;
}>;

/**
 * The exact source bytes compiled: `declaredEncoding` is what the XML declaration names, and `decodedAs` the encoding
 * the reader decoded with, `null` when the reader refused the source.
 */
export type EngineSourceIdentity = Readonly<{
  id: string;
  sha256: string;
  byteLength: number;
  declaredEncoding: string | null;
  decodedAs: "UTF-8" | null;
}>;

export type EngineLimits = Readonly<{ maxBytes: number; parserDeadlineMs: number }>;

/**
 * A public occurrence identity (`Kernel.Run.referenceJson`): `role` names the counter that numbered it, absent for the
 * element's own, so a Multi-Instance body stays apart from its first instance, which shares element and activation.
 */
export type EngineOccurrenceId = Readonly<{ processInstanceId: string; elementId: string; activation: number; role?: EngineOccurrenceRole }>;

/**
 * The roles a published occurrence identity names besides the element's own, which is spelled by absence: the
 * `role` enum of `scenario.schema.json#/$defs/publishedOccurrenceId` (`Kernel.ActivationRole.spelled?`), which
 * scripts/occurrence-role-schema.test.ts holds this list to.
 */
export const engineOccurrenceRoles = ["multiInstanceBody", "job", "errorExit"] as const;

export type EngineOccurrenceRole = (typeof engineOccurrenceRoles)[number];

/**
 * An occurrence identity's `role` member: `undefined` when absent, else one of `engineOccurrenceRoles`; any other value,
 * the element's own `element` included, is a wire error.
 */
export function occurrenceRoleOf(json: unknown, name: string): EngineOccurrenceRole | undefined {
  const role = member(json, "role");
  if (role === undefined) return undefined;
  if (!engineOccurrenceRoles.includes(role as EngineOccurrenceRole)) {
    throw new TypeError(`${name}'s role must be absent or one of ${JSON.stringify(engineOccurrenceRoles)}`);
  }
  return role as EngineOccurrenceRole;
}

/** The Java class of an Integer, absent when unknown (`Kernel.IntClass`). */
export type EngineIntegerCarrier = "integer" | "long" | "short";

/**
 * A value in the scenario contract's `variableValue` form, the kernel value codec's wire form. A Double is its IEEE 754
 * binary64 bits as a decimal text, which keeps every one exact; `-0.0` and a NaN other than `9221120237041090560` are no
 * value (CIB-LIM-0014). A Date is an instant as the milliseconds after 1970-01-01T00:00:00Z, a decimal text within the
 * years 1 to 9999. A typed null names the kind it is a null of (`Kernel.NullType`); the kernel admits none as input yet.
 */
export type EngineValue =
  | Readonly<{ kind: "null" }>
  | Readonly<{ kind: "null"; type: "boolean" | "double" | "string" | "date" }>
  | Readonly<{ kind: "null"; type: "integer"; carrier?: EngineIntegerCarrier }>
  | Readonly<{ kind: "boolean"; value: boolean }>
  | Readonly<{ kind: "integer"; value: number; carrier?: EngineIntegerCarrier }>
  | Readonly<{ kind: "decimal"; coefficient: string; scale: number }>
  | Readonly<{ kind: "double"; bits: string }>
  | Readonly<{ kind: "date"; epochMs: string }>
  | Readonly<{ kind: "string"; value: string }>
  | Readonly<{ kind: "stringList"; value: readonly string[] }>
  | Readonly<{ kind: "list"; value: readonly EngineValue[] }>
  | Readonly<{ kind: "map"; value: readonly EngineBinding[] }>;

export type EngineBinding = Readonly<{ name: string; value: EngineValue }>;

/** A failure a caller can show: a stable code and its evidence. */
export type EngineFailure = Readonly<{ code: string; evidence: string }>;

/** A prepared operation's content digest, compared before dispatch and against what the host retained. */
export type EngineIntent = Readonly<{ protocol: string; intentSha256: string }>;

export function requireWireString(value: unknown, name: string): string {
  if (typeof value !== "string" || value.length === 0 || !value.isWellFormed()) {
    throw new TypeError(`${name} must be a nonempty well-formed Unicode string`);
  }
  return value;
}

/**
 * The engine's own copy of a value the caller may still change. Every value a caller submits is copied here, so one that
 * nests deeper than the kernel's codecs decode (CIB-LIM-0210) is refused before the copy, the identifiers and the host's
 * encoding recurse over it.
 */
export function snapshotValue<T>(value: T, name: string): T {
  if (nestsTooDeep(value)) throw new TypeError(`${name} nests too many levels of arrays and objects`);
  return structuredClone(value);
}

export function requireBytes(value: unknown, name: string): Uint8Array {
  if (!(value instanceof Uint8Array)) throw new TypeError(`${name} must be a Uint8Array`);
  return Uint8Array.from(value);
}

export function snapshotOverlay(selection: EngineSourceOverlaySelection | null | undefined): EngineSourceOverlaySelection | null {
  if (selection === null || selection === undefined) return null;
  return {
    id: requireWireString(selection.id, "sourceOverlay.id"),
    sha256: requireWireString(selection.sha256, "sourceOverlay.sha256"),
    bytes: requireBytes(selection.bytes, "sourceOverlay.bytes"),
  };
}

/** The order of two texts by their UTF-16 code units, which no language setting changes. */
export const ordinal = (left: string, right: string): number => (left < right ? -1 : left > right ? 1 : 0);

/**
 * The files in the order of their digests. The program's digest depends on their order, and neither a caller's order nor the
 * names may decide it, since a version is what its files hold. Two files with the same bytes stand by name, which changes no
 * program: the reader keeps nothing of a name. Whatever names several files names them in the order of their names.
 */
export function snapshotResources(selections: readonly EngineResourceSelection[] | undefined): readonly EngineResourceSelection[] {
  return (selections ?? []).map((selection) => ({
    name: requireWireString(selection.name, "resources.name"),
    sha256: requireWireString(selection.sha256, "resources.sha256"),
    bytes: requireBytes(selection.bytes, "resources.bytes"),
  })).sort((left, right) => ordinal(left.sha256, right.sha256) || ordinal(left.name, right.name));
}

export function snapshotProfile(profile: EngineProfile): EngineProfile {
  return {
    id: requireWireString(profile.id, "profile.id"),
    relations: profile.relations.map((relation) => requireWireString(relation, "profile.relations")),
  };
}

export function overlayIdentity(selection: EngineSourceOverlaySelection | null): EngineSourceOverlayIdentity | null {
  return selection === null ? null : { id: selection.id, sha256: selection.sha256 };
}

export function sha256Hex(text: string | Uint8Array): string {
  return createHash("sha256").update(text).digest("hex");
}

export function sameJson(left: unknown, right: unknown): boolean {
  return canonicalJson(left) === canonicalJson(right);
}

export function sameIdentity(left: EngineDefinitionIdentity, right: EngineDefinitionIdentity): boolean {
  return sameJson(left, right);
}

/** A JSON object member, or `undefined` when `json` is no object or lacks it. */
export function member(json: unknown, key: string): unknown {
  return json !== null && typeof json === "object" && !Array.isArray(json) ? (json as Record<string, unknown>)[key] : undefined;
}
