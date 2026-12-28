import { asElement, asElementArray } from "../moddle-graph.js";
import type { ElementRecord } from "../moddle-graph.js";
import metamodelManifest from "../bpmn-2.0.2-semantic-process-metamodel.json" with { type: "json" };
import { importBpmnGraph } from "../moddle-adapter.js";
import { isSourceOffsetInsideBpmnUserTaskRendering } from "../opaque-rendering-retention.js";
import { firstContainmentCardinalityMismatch } from "../singleton-containment-admission.js";
import { parseStrictJson } from "../source-overlay-json.js";
import { ReadRefusal, ReadRefusalCode } from "./model.js";
import type { EffectBinding } from "./model.js";
import { requireDepth } from "./depth.js";
import { bindReference, isUnreadNotationReference } from "./references.js";
import { firstSchemaViolation } from "./schema.js";
import { droppedLoopWhitespace } from "./multi-instance.js";

/**
 * One BPMN source and its optional overlay; `profile` is identity data and selects no reader behaviour: an overlay is
 * read only when it names this profile as its `semanticProfile` and the selected `overlay.id` as its own `id`.
 */
export type KernelSource = Readonly<{
  bytes: Uint8Array;
  expectedSha256?: string;
  overlay: Readonly<{ id: string; sha256: string; bytes: Uint8Array }> | null;
  profile: string;
  limits: Readonly<{ maxBytes: number; parserDeadlineMs: number }>;
  /** The DMN resources deployed with the source, which a Business Rule Task's `camunda:decisionRef` names. */
  decisions?: ReadonlyArray<DecisionSource>;
  /** The deployment's other resources by their names in it, which a script names as `deployment://<name>`. */
  resources?: ReadonlyArray<Readonly<{ name: string; bytes: Uint8Array; sha256: string }>>;
}>;

/** One DMN resource as a scenario or deployment binds it: its exact bytes, their SHA-256 and the file name a refusal gives. */
export type DecisionSource = Readonly<{ name: string; bytes: Uint8Array; sha256: string }>;

export type ParsedSource = Readonly<{
  sha256: string;
  definitions: ElementRecord;
  bindings: ReadonlyArray<EffectBinding>;
  inertAttributes: ReadonlySet<string>;
  /** The elements whose notation reference names no element and was left unresolved under CIB-EXT-0064. */
  unresolvedNotation: ReadonlySet<ElementRecord>;
}>;

const refuse = (code: ReadRefusalCode, evidence: string): never => {
  throw new ReadRefusal(code, null, evidence);
};

export async function sha256Of(bytes: Uint8Array): Promise<string> {
  const copy = new Uint8Array(bytes.byteLength);
  copy.set(bytes);
  const digest = await globalThis.crypto.subtle.digest("SHA-256", copy);
  return Array.from(new Uint8Array(digest), (byte) => byte.toString(16).padStart(2, "0")).join("");
}

/** The encoding the source's XML declaration names, `null` when it names none; the reader accepts only UTF-8. */
export function declaredSourceEncoding(bytes: Uint8Array): string | null {
  const start = bytes[0] === 0xef && bytes[1] === 0xbb && bytes[2] === 0xbf ? 3 : 0;
  const prefix = String.fromCharCode(...bytes.subarray(start, Math.min(bytes.byteLength, start + 512)));
  return /^\s*<\?xml\s+[^>]*encoding\s*=\s*["']([^"']+)["'][^>]*\?>/iu.exec(prefix)?.[1] ?? null;
}

export function decodeUtf8(bytes: Uint8Array): string {
  try {
    return new TextDecoder("utf-8", { fatal: true }).decode(bytes);
  } catch {
    return refuse(ReadRefusalCode.SourceEncoding, "source is not valid UTF-8");
  }
}

const booleanAttributes: ReadonlyArray<string> = [...new Set(metamodelManifest.properties
  .filter((property) => property.type === "Boolean").map(({ name }) => name))];
const preservedBooleanLexemes: ReadonlySet<string> = new Set(["true", "false", "0"]);

/** `bpmn-moddle` reduces an `xsd:boolean` to `value === "true"`, so `1` would silently read as false. */
function refuseAmbiguousBoolean(xml: string): void {
  for (const attribute of booleanAttributes) {
    for (const [, double, single] of xml.matchAll(new RegExp(`\\b${attribute}\\s*=\\s*(?:"([^"]*)"|'([^']*)')`, "gu"))) {
      const lexeme = double ?? single;
      if (lexeme !== undefined && !preservedBooleanLexemes.has(lexeme)) {
        refuse(ReadRefusalCode.SourceAmbiguousBoolean, `${attribute}="${lexeme}"`);
      }
    }
  }
}

/**
 * The offset of a parser position: saxen counts lines and columns from zero (`saxen` 11.2.0 `dist/index.js:807`), so
 * reading the line from one would land a line early, where a rendering may still be open.
 */
function offsetOf(xml: string, line: number, column: number): number | undefined {
  let offset = 0;
  for (let current = 0; current < line; current += 1) {
    const newline = xml.indexOf("\n", offset);
    if (newline < 0) return undefined;
    offset = newline + 1;
  }
  return Math.min(offset + column, xml.length);
}

/** A warning raised inside a User Task's `bpmn:rendering` is opaque content, kept only in the exact bytes. */
function isOpaqueRenderingWarning(xml: string, evidence: string): boolean {
  const position = /(?:^|\n)\s*line:\s*(\d+)\s*\n\s*column:\s*(\d+)/u.exec(evidence);
  if (position === null) return false;
  const offset = offsetOf(xml, Number(position[1]), Number(position[2]));
  return offset !== undefined && isSourceOffsetInsideBpmnUserTaskRendering(xml, offset);
}

/** The overlay schema's `scalarString`: 1 to 1,024 Unicode scalar values. */
const isScalarString = (value: unknown): value is string =>
  typeof value === "string" && value.isWellFormed() && value.length > 0 && [...value].length <= 1024;

/** Whether `record` has exactly the properties `keys` (the schema's `required` with `additionalProperties: false`). */
const hasExactly = (record: ElementRecord | undefined, keys: readonly string[]): record is ElementRecord =>
  record !== undefined && Object.keys(record).length === keys.length && keys.every((key) => Object.hasOwn(record, key));

function readBinding(value: unknown): EffectBinding | undefined {
  const binding = asElement(value);
  const source = asElement(binding?.source);
  const descriptor = asElement(binding?.descriptor);
  return hasExactly(binding, ["source", "descriptor"]) && hasExactly(source, ["implementation", "delegateExpression"]) &&
    hasExactly(descriptor, ["protocol", "operation"]) && isScalarString(source.delegateExpression) &&
    (source.implementation === null || isScalarString(source.implementation)) &&
    isScalarString(descriptor.protocol) && isScalarString(descriptor.operation)
    ? {
        implementation: source.implementation as string | null,
        delegateExpression: source.delegateExpression,
        protocol: descriptor.protocol,
        operation: descriptor.operation,
      }
    : undefined;
}

type InertAttribute = Readonly<{ elementType: string; namespaceUri: string; localName: string }>;

/** The namespaces whose names the profile's inert table classifies: BPMN's, Camunda's and Activiti's. */
const profileNamespaces: ReadonlySet<string> = new Set([
  "http://www.omg.org/spec/BPMN/20100524/MODEL", "http://camunda.org/schema/1.0/bpmn", "http://activiti.org/bpmn",
]);

function readInertAttribute(value: ElementRecord): InertAttribute | undefined {
  const name = asElement(value.expandedName);
  return hasExactly(value, ["elementType", "expandedName"]) && hasExactly(name, ["namespaceUri", "localName"]) &&
    isScalarString(value.elementType) && isScalarString(name.namespaceUri) && isScalarString(name.localName)
    ? { elementType: value.elementType, namespaceUri: name.namespaceUri, localName: name.localName }
    : undefined;
}

/**
 * The overlay's canonical order (contracts/README.md): keys compare field by field, `null` before a string
 * and strings by their exact Unicode scalar values, which UTF-16 code-unit order (`<`) does not give past U+D7FF.
 */
function compareKeys(left: ReadonlyArray<string | null>, right: ReadonlyArray<string | null>): number {
  for (const [index, value] of left.entries()) {
    const other = right[index] ?? null;
    if (value === other) continue;
    if (value === null) return -1;
    if (other === null) return 1;
    const [a, b] = [[...value], [...other]];
    for (const [position, scalar] of a.entries()) {
      if (position >= b.length) return 1;
      const difference = scalar.codePointAt(0)! - b[position]!.codePointAt(0)!;
      if (difference !== 0) return difference;
    }
    return a.length - b.length;
  }
  return 0;
}

/** Why `keys` break the overlay's order: a repeated identity (the leading `identity` fields) or a descending pair. */
function orderViolation(keys: ReadonlyArray<ReadonlyArray<string | null>>, identity: number, what: string): string | null {
  for (const [index, key] of keys.entries()) {
    if (index === 0) continue;
    const previous = keys[index - 1]!;
    if (compareKeys(previous.slice(0, identity), key.slice(0, identity)) === 0) return `duplicate ${what}`;
    if (compareKeys(previous, key) > 0) return `${what} out of canonical order`;
  }
  return null;
}

/** The overlay contract's size bound (contracts/README.md), checked before the bytes are decoded. */
const maxOverlayBytes = 65_536;

type OverlayFacts = Pick<ParsedSource, "bindings" | "inertAttributes">;

/** The overlay schema's `identityString`: 1 to 256 Unicode scalar values. */
const isIdentityString = (value: unknown): value is string =>
  typeof value === "string" && value.isWellFormed() && value.length > 0 && [...value].length <= 256;

async function readOverlay(source: KernelSource): Promise<OverlayFacts> {
  if (source.overlay === null) return { bindings: [], inertAttributes: new Set() };
  if (source.overlay.bytes.byteLength > maxOverlayBytes) {
    refuse(ReadRefusalCode.SourceOverlay, `overlay of ${source.overlay.bytes.byteLength} bytes exceeds ${maxOverlayBytes}`);
  }
  if (await sha256Of(source.overlay.bytes) !== source.overlay.sha256) refuse(ReadRefusalCode.SourceOverlay, "overlay digest mismatch");
  let artifact: ElementRecord | undefined;
  try {
    artifact = asElement(parseStrictJson(new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(source.overlay.bytes)));
  } catch {
    refuse(ReadRefusalCode.SourceOverlay, "overlay is not strict UTF-8 JSON");
  }
  const bindingValues = Array.isArray(artifact?.effectBindings) ? artifact.effectBindings : undefined;
  const bindings = (bindingValues ?? []).map(readBinding);
  const attributes = (asElementArray(artifact?.inertAttributes) ?? []).map(readInertAttribute);
  const declared = ["kind", "id", "semanticProfile", "effectBindings", "inertAttributes"];
  if (artifact?.kind !== "bpmnSourceOverlay" || !Object.keys(artifact).every((key) => declared.includes(key)) ||
      bindingValues === undefined || bindings.length > 64 || bindings.includes(undefined) ||
      asElementArray(artifact.inertAttributes) === undefined || attributes.length > 64 || attributes.includes(undefined)) {
    refuse(ReadRefusalCode.SourceOverlay, "overlay does not satisfy the overlay contract");
  }
  const bound = bindings as EffectBinding[];
  const inert = attributes as InertAttribute[];
  const order =
    orderViolation(bound.map((entry) => [entry.implementation, entry.delegateExpression, entry.protocol, entry.operation]), 2, "source binding") ??
    orderViolation(inert.map((entry) => [entry.elementType, entry.namespaceUri, entry.localName]), 3, "inert attribute");
  if (order !== null) refuse(ReadRefusalCode.SourceOverlay, `overlay ${order}`);
  if (!isIdentityString(artifact?.id) || artifact.id !== source.overlay.id) {
    refuse(ReadRefusalCode.SourceOverlay, `overlay id is not the selected overlay id ${JSON.stringify(source.overlay.id)}`);
  }
  if (artifact?.semanticProfile !== source.profile) {
    refuse(ReadRefusalCode.SourceOverlay, `overlay semanticProfile is not the selected profile ${JSON.stringify(source.profile)}`);
  }
  // Names BPMN, CIB or the Activiti alias define are classified by the profile's register-backed inert table (AD1), which an
  // overlay must not bypass; an overlay declares only a foreign product's names inert, per element type.
  const classified = inert.find((entry) => profileNamespaces.has(entry.namespaceUri));
  if (classified !== undefined) {
    refuse(ReadRefusalCode.SourceOverlay, `overlay inert attribute ${classified.namespaceUri}#${classified.localName} is in a namespace the profile classifies`);
  }
  return { bindings: bound, inertAttributes: new Set(inert.map((entry) => `${entry.elementType}#${entry.namespaceUri}#${entry.localName}`)) };
}

/**
 * The parser warnings a relation proves safe, each keyed to the register entry that does; a profile admits one only by
 * selecting that relation, and every other warning refuses as `parser.warning`.
 */
export const ParserWarningException = {
  /** Content inside a User Task's `rendering` is opaque: BPMN 2.0.2 §10.3.3 deploys it without support (CIB-AGR-0025). */
  OpaqueRendering: "CIB-AGR-0025",
  /** A prefixed `messageRef` or `signalRef` the reader binds to an in-document element (`bindReference`, CIB-AGR-0026). */
  BoundReference: "CIB-AGR-0026",
  /** A notation reference CIB deploys unresolved, left naming no element (`isUnreadNotationReference`, CIB-EXT-0064). */
  UnreadNotationReference: "CIB-EXT-0064",
} as const;

/**
 * Reads bytes to a parsed tree, refusing only what cannot be read faithfully; exact bytes stay with the caller.
 * `relations` are the selected profile's, which decide here only the parser-warning exceptions.
 */
export async function parseKernelSource(source: KernelSource, relations: readonly string[]): Promise<ParsedSource> {
  if (source.bytes.byteLength > source.limits.maxBytes) {
    refuse(ReadRefusalCode.SourceTooLarge, `${source.bytes.byteLength} bytes`);
  }
  const sha256 = await sha256Of(source.bytes);
  if (source.expectedSha256 !== undefined && source.expectedSha256 !== sha256) {
    refuse(ReadRefusalCode.SourceIdentityMismatch, `captured ${sha256}`);
  }
  const encoding = declaredSourceEncoding(source.bytes);
  if (encoding !== null && !/^utf-?8$/iu.test(encoding)) refuse(ReadRefusalCode.SourceEncoding, encoding);
  const xml = decodeUtf8(source.bytes);
  if (/<\s*!DOCTYPE\b/iu.test(xml)) refuse(ReadRefusalCode.SourceDoctype, "DOCTYPE present");
  requireDepth(xml);
  refuseAmbiguousBoolean(xml);
  const overlay = await readOverlay(source);

  let imported: Awaited<ReturnType<typeof importBpmnGraph>>;
  try {
    imported = await importBpmnGraph(xml, source.limits.parserDeadlineMs);
  } catch (error: unknown) {
    throw new ReadRefusal(ReadRefusalCode.ParserFailure, null, error instanceof Error ? error.message : "bpmn-moddle import failed");
  }
  const definitions = asElement(imported.rootElement);
  if (definitions === undefined) return refuse(ReadRefusalCode.ParserFailure, "no root element");
  const proves = (relation: string): boolean => relations.includes(relation);
  const unresolvedNotation = new Set<ElementRecord>();
  for (const warning of imported.warnings) {
    if (proves(ParserWarningException.OpaqueRendering) && isOpaqueRenderingWarning(xml, warning.evidence)) continue;
    const reference = imported.references.get(warning);
    if (reference !== undefined && proves(ParserWarningException.UnreadNotationReference) && isUnreadNotationReference(reference)) {
      unresolvedNotation.add(reference.element);
      continue;
    }
    if (reference === undefined || !proves(ParserWarningException.BoundReference)) {
      throw new ReadRefusal(ReadRefusalCode.ParserWarning, warning.element?.id ?? null, warning.evidence);
    }
    bindReference(reference, definitions, imported.located.keys());
  }
  const cardinality = firstContainmentCardinalityMismatch(xml, imported.located);
  if (cardinality !== undefined) {
    refuse(ReadRefusalCode.SourceContainmentCardinality, `${cardinality.property}: ${cardinality.sourceOccurrences} in source, ${cardinality.projectedOccurrences} retained`);
  }
  const schema = firstSchemaViolation(xml);
  if (schema !== undefined) throw new ReadRefusal(ReadRefusalCode.SourceSchema, schema.element, schema.evidence);
  const whitespace = droppedLoopWhitespace(xml);
  if (whitespace !== undefined) throw new ReadRefusal(ReadRefusalCode.SourceLoopBodyWhitespace, whitespace.element, whitespace.evidence);
  return { sha256, definitions, unresolvedNotation, ...overlay };
}
