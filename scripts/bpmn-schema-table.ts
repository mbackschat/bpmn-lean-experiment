/**
 * The BPMN 2.0.2 schema table, `packages/bpmn-source/src/bpmn-2.0.2-schema-table.json`, generated from the pinned OMG
 * `BPMN20.xsd` and every schema it includes or imports (`Semantic.xsd`, and the Diagram Interchange schemas
 * `BPMNDI.xsd`, `DI.xsd` and `DC.xsd`): every global element with its type and substitution group, every complex type
 * as declared (its extension base, attributes with their defaults, attribute wildcard, mixed content and content
 * model, a local element's anonymous type included), and every enumerated simple type. Names are keyed by the prefix
 * the namespace's own schema binds (`namespaces`), the BPMN model namespace bare. The kernel reader's `source.schema`
 * check reads it so that an admitted model is valid against `BPMN20.xsd` without a runtime XSD validator
 * (PC-BASIC-04). A schema construct the table cannot express fails generation rather than being skipped.
 *
 * Usage: `node scripts/bpmn-schema-table.ts --write` rewrites the table; `--check` exits 1 when the committed file
 * differs. `scripts/bpmn-schema-table.test.ts` runs the check in the fast suite, so the file is never edited by hand.
 * The schemas are the external OMG corpus (`BPMN_EXTERNAL_ROOT`, default `../oss`); their absence is fatal.
 */
import { createHash } from "node:crypto";
import { readFileSync, writeFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

import type { ComplexType, Occurs, Particle, SchemaTable, Wildcard } from "../packages/bpmn-source/src/kernel-reader/schema.ts";
import { externalRoot } from "./external-root.ts";

export const projectRoot = fileURLToPath(new URL("../", import.meta.url));
export const tablePath = "packages/bpmn-source/src/bpmn-2.0.2-schema-table.json";
export const schemaDirectory = path.join(externalRoot, "omg-bpmn-2.0.2/machine-readable");
const rootSchema = "BPMN20.xsd";
const xsdNamespace = "http://www.w3.org/2001/XMLSchema";

type Node = { name: string; attributes: Record<string, string>; children: Node[] };

/** The schemas use neither comments, CDATA nor text content, so a tag scan reads them completely. */
function parseSchema(text: string): Node {
  const root: Node = { name: "#root", attributes: {}, children: [] };
  const stack: Node[] = [root];
  for (const match of text.matchAll(/<(\/?)xsd:(\w+)((?:\s+[\w:]+\s*=\s*"[^"]*")*)\s*(\/?)>/gu)) {
    const [, closing, name = "", attributeText = "", selfClosing] = match;
    if (closing === "/") {
      stack.pop();
      continue;
    }
    const attributes: Record<string, string> = {};
    for (const [, key = "", value = ""] of attributeText.matchAll(/([\w:]+)\s*=\s*"([^"]*)"/gu)) attributes[key] = value;
    const node: Node = { name, attributes, children: [] };
    stack.at(-1)?.children.push(node);
    if (selfClosing !== "/") stack.push(node);
  }
  return root;
}

/** One schema document: its file, text, target namespace, `elementFormDefault` and prefix bindings. */
type Document = Readonly<{ file: string; text: string; schema: Node; target: string; qualified: boolean;
  bindings: ReadonlyMap<string, string> }>;

/**
 * The schema documents `BPMN20.xsd` reaches through `xsd:include` and `xsd:import`, in first-reached order. A
 * construct the table cannot express fails generation, so a new schema can never be read partially.
 */
function readDocuments(directory: string): Document[] {
  const documents: Document[] = [];
  const pending = [rootSchema];
  for (let file = pending.shift(); file !== undefined; file = pending.shift()) {
    if (documents.some((document) => document.file === file)) continue;
    const text = readFileSync(path.join(directory, file), "utf8");
    const schema = parseSchema(text).children.find((node) => node.name === "schema");
    if (schema === undefined) throw new Error(`${file} has no xsd:schema`);
    const bindings = new Map(Object.entries(schema.attributes).flatMap(([key, value]) =>
      key === "xmlns" ? [["", value] as const] : key.startsWith("xmlns:") ? [[key.slice(6), value] as const] : []));
    if ((schema.attributes["attributeFormDefault"] ?? "unqualified") !== "unqualified") {
      throw new Error(`${file}: qualified local attributes are not supported`);
    }
    documents.push({ file, text, schema, target: schema.attributes["targetNamespace"] ?? "",
      qualified: schema.attributes["elementFormDefault"] === "qualified", bindings });
    for (const node of schema.children) {
      if (!supportedTop.has(node.name)) throw new Error(`${file}: top-level xsd:${node.name} is not supported`);
      if (node.name === "include" || node.name === "import") pending.push(node.attributes["schemaLocation"] ?? "");
    }
    // The reader accepts every `xsi:type` derived from the declared type, which holds only while no derivation is blocked.
    for (const node of [schema, ...descendants(schema)]) {
      if (!supportedNodes.has(node.name)) throw new Error(`${file}: xsd:${node.name} is not supported`);
      const unsupported = ["form", "block", "final", "blockDefault", "finalDefault"].find((name) => node.attributes[name] !== undefined);
      if (unsupported !== undefined) throw new Error(`${file}: xsd:${node.name} ${unsupported} is not supported`);
    }
  }
  return documents;
}

const supportedTop = new Set(["include", "import", "element", "complexType", "simpleType"]);
const supportedNodes = new Set(["schema", "include", "import", "element", "complexType", "complexContent", "extension",
  "sequence", "choice", "any", "anyAttribute", "attribute", "simpleType", "restriction", "enumeration", "union"]);
const descendants = (node: Node): Node[] => node.children.flatMap((child) => [child, ...descendants(child)]);

/**
 * Keys every name by its namespace's canonical prefix, the one the namespace's own schema document binds to it: the
 * BPMN model namespace, bound as the default, keeps bare names, so `tProcess`, `bpmndi:BPMNShape`, `dc:Bounds`.
 */
function canonicalPrefixes(documents: ReadonlyArray<Document>): Map<string, string> {
  const prefixes = new Map<string, string>([[xsdNamespace, "xsd"]]);
  for (const document of documents) {
    const own = [...document.bindings].filter(([, namespace]) => namespace === document.target).map(([prefix]) => prefix);
    const prefix = own[0];
    if (own.length !== 1 || prefix === undefined) throw new Error(`${document.file} binds its target namespace ${own.length} times`);
    const known = prefixes.get(document.target);
    if (known !== undefined && known !== prefix) throw new Error(`${document.file} binds ${document.target} as ${prefix}, not ${known}`);
    prefixes.set(document.target, prefix);
  }
  return prefixes;
}

type Resolver = Readonly<{
  /** The key of a QName written in `document`. */
  qname: (document: Document, qualified: string) => string;
  /** The key of `local` in `namespace`. */
  key: (namespace: string, local: string) => string;
}>;

function resolver(prefixes: ReadonlyMap<string, string>): Resolver {
  const key = (namespace: string, local: string): string => {
    const prefix = prefixes.get(namespace);
    if (prefix === undefined) throw new Error(`namespace ${namespace} has no schema document`);
    return prefix === "" ? local : `${prefix}:${local}`;
  };
  return {
    key,
    qname: (document, qualified) => {
      const separator = qualified.indexOf(":");
      const prefix = separator < 0 ? "" : qualified.slice(0, separator);
      const namespace = document.bindings.get(prefix);
      if (namespace === undefined) throw new Error(`${document.file}: prefix "${prefix}" of ${qualified} is unbound`);
      return key(namespace, qualified.slice(separator + 1));
    },
  };
}

function required(document: Document, node: Node, attribute: string): string {
  const value = node.attributes[attribute];
  if (value === undefined) throw new Error(`${document.file}: xsd:${node.name} ${node.attributes["name"] ?? ""} has no ${attribute}`);
  return value;
}

const occurs = (node: Node): Occurs => ({
  min: Number(node.attributes["minOccurs"] ?? "1"),
  max: node.attributes["maxOccurs"] === "unbounded" ? null : Number(node.attributes["maxOccurs"] ?? "1"),
});

/** A wildcard's namespace constraint, resolved against the target namespace of the document declaring it. */
function wildcard(document: Document, node: Node): Wildcard {
  const namespace = node.attributes["namespace"] ?? "##any";
  if (namespace !== "##any" && namespace !== "##other") throw new Error(`${document.file}: wildcard namespace ${namespace} is not supported`);
  const process = node.attributes["processContents"] ?? "strict";
  if (process !== "strict" && process !== "lax" && process !== "skip") throw new Error(`${document.file}: processContents ${process}`);
  return namespace === "##any" ? { namespace, process } : { namespace, target: document.target, process };
}

const byName = <T>(entries: ReadonlyArray<readonly [string, T]>): Record<string, T> =>
  Object.fromEntries([...entries].sort(([left], [right]) => (left < right ? -1 : left > right ? 1 : 0)));

/** Reads the complex types of the documents, a local element's anonymous type keyed as `<owner type>/<element>`. */
function complexTypes(documents: ReadonlyArray<Document>, resolve: Resolver): Array<readonly [string, ComplexType]> {
  const types: Array<readonly [string, ComplexType]> = [];
  const read = (document: Document, node: Node, key: string): void => {
    const extension = node.children.find((child) => child.name === "complexContent")?.children
      .find((child) => child.name === "extension");
    const body = extension ?? node;
    const particle = (child: Node): Particle | null => {
      switch (child.name) {
        case "element": {
          const reference = child.attributes["ref"];
          if (reference !== undefined) return { kind: "element", name: resolve.qname(document, reference), ...occurs(child) };
          if (!document.qualified) throw new Error(`${document.file}: an unqualified local element is not supported`);
          const local = child.attributes["name"] ?? "";
          const declared = child.attributes["type"];
          const anonymous = child.children.find((grandchild) => grandchild.name === "complexType");
          if ((declared === undefined) === (anonymous === undefined)) throw new Error(`${document.file}: element ${local} needs one type`);
          const type = declared === undefined ? `${key}/${local}` : resolve.qname(document, declared);
          if (anonymous !== undefined) read(document, anonymous, type);
          return { kind: "element", name: resolve.key(document.target, local), type, ...occurs(child) };
        }
        case "sequence":
        case "choice":
          return { kind: child.name, items: child.children.flatMap((item) => particle(item) ?? []), ...occurs(child) };
        case "any":
          return { kind: "any", ...wildcard(document, child), ...occurs(child) };
        default:
          return null;
      }
    };
    const anyAttribute = body.children.find((child) => child.name === "anyAttribute");
    types.push([key, {
      base: extension === undefined ? null : resolve.qname(document, required(document, extension, "base")),
      abstract: node.attributes["abstract"] === "true",
      mixed: node.attributes["mixed"] === "true",
      anyAttribute: anyAttribute === undefined ? null : wildcard(document, anyAttribute),
      attributes: byName(body.children.filter((child) => child.name === "attribute").map((child) =>
        [child.attributes["name"] ?? "", {
          type: child.attributes["type"] === undefined ? "xsd:anySimpleType" : resolve.qname(document, child.attributes["type"]),
          required: child.attributes["use"] === "required",
          ...(child.attributes["default"] === undefined ? {} : { default: child.attributes["default"] }) }] as const)),
      content: body.children.flatMap((child) => particle(child) ?? []),
    }]);
  };
  for (const document of documents) {
    for (const node of document.schema.children.filter((child) => child.name === "complexType")) {
      read(document, node, resolve.key(document.target, node.attributes["name"] ?? ""));
    }
  }
  return types;
}

/**
 * Fails when a type and a base both declare an attribute wildcard: the walk takes the nearest one, which equals their
 * union only while no extension adds a wildcard to an inherited one.
 */
function assertSingleWildcards(types: Readonly<Record<string, ComplexType>>): void {
  for (const [name, type] of Object.entries(types)) {
    if (type.anyAttribute === null) continue;
    for (let base = type.base; base !== null; base = types[base]?.base ?? null) {
      const declared = types[base];
      if (declared === undefined) throw new Error(`${name} extends ${base}, which is not a complex type`);
      if (declared.anyAttribute !== null) throw new Error(`${name} and its base ${base} both declare an attribute wildcard`);
    }
  }
}

/** Generates the table; `directory` holds the pinned schemas. */
export function renderTable(directory: string = schemaDirectory): string {
  const documents = readDocuments(directory);
  const prefixes = canonicalPrefixes(documents);
  const resolve = resolver(prefixes);
  const types = byName(complexTypes(documents, resolve));
  assertSingleWildcards(types);
  const tops = documents.flatMap((document) => document.schema.children.map((node) => ({ document, node })));
  const elements = byName(tops.filter(({ node }) => node.name === "element").map(({ document, node }) => [
    resolve.key(document.target, node.attributes["name"] ?? ""), {
      type: resolve.qname(document, required(document, node, "type")),
      abstract: node.attributes["abstract"] === "true",
      substitutionGroup: node.attributes["substitutionGroup"] === undefined ? null
        : resolve.qname(document, node.attributes["substitutionGroup"]),
    }] as const));
  // An enumeration restricts `xsd:string`; a union with `xsd:anyURI` admits every URI, so its listed values bound nothing.
  const enumerations = byName(tops.filter(({ node }) => node.name === "simpleType").map(({ document, node }) => {
    const restriction = node.children.find((child) => child.name === "restriction");
    const values = restriction?.children.filter((child) => child.name === "enumeration").map((child) => child.attributes["value"] ?? "");
    return [resolve.key(document.target, node.attributes["name"] ?? ""), values ?? null] as const;
  }));
  const table: SchemaTable & Readonly<{ kind: string; source: ReadonlyArray<Readonly<{ artifact: string; sha256: string }>> }> = {
    kind: "bpmnSchemaTable",
    namespaces: byName([...prefixes].filter(([namespace]) => namespace !== xsdNamespace).map(([namespace, prefix]) => [prefix, namespace] as const)),
    source: documents.map((document) => ({ artifact: document.file,
      sha256: createHash("sha256").update(document.text).digest("hex") })),
    elements,
    types,
    enumerations,
  };
  // One type, element or enumeration per line keeps the committed table reviewable as a diff.
  const lines = (entries: Readonly<Record<string, unknown>>): string =>
    Object.entries(entries).map(([key, value]) => `    ${JSON.stringify(key)}: ${JSON.stringify(value)}`).join(",\n");
  return `{
  "kind": ${JSON.stringify(table.kind)},
  "namespaces": ${JSON.stringify(table.namespaces)},
  "source": ${JSON.stringify(table.source)},
  "elements": {
${lines(table.elements)}
  },
  "types": {
${lines(table.types)}
  },
  "enumerations": {
${lines(table.enumerations)}
  }
}
`;
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const target = path.join(projectRoot, tablePath);
  const rendered = renderTable();
  if (process.argv.includes("--write")) writeFileSync(target, rendered);
  else if (rendered !== readFileSync(target, "utf8")) {
    console.error(`${tablePath} is not the generator's output; run node scripts/bpmn-schema-table.ts --write`);
    process.exit(1);
  }
}
