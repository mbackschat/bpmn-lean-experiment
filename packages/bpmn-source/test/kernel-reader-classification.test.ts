/**
 * The completeness guard of the A1 classification (AD6): every property of every concrete BPMN 2.0.2 type carries an
 * explicit row, so refusal is a decision recorded in `classification.ts` and never the walk's fallback, and every row
 * names a property its type has, so a misspelt row cannot leave the property it meant unclassified. A consumed row names
 * a property some reader access reads, or a child the containment walk classifies itself, and a typing row cites the
 * contract that lets the reader leave it unread, so neither class can hide a property the reader drops.
 */
import assert from "node:assert/strict";
import { readdirSync, readFileSync } from "node:fs";
import { test } from "node:test";

import { BpmnModdle } from "bpmn-moddle";

import tableJson from "../src/bpmn-2.0.2-schema-table.json" with { type: "json" };

type Element = Readonly<Record<string, unknown>> & Readonly<{
  $descriptor: Readonly<{ properties: ReadonlyArray<Readonly<{ name: string; isVirtual?: boolean }>> }>;
}>;
type Containment = Readonly<{ propertyClass: (element: Element, property: string) => unknown }>;
type Classification = Readonly<{ propertyClasses: ReadonlyMap<string, unknown> }>;
type Descriptor = Readonly<{ bpmn202ModdleDescriptor: object }>;

const compiled = async <T>(path: string): Promise<T> => (await import(new URL(`../dist/${path}`, import.meta.url).href)) as T;
const { propertyClass } = await compiled<Containment>("kernel-reader/containment.js");
const { propertyClasses } = await compiled<Classification>("kernel-reader/classification.js");
const { bpmn202ModdleDescriptor } = await compiled<Descriptor>("bpmn-2.0.2-moddle-descriptor.js");
const { bpmnElementTypes } = await compiled<Readonly<{ bpmnElementTypes: ReadonlyArray<string> }>>("kernel-reader/element-types.js");

const moddle = new BpmnModdle({ bpmn: bpmn202ModdleDescriptor });
type SchemaType = Readonly<{ base: string | null; abstract: boolean; mixed: boolean; attributes: Readonly<Record<string, unknown>> }>;
const table = tableJson as unknown as Readonly<{ types: Readonly<Record<string, SchemaType>> }>;
/** The walk meets only what the parser creates, so the guard covers the parser's concrete types. */
const concrete = (bpmn202ModdleDescriptor as Readonly<{ types: ReadonlyArray<Readonly<{ name: string; isAbstract?: boolean }>> }>).types
  .filter((type) => type.isAbstract !== true).map((type) => `bpmn:${type.name}`);
test("the owned element-type list is every concrete type of the parser descriptor", () => {
  assert.deepEqual([...bpmnElementTypes], [...concrete].sort());
});

const create = (type: string): Element => (moddle as unknown as Readonly<{ create: (type: string) => unknown }>).create(type) as Element;
const creatable = (type: string): boolean => {
  try {
    create(type);
    return true;
  } catch {
    return false;
  }
};
const ownProperties = (element: Element): ReadonlyArray<string> =>
  element.$descriptor.properties.filter((property) => property.isVirtual !== true).map((property) => property.name);

test("every concrete schema type is a type the parser creates, or text content it reads as its owner's string", () => {
  // `tScript` and `tText` are such content: `bpmn-moddle` reads them as `ScriptTask.script` and `TextAnnotation.text`.
  const textOnly = (type: SchemaType): boolean => type.base === null && type.mixed && Object.keys(type.attributes).length === 0;
  // The table keys the BPMN model namespace bare; the prefixed Diagram Interchange types are no parser type of this walk.
  const missing = Object.entries(table.types)
    .filter(([name, type]) => !name.includes(":") && !type.abstract && !creatable(`bpmn:${name.slice(1)}`) && !textOnly(type)).map(([name]) => name);
  assert.deepEqual(missing, []);
});

/** Every property of the given concrete types that `classify` leaves without a row, as `bpmn:Type.property`. */
const unclassifiedOf = (types: ReadonlyArray<string>, classify: (element: Element, property: string) => unknown): string[] =>
  types.flatMap((type) => {
    const element = create(type);
    return ownProperties(element).filter((property) => classify(element, property) === undefined).map((property) => `${type}.${property}`);
  });

/** Every row key that names no property of a type the parser creates. */
const staleOf = (keys: Iterable<string>): string[] => [...keys].filter((key) => {
  const [type = "", property = ""] = key.split(".");
  return !creatable(`bpmn:${type}`) || !ownProperties(create(`bpmn:${type}`)).includes(property);
});

test("every property of every concrete BPMN 2.0.2 type has a classification row", () => {
  assert.ok(concrete.length > 100, `the parser declares ${concrete.length} concrete types`);
  assert.deepEqual(unclassifiedOf(concrete, propertyClass), []);
});

test("every classification row names a property of a BPMN 2.0.2 type", () => {
  assert.deepEqual(staleOf(propertyClasses.keys()), []);
});

test("the completeness checks report a removed row and a misspelt one", () => {
  // The seeded violations: one property's row withheld from the real lookup, and two rows naming nothing.
  const withheld = (element: Element, property: string): unknown =>
    element.$type === "bpmn:SequenceFlow" && property === "isImmediate" ? undefined : propertyClass(element, property);
  assert.deepEqual(unclassifiedOf(["bpmn:SequenceFlow"], withheld), ["bpmn:SequenceFlow.isImmediate"]);
  assert.deepEqual(staleOf(["SequenceFlow.isImmediat", "NoSuchType.name", "SequenceFlow.isImmediate"]),
    ["SequenceFlow.isImmediat", "NoSuchType.name"]);
});

type Row = Readonly<{ tag: string; contract?: string }>;
const readerDirectory = new URL("../src/kernel-reader/", import.meta.url);
/** The reader's own sources: the table itself names every property, so it is no evidence that one is read. */
const readerSources = (): ReadonlyArray<string> => readdirSync(readerDirectory).filter((name) => name.endsWith(".ts") && name !== "classification.ts")
  .map((name) => readFileSync(new URL(name, readerDirectory), "utf8"));

/**
 * The property names `source` reads: every identifier after `.` or `?.` and every quoted string, outside comments. A
 * template's text counts as code, which can only add names; no name in a comment counts.
 */
function readNames(source: string): ReadonlySet<string> {
  const names = new Set<string>();
  let index = 0;
  while (index < source.length) {
    const char = source[index] ?? "";
    const next = source[index + 1] ?? "";
    if (char === "/" && next === "/") index = source.indexOf("\n", index) === -1 ? source.length : source.indexOf("\n", index);
    else if (char === "/" && next === "*") index = source.indexOf("*/", index + 2) + 2;
    else if (char === "\"" || char === "'") {
      let end = index + 1;
      while (end < source.length && source[end] !== char) end += source[end] === "\\" ? 2 : 1;
      names.add(source.slice(index + 1, end));
      index = end + 1;
    } else if (char === ".") {
      const name = /^\.\??\.?([A-Za-z_$][\w$]*)/.exec(source.slice(index, index + 80))?.[1];
      if (name !== undefined) names.add(name);
      index += 1;
    } else index += 1;
  }
  return names;
}

/** A containment property the walk descends into: a non-reference one whose value holds BPMN elements. */
const containmentProperty = (type: string, property: string): boolean => {
  const descriptor = create(`bpmn:${type}`).$descriptor as unknown as Readonly<{
    propertiesByName: Readonly<Record<string, Readonly<{ isReference?: boolean; type?: string }> | undefined>>;
  }>;
  const declared = descriptor.propertiesByName[property];
  return declared !== undefined && declared.isReference !== true && /^(bpmn:)?[A-Z]/.test(declared.type ?? "") &&
    !/^(String|Boolean|Integer|Real|Element)$/.test(declared.type ?? "");
};

/** Every consumed row of `rows` whose property no reader source reads and the walk does not descend into. */
const unreadConsumedOf = (rows: ReadonlyMap<string, unknown>, sources: ReadonlyArray<string>): string[] => {
  const read = new Set(sources.flatMap((source) => [...readNames(source)]));
  return [...rows].filter(([, row]) => (row as Row).tag === "consumed").map(([key]) => key).filter((key) => {
    const [type = "", property = ""] = key.split(".");
    return !read.has(property) && !containmentProperty(type, property);
  });
};

test("every consumed row names a property a reader access reads, or a child the containment walk visits", () => {
  assert.deepEqual(unreadConsumedOf(propertyClasses, readerSources()), []);
});

const registerHeadings = (): ReadonlySet<string> => new Set([...readFileSync(new URL("../../../docs/CIB-BPMN-RELATION-REGISTER.md", import.meta.url), "utf8")
  .matchAll(/^### (CIB-[A-Z]+-\d{4}) —/gm)].map((match) => match[1] ?? ""));
/**
 * BPMN 2.0.2 §13.1 calls DataState, IORules, Ad-Hoc Processes, a Physical `itemKind` and four attributes non-operational,
 * which a Process Execution Conformance implementation MAY ignore (`BPMN-2.0.2.md:12224-12244`); of the typing rows'
 * properties it names `dataState` alone, `itemKind` only for one value.
 */
const nonOperational: ReadonlySet<string> = new Set(["dataState"]);

/** Every typing row of `rows` without a contract that cites a register entry in `headings` or §13.1's list. */
const uncitedTypingOf = (rows: ReadonlyMap<string, unknown>, headings: ReadonlySet<string>): string[] =>
  [...rows].filter(([, row]) => (row as Row).tag === "typing").filter(([key, row]) => {
    const contract = (row as Row).contract ?? "";
    return contract === "BPMN-2.0.2 §13.1" ? !nonOperational.has(key.split(".")[1] ?? "") : !headings.has(contract);
  }).map(([key]) => key);

test("every typing row cites its contract: BPMN 2.0.2 §13.1's conceptual-only list or a register entry", () => {
  assert.deepEqual(uncitedTypingOf(propertyClasses, registerHeadings()), []);
});

test("the read and contract checks report an unread consumed row and an uncited typing row", () => {
  // The seeded violations: the reader with its Correlation Property reads withheld, as before they were carried (the
  // first run of this guard found both rows unread), a consumed row of an attribute nothing reads, a typing row
  // without a contract, one citing a missing entry and one citing §13.1 for a property it does not list.
  const withheld = readerSources().map((source) => source.replaceAll("\"correlationPropertyRef\"", "\"\""));
  const seeded = new Map<string, Row>([
    ["CorrelationKey.correlationPropertyRef", { tag: "consumed" }],
    ["CorrelationPropertyBinding.correlationPropertyRef", { tag: "consumed" }],
    ["Process.flowElements", { tag: "consumed" }],
    ["SequenceFlow.unreadSeeded", { tag: "consumed" }],
    ["Error.structureRef", { tag: "typing" }],
    ["Signal.structureRef", { tag: "typing", contract: "CIB-LIM-9999" }],
    ["ItemDefinition.itemKind", { tag: "typing", contract: "BPMN-2.0.2 §13.1" }],
    ["DataInput.dataState", { tag: "typing", contract: "BPMN-2.0.2 §13.1" }],
    ["Operation.outMessageRef", { tag: "typing", contract: "CIB-LIM-0066" }],
  ]);
  assert.deepEqual(unreadConsumedOf(seeded, withheld),
    ["CorrelationKey.correlationPropertyRef", "CorrelationPropertyBinding.correlationPropertyRef", "SequenceFlow.unreadSeeded"]);
  assert.deepEqual(uncitedTypingOf(seeded, registerHeadings()), ["Error.structureRef", "Signal.structureRef", "ItemDefinition.itemKind"]);
});
