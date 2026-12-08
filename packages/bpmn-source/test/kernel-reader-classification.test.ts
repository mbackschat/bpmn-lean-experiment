/**
 * The completeness guard of the A1 classification (AD6): every property of every concrete BPMN 2.0.2 type carries an
 * explicit row, so refusal is a decision recorded in `classification.ts` and never the walk's fallback, and every row
 * names a property its type has, so a misspelt row cannot leave the property it meant unclassified.
 */
import assert from "node:assert/strict";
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
