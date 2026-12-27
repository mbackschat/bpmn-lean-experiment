/**
 * The data arrows Camunda Modeler draws into a User Task (CIB-LIM-0202): under a profile selecting the relation the reader
 * carries the task's bare `bpmn:property` without a write, drops each arrow of the exact form before anything reads it and
 * reports it. Every other form, every other Activity and every profile without the relation keeps `reader.unknownProperty`.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { kernelProfileOptions, readKernelProgram } from "@bpmn-lean/bpmn-source";
import type { KernelRead } from "@bpmn-lean/bpmn-source";

type Json = any;
type Accepted = Extract<KernelRead, { kind: "read" }>;

const relation = "CIB-LIM-0202";

/** A process holding `body` and the Data Object `O` with its Reference `R`, then `artifacts`; `roots` stand before it. */
const model = (body: string, roots = "", artifacts = ""): string => `<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn"
  xmlns:c="http://camunda.org/schema/1.0/bpmn" xmlns:activiti="http://activiti.org/bpmn" xmlns:x="urn:x"
  xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance" id="D" targetNamespace="urn:t">
${roots}<bpmn:process id="P" isExecutable="true">${body}<bpmn:dataObject id="O" name="request"/>
<bpmn:dataObjectReference id="R" name="request" dataObjectRef="O"/>${artifacts}</bpmn:process></bpmn:definitions>`;

const read = (xml: string, relations: readonly string[] = [relation]): Promise<KernelRead> => readKernelProgram({
  bytes: new TextEncoder().encode(xml), overlay: null, profile: "drawn-data", limits: { maxBytes: 1 << 20, parserDeadlineMs: 2_000 },
}, kernelProfileOptions(relations));

async function accepted(xml: string): Promise<Accepted> {
  const result = await read(xml);
  assert.equal(result.kind, "read", JSON.stringify(result));
  return result as Accepted;
}

const placeholder = `<bpmn:property id="Prop" name="__targetRef_placeholder"/>`;
const arrow = (id: string, source = "R", target = "Prop", more = ""): string =>
  `<bpmn:dataInputAssociation id="${id}"><bpmn:sourceRef>${source}</bpmn:sourceRef><bpmn:targetRef>${target}</bpmn:targetRef>${more}</bpmn:dataInputAssociation>`;
const task = (content: string, type = "userTask"): string => `<bpmn:${type} id="T">${content}</bpmn:${type}>`;

const activityOf = (read: Accepted, id = "T"): Json => (read.program as Json).elements
  .map((element: Json) => element.activity).find((activity: Json) => activity?.header.id === id).payload;

test("a bare property on a User Task is carried without a write, with and without a name", async () => {
  for (const [property, name] of [[placeholder, "__targetRef_placeholder"], [`<bpmn:property id="Prop"/>`, null]] as const) {
    const result = await accepted(model(task(property)));
    assert.deepEqual(activityOf(result).work.user.payload.properties, [{ id: "Prop", name, write: null }]);
    assert.deepEqual(result.notices, []);
  }
  assert.deepEqual((await accepted(model(task("")))).notices, []);
});

test("a drawn arrow leaves no mapping and no declaration of its source, and one notice that names the source", async () => {
  const bare = await accepted(model(task(placeholder)));
  const store = `<bpmn:dataStore id="DS" name="ledger"/>`;
  const drawn: Array<[string, string, string[]]> = [
    [task(placeholder + arrow("A")), "", ["R"]],
    [task(placeholder + arrow("A").replace(` id="A"`, "")), "", ["R"]],
    [task(placeholder + arrow("B") + arrow("A", "O") + arrow("C")), "", ["R", "O", "R"]],
    [`${task(placeholder + arrow("A", "SR"))}<bpmn:dataStoreReference id="SR" dataStoreRef="DS"/>`, store, ["SR"]],
    [`${task(placeholder + arrow("A", "SR"))}<bpmn:dataStoreReference id="SR"/>`, "", ["SR"]],
    [task(placeholder + arrow("A", "DS")), store, ["DS"]],
  ];
  for (const [body, roots, sources] of drawn) {
    const result = await accepted(model(body, roots));
    assert.deepEqual(activityOf(result), activityOf(bare), body);
    assert.deepEqual((result.program as Json).declarations, (bare.program as Json).declarations, body);
    assert.deepEqual(result.notices, sources.map((detail) => ({ code: "reader.dataArrowIgnored", element: "T", detail })), body);
  }
});

test("a drawn arrow inside a Sub-Process may start at an item of any Scope around it, and an arrow out of the task is kept", async () => {
  const inner = `<bpmn:property id="Own"/>${task(placeholder + arrow("A") + arrow("B", "Own") + arrow("C", "Kept"))}`;
  const nested = await accepted(model(`<bpmn:property id="Kept"/><bpmn:subProcess id="Sub">${inner}</bpmn:subProcess>`));
  assert.deepEqual(nested.notices.map(({ detail }) => detail), ["R", "Own", "Kept"]);
  const both = await accepted(model(task(`${placeholder}${arrow("A")}<bpmn:dataOutputAssociation id="Out"><bpmn:targetRef>R</bpmn:targetRef></bpmn:dataOutputAssociation>`)));
  assert.deepEqual([activityOf(both).envelope.inputs, activityOf(both).envelope.outputs.map(({ target }: Json) => target)], [[], ["O"]]);
});

const loop = (attributes: string, content = ""): string =>
  `<bpmn:multiInstanceLoopCharacteristics ${attributes}>${content}</bpmn:multiInstanceLoopCharacteristics>`;

test("a drawn arrow is no collection and no item of the task's loop", async () => {
  const looping = (inputs: string): string => model(task(`${inputs}${loop(`camunda:collection="items" camunda:elementVariable="item"`)}`));
  const [drawn, bare] = [await accepted(looping(placeholder + arrow("A"))), await accepted(looping(placeholder))];
  assert.deepEqual(activityOf(drawn), activityOf(bare));
  assert.deepEqual(activityOf(drawn).envelope.multiInstance.associations, []);
});

const expression = `<bpmn:transformation xsi:type="bpmn:tFormalExpression">x</bpmn:transformation>`;
const io = `<bpmn:ioSpecification id="IO"><bpmn:inputSet id="IS"/><bpmn:outputSet id="OS"/></bpmn:ioSpecification>`;
const attributed = (attributes: string): string => `<bpmn:property id="Prop" name="p" ${attributes}/>`;
const containing = (content: string): string => `<bpmn:property id="Prop" name="p">${content}</bpmn:property>`;

/** Each form as the content of the User Task `T`, or a whole process body holding it, with its roots. */
const refused: ReadonlyArray<Readonly<{ description: string; content?: string; body?: string; roots?: string; artifacts?: string }>> = [
  { description: "a property without an id", content: `<bpmn:property name="p"/>` },
  { description: "a property with an itemSubjectRef", content: attributed(`itemSubjectRef="Item"`), roots: `<bpmn:itemDefinition id="Item"/>` },
  { description: "a property with a dataState", content: containing(`<bpmn:dataState id="State"/>`) },
  { description: "a property with documentation", content: containing(`<bpmn:documentation>why</bpmn:documentation>`) },
  { description: "a property with extension elements", content: containing(`<bpmn:extensionElements><x:y/></bpmn:extensionElements>`) },
  { description: "a property with an attribute of another namespace", content: attributed(`x:y="1"`) },
  ...["src", "srcExpr", "dst", "dstExpr", "link", "linkExpr", "type"].map((name) =>
    ({ description: `a property with camunda:${name}`, content: attributed(`camunda:${name}="v"`) })),
  { description: "a property with camunda:src under another prefix", content: attributed(`c:src="v"`) },
  { description: "a property with activiti:src", content: attributed(`activiti:src="v"`) },
  { description: "one bare property beside one that writes", content: `${placeholder}<bpmn:property id="Q" camunda:src="v"/>` },
  { description: "an arrow without a source", content: `${placeholder}<bpmn:dataInputAssociation id="A"><bpmn:targetRef>Prop</bpmn:targetRef></bpmn:dataInputAssociation>` },
  { description: "an arrow with two sources", content: placeholder + arrow("A").replace("<bpmn:targetRef>", "<bpmn:sourceRef>O</bpmn:sourceRef><bpmn:targetRef>") },
  { description: "an arrow with a transformation", content: placeholder + arrow("A", "R", "Prop", expression) },
  { description: "an arrow with an assignment", content: placeholder + arrow("A", "R", "Prop",
    `<bpmn:assignment id="As"><bpmn:from xsi:type="bpmn:tFormalExpression">a</bpmn:from><bpmn:to xsi:type="bpmn:tFormalExpression">b</bpmn:to></bpmn:assignment>`) },
  { description: "an arrow with an attribute of another namespace", content: placeholder + arrow("A").replace(` id="A"`, ` id="A" x:y="1"`) },
  { description: "one exact arrow beside one into another item", content: placeholder + arrow("A") + arrow("B", "R", "O") },
  { description: "an arrow from an item of a Sub-Process beside the task",
    body: `${task(placeholder + arrow("A", "Inner"))}<bpmn:subProcess id="Sub"><bpmn:dataObject id="Inner"/></bpmn:subProcess>` },
  { description: "an arrow from a Data Store Reference of a Sub-Process beside the task",
    body: `${task(placeholder + arrow("A", "SR"))}<bpmn:subProcess id="Sub"><bpmn:dataStoreReference id="SR"/></bpmn:subProcess>` },
  { description: "an arrow from a reference bound to no Data Object",
    body: `${task(placeholder + arrow("A", "Loose"))}<bpmn:dataObjectReference id="Loose"/>` },
  { description: "an arrow from the property itself", content: placeholder + arrow("A", "Prop") },
  { description: "a property an output association reads", content: `${placeholder}<bpmn:dataOutputAssociation id="Out"><bpmn:sourceRef>Prop</bpmn:sourceRef><bpmn:targetRef>R</bpmn:targetRef></bpmn:dataOutputAssociation>` },
  { description: "a property an arrow of another task enters", body: `${task(placeholder)}<bpmn:userTask id="U">${arrow("A")}</bpmn:userTask>` },
  { description: "a property an Association names", content: placeholder,
    artifacts: `<bpmn:textAnnotation id="Note"/><bpmn:association id="As" sourceRef="Prop" targetRef="Note"/>` },
  { description: "an ioSpecification beside the property", content: io + placeholder },
  { description: "a property its loop reads as its collection", content: placeholder + arrow("A") + loop("", `<bpmn:loopDataInputRef>Prop</bpmn:loopDataInputRef>`) },
  { description: "an arrow from the item of the task's loop", content: placeholder + arrow("A", "Each") + loop(`camunda:collection="items"`, `<bpmn:inputDataItem id="Each"/>`) },
];

for (const { description, content = "", body = task(content), roots, artifacts } of refused) {
  test(`${description} keeps reader.unknownProperty`, async () => {
    const result = await read(model(body, roots, artifacts));
    assert.deepEqual([result.kind, result.kind === "refused" ? [result.code, result.element, result.evidence] : null],
      ["refused", ["reader.unknownProperty", "T", "bpmn:UserTask.properties"]], JSON.stringify(result));
  });
}

test("every other Activity type refuses the form a User Task may carry", async () => {
  for (const type of ["task", "manualTask", "serviceTask", "sendTask", "receiveTask", "scriptTask", "businessRuleTask", "callActivity"]) {
    const result = await read(model(task(placeholder + arrow("A"), type)));
    assert.equal(result.kind === "refused" ? result.code : result.kind, "reader.unknownProperty", type);
  }
});

test("a profile without the relation refuses every property on a task", async () => {
  for (const content of [placeholder, placeholder + arrow("A"), ...refused.flatMap((row) => row.content ?? [])]) {
    const result = await read(model(task(content), `<bpmn:itemDefinition id="Item"/>`), []);
    assert.equal(result.kind === "refused" ? result.code : result.kind, "reader.unknownProperty", content);
  }
});
