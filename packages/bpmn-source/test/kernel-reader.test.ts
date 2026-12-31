/** Locks the BPMN-to-kernel-IL reader's boundary: it reads every BPMN fact and refuses only what it cannot read. */
import assert from "node:assert/strict";
import { readdir, readFile } from "node:fs/promises";
import { test } from "node:test";

import { kernelProfileOptions, readKernelProgram, ReadRefusalCode } from "@bpmn-lean/bpmn-source";
import type { KernelJson, KernelProfileOptions, KernelRead } from "@bpmn-lean/bpmn-source";

const { bpmnElementTypes } = (await import(new URL("../dist/kernel-reader/element-types.js", import.meta.url).href)) as
  Readonly<{ bpmnElementTypes: ReadonlyArray<string> }>;

type Json = Record<string, any>;

const camunda = "http://camunda.org/schema/1.0/bpmn";

function model(body: string, roots = ""): string {
  return `<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="${camunda}" id="D" targetNamespace="urn:t">
${roots}<bpmn:process id="P" isExecutable="true">${body}</bpmn:process></bpmn:definitions>`;
}

/** The same model with its Definitions naming the Simple Boolean language, the only one the reader parses. */
const declared = (xml: string): string => xml.replace(`id="D"`, `id="D" expressionLanguage="urn:bpmn-lean:expression:simple-boolean:v1"`);

const read = (xml: string, profile = "any-profile", relations: readonly string[] = []): Promise<KernelRead> => readKernelProgram({
  bytes: new TextEncoder().encode(xml),
  overlay: null,
  profile,
  limits: { maxBytes: 1 << 20, parserDeadlineMs: 2_000 },
}, kernelProfileOptions(relations));

async function program(xml: string, relations: readonly string[] = []): Promise<Json> {
  const result = await read(xml, "any-profile", relations);
  assert.equal(result.kind, "read", JSON.stringify(result));
  return (result as Extract<KernelRead, { kind: "read" }>).program as Json;
}

async function refusal(xml: string): Promise<string> {
  const result = await read(xml);
  assert.equal(result.kind, "refused", JSON.stringify(result));
  return (result as Extract<KernelRead, { kind: "refused" }>).code;
}

const element = (p: Json, id: string): Json => {
  const found = p.elements.find((entry: Json) => (Object.values(entry)[0] as Json).header.id === id);
  assert.ok(found, `element ${id}`);
  return found;
};

test("an accepted read always holds its notices, an empty list when there is none", async () => {
  const result = await read(model(`<bpmn:startEvent id="S"/><bpmn:endEvent id="E"/><bpmn:sequenceFlow id="f" sourceRef="S" targetRef="E"/>`));
  assert.equal(result.kind, "read", JSON.stringify(result));
  assert.deepEqual((result as Extract<KernelRead, { kind: "read" }>).notices, []);
});

// BPMN 2.0.2 §10.9 (`BPMN-2.0.2.md:9254`): an executable Process reads an absent `isImmediate` as true; a false one is
// carried for admission to refuse under every profile (`flow.notImmediate`, CIB-LIM-0073).
test("a Sequence Flow's isImmediate is carried, an absent one as true", async () => {
  const p = await program(model(`<bpmn:startEvent id="S"/><bpmn:task id="T"/><bpmn:task id="U"/><bpmn:endEvent id="E"/>
    <bpmn:sequenceFlow id="absent" sourceRef="S" targetRef="T"/>
    <bpmn:sequenceFlow id="held" sourceRef="T" targetRef="U" isImmediate="true"/>
    <bpmn:sequenceFlow id="released" sourceRef="U" targetRef="E" isImmediate="false"/>`));
  assert.deepEqual(p.flows.map((entry: Json) => [entry.id, entry.immediate]), [["absent", true], ["held", true], ["released", false]]);
});

test("exclusive and inclusive gateways keep document order of their candidates", async () => {
  const p = await program(declared(model(`<bpmn:startEvent id="S"/>
    <bpmn:exclusiveGateway id="X" default="z"/><bpmn:inclusiveGateway id="I"/><bpmn:endEvent id="E"/>
    <bpmn:sequenceFlow id="s" sourceRef="S" targetRef="X"/>
    <bpmn:sequenceFlow id="b" sourceRef="X" targetRef="I"><bpmn:conditionExpression xsi:type="bpmn:tFormalExpression" xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance">isPresent(a)</bpmn:conditionExpression></bpmn:sequenceFlow>
    <bpmn:sequenceFlow id="a" sourceRef="X" targetRef="I"><bpmn:conditionExpression xsi:type="bpmn:tFormalExpression" xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance">isNull(a)</bpmn:conditionExpression></bpmn:sequenceFlow>
    <bpmn:sequenceFlow id="z" sourceRef="X" targetRef="I"/>
    <bpmn:sequenceFlow id="q" sourceRef="I" targetRef="E"><bpmn:conditionExpression xsi:type="bpmn:tFormalExpression" xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance">true</bpmn:conditionExpression></bpmn:sequenceFlow>
    <bpmn:sequenceFlow id="p" sourceRef="I" targetRef="E"><bpmn:conditionExpression xsi:type="bpmn:tFormalExpression" xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance">false</bpmn:conditionExpression></bpmn:sequenceFlow>`)));
  assert.deepEqual(element(p, "X").gateway.payload.kind, { exclusive: { candidates: ["b", "a"], default: "z" } });
  assert.deepEqual(element(p, "I").gateway.payload.kind, { inclusive: { candidates: ["q", "p"], default: null } });
  const flow = (id: string): Json => p.flows.find((entry: Json) => entry.id === id);
  assert.deepEqual(flow("b").condition, { simpleBoolean: { body: { isPresent: { name: "a" } } } });
  assert.equal(flow("z").condition, null);
});

test("a non-instantiating Event-Based Gateway: its arms are the targets of its outgoing flows", async () => {
  const p = await program(model(`<bpmn:eventBasedGateway id="G"/><bpmn:intermediateCatchEvent id="C"><bpmn:messageEventDefinition messageRef="M"/></bpmn:intermediateCatchEvent>
    <bpmn:sequenceFlow id="f" sourceRef="G" targetRef="C"/>`, `<bpmn:message id="M"/>`));
  assert.deepEqual(element(p, "G").gateway.payload.kind, { eventBased: { instantiation: "none" } });
  assert.deepEqual(element(p, "G").gateway.payload.outgoing, ["f"]);
});

test("every element header names its source identifier, and a called process its definition", async () => {
  const xml = `<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" id="D" targetNamespace="urn:t">
<bpmn:process id="P" isExecutable="true"><bpmn:callActivity id="Call" calledElement="Q"/></bpmn:process>
<bpmn:process id="Q" isExecutable="true"><bpmn:task id="Inner"/></bpmn:process></bpmn:definitions>`;
  const p = await program(xml);
  assert.deepEqual(element(p, "Call").activity.header, { id: "Call", origin: { definition: null, sourceId: "Call" }, sourceType: "callActivity", parent: null });
  assert.deepEqual(p.processes, [{
    definition: { key: "Q", namespace: "urn:t", version: null, versionTag: null, deployment: null, tenant: null, sourceSha256: null },
    children: ["Inner"],
    variables: [],
    executable: true,
    declarations: [],
    priorities: { job: null, task: null }, listeners: [],
  }]);
});

test("a process's camunda:versionTag is carried: a called process's in its definition, the root's in the program's identity", async () => {
  const xml = (rootTag: string): string => `<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="${camunda}" id="D" targetNamespace="urn:t">
<bpmn:process id="P" isExecutable="true"${rootTag}><bpmn:callActivity id="Call" calledElement="Q"/></bpmn:process>
<bpmn:process id="Q" isExecutable="true" camunda:versionTag="stable"><bpmn:task id="Inner"/></bpmn:process></bpmn:definitions>`;
  const tagged = await read(xml(` camunda:versionTag="v7"`));
  assert.equal(tagged.kind, "read", JSON.stringify(tagged));
  const { program: p } = tagged as Extract<KernelRead, { kind: "read" }>;
  assert.deepEqual([(p as Json).identity.version, (p as Json).identity.versionTag], [null, "v7"]);
  assert.equal((p as Json).processes[0].definition.versionTag, "stable");
  const untagged = (await read(xml(""))) as Extract<KernelRead, { kind: "read" }>;
  assert.equal((untagged.program as Json).identity.versionTag, null);
});

test("each process and Sub-Process declares its Properties, Data Objects and a process its Data Inputs and Outputs", async () => {
  const xml = `<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" id="D" targetNamespace="urn:t">
<bpmn:process id="P" isExecutable="true"><bpmn:property id="Prop"/><bpmn:dataObject id="Obj"/>
  <bpmn:dataObjectReference id="ObjRef" dataObjectRef="Obj"/><bpmn:dataStoreReference id="Store"/>
  <bpmn:subProcess id="Sub"><bpmn:property id="SubProp"/><bpmn:dataObject id="Inner"/>
    <bpmn:subProcess id="Nested"><bpmn:dataObject id="Deep"/></bpmn:subProcess></bpmn:subProcess>
  <bpmn:callActivity id="Call" calledElement="Q"/></bpmn:process>
<bpmn:process id="Q" isExecutable="true"><bpmn:ioSpecification><bpmn:dataInput id="In"/><bpmn:dataOutput id="Out"/>
  <bpmn:inputSet><bpmn:dataInputRefs>In</bpmn:dataInputRefs></bpmn:inputSet><bpmn:outputSet><bpmn:dataOutputRefs>Out</bpmn:dataOutputRefs></bpmn:outputSet>
  </bpmn:ioSpecification><bpmn:property id="QProp"/><bpmn:task id="T"/></bpmn:process></bpmn:definitions>`;
  const p = await program(xml);
  assert.deepEqual(p.variables, ["Obj", "Prop"]);
  assert.deepEqual(element(p, "Sub").scope.payload.items, ["Inner", "SubProp"]);
  assert.deepEqual(element(p, "Nested").scope.payload.items, ["Deep"]);
  assert.deepEqual(p.processes[0].variables, ["In", "Out", "QProp"]);
});

test("a Data Object reference names the Data Object it references wherever it stands", async () => {
  const p = await program(model(`<bpmn:dataObject id="Obj"/>
    <bpmn:subProcess id="Sub"><bpmn:dataObjectReference id="Ref" dataObjectRef="Obj"/>
      <bpmn:userTask id="U"><bpmn:ioSpecification><bpmn:dataInput id="I"/><bpmn:dataOutput id="O"/><bpmn:inputSet><bpmn:dataInputRefs>I</bpmn:dataInputRefs></bpmn:inputSet><bpmn:outputSet><bpmn:dataOutputRefs>O</bpmn:dataOutputRefs></bpmn:outputSet></bpmn:ioSpecification>
        <bpmn:dataInputAssociation><bpmn:sourceRef>Ref</bpmn:sourceRef><bpmn:targetRef>I</bpmn:targetRef></bpmn:dataInputAssociation>
        <bpmn:dataOutputAssociation><bpmn:sourceRef>O</bpmn:sourceRef><bpmn:targetRef>Ref</bpmn:targetRef></bpmn:dataOutputAssociation></bpmn:userTask>
    </bpmn:subProcess>`));
  assert.deepEqual(element(p, "Sub").scope.payload.items, []);
  const envelope = element(p, "U").activity.payload.envelope;
  assert.deepEqual([envelope.inputs[0].source, envelope.outputs[0].target], [{ expression: { body: { variable: { name: "Obj" } } } }, "Obj"]);
});

test("each mapping names the syntax that wrote it", async () => {
  const p = await program(model(`<bpmn:property id="Prop"/>
    <bpmn:userTask id="U"><bpmn:extensionElements><camunda:inputOutput><camunda:inputParameter name="x">\${y}</camunda:inputParameter></camunda:inputOutput></bpmn:extensionElements>
      <bpmn:ioSpecification><bpmn:dataInput id="I"/><bpmn:inputSet><bpmn:dataInputRefs>I</bpmn:dataInputRefs></bpmn:inputSet><bpmn:outputSet/></bpmn:ioSpecification>
      <bpmn:dataInputAssociation><bpmn:sourceRef>Prop</bpmn:sourceRef><bpmn:targetRef>I</bpmn:targetRef></bpmn:dataInputAssociation></bpmn:userTask>
    <bpmn:callActivity id="Call" calledElement="Other" camunda:calledElementTenantId="\${tenant}">
      <bpmn:extensionElements><camunda:in source="a" target="b"/><camunda:out sourceExpression="\${c}" target="d"/></bpmn:extensionElements></bpmn:callActivity>`));
  assert.deepEqual(element(p, "U").activity.payload.envelope.inputs, [
    { target: "I", source: { expression: { body: { variable: { name: "Prop" } } } }, dialect: "dataAssociation", sources: ["Prop"], scopeLocal: false },
    { target: "x", source: { expression: { body: { variable: { name: "y" } } } }, dialect: "ioParameter", sources: [], scopeLocal: false },
  ]);
  const call = element(p, "Call").activity.payload.work.call.payload;
  assert.deepEqual(call.inputs, [{ copy: { mapping:
    { target: "b", source: { expression: { body: { variable: { name: "a" } } } }, dialect: "callVariable", sources: [], scopeLocal: false } } }]);
  assert.deepEqual(call.outputs, [{ copy: { mapping:
    { target: "d", source: { expression: { body: { variable: { name: "c" } } } }, dialect: "ioParameter", sources: [], scopeLocal: false } } }]);
  assert.deepEqual(call.tenant, { expression: { body: { variable: { name: "tenant" } } } });
  assert.equal(Object.hasOwn(call, "unsetSourceReadsNull"), false);
});

test("a Call's copy lists keep every variables=\"all\" entry in document order, each with its own local flag", async () => {
  // CIB applies each entry where it stands (`BpmnParse.java:4070-4093`, `CallableElement.java:127-135`).
  const p = await program(model(`<bpmn:callActivity id="Call" calledElement="Other"><bpmn:extensionElements>
    <camunda:in variables="all"/><camunda:in source="a" target="b"/><camunda:in variables="all" local="true"/>
    <camunda:out variables="all" local="true"/><camunda:out variables="all"/></bpmn:extensionElements></bpmn:callActivity>`));
  const call = element(p, "Call").activity.payload.work.call.payload;
  assert.deepEqual(call.inputs, [
    { allVariables: { scopeLocal: false } },
    { copy: { mapping: { target: "b", source: { expression: { body: { variable: { name: "a" } } } }, dialect: "callVariable", sources: [], scopeLocal: false } } },
    { allVariables: { scopeLocal: true } },
  ]);
  assert.deepEqual(call.outputs, [{ allVariables: { scopeLocal: true } }, { allVariables: { scopeLocal: false } }]);
});

test("an Activity carries its default flow and asynchronous continuations in its envelope", async () => {
  const p = await program(declared(model(`<bpmn:task id="T" default="d" camunda:asyncBefore="true" camunda:asyncAfter="true"/><bpmn:task id="A" camunda:async="true"/>
    <bpmn:userTask id="U"><bpmn:multiInstanceLoopCharacteristics camunda:collection="items" isSequential="true"/></bpmn:userTask><bpmn:endEvent id="E"/>
    <bpmn:sequenceFlow id="c" sourceRef="T" targetRef="E"><bpmn:conditionExpression xsi:type="bpmn:tFormalExpression" xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance">true</bpmn:conditionExpression></bpmn:sequenceFlow>
    <bpmn:sequenceFlow id="d" sourceRef="T" targetRef="E"/>`)));
  const envelope = element(p, "T").activity.payload.envelope;
  assert.equal(envelope.defaultFlow, "d");
  assert.equal(envelope.asyncBefore, true);
  assert.equal(envelope.asyncAfter, true);
  assert.equal(element(p, "A").activity.payload.envelope.asyncBefore, true);
  assert.equal(element(p, "U").activity.payload.envelope.defaultFlow, null);
  assert.equal(p.options.multiInstanceCollection, "entrySnapshot");
  assert.deepEqual(p.flows.find((entry: Json) => entry.id === "c").condition, { simpleBoolean: { body: { literal: { value: true } } } });
});

test("an Event or Gateway carries its continuations and job settings, and its parameters where CIB parses them", async () => {
  // CIB parses the continuations on every Event and Gateway (`BpmnParse#parseAsynchronousContinuation`) and the
  // parameters only on an intermediate catch or throw and an End (`BpmnParse.java:782`, `:1426`, `:2135`, `:3217`).
  const io = `<bpmn:extensionElements><camunda:inputOutput><camunda:inputParameter name="a">x</camunda:inputParameter>
    <camunda:outputParameter name="b">y</camunda:outputParameter></camunda:inputOutput></bpmn:extensionElements>`;
  const result = await read(model(`<bpmn:startEvent id="S" camunda:asyncAfter="true" camunda:exclusive="false">${io}</bpmn:startEvent>
    <bpmn:intermediateCatchEvent id="C" camunda:async="true"><bpmn:extensionElements><camunda:failedJobRetryTimeCycle>R3/PT1M</camunda:failedJobRetryTimeCycle>
      <camunda:inputOutput><camunda:inputParameter name="a">x</camunda:inputParameter>
        <camunda:inputParameter name="items"><camunda:list><camunda:value>one</camunda:value></camunda:list></camunda:inputParameter>
      </camunda:inputOutput></bpmn:extensionElements>
      <bpmn:timerEventDefinition><bpmn:timeDuration>PT1S</bpmn:timeDuration></bpmn:timerEventDefinition></bpmn:intermediateCatchEvent>
    <bpmn:parallelGateway id="G" camunda:asyncBefore="true"/>
    <bpmn:task id="T"/><bpmn:boundaryEvent id="B" attachedToRef="T" camunda:asyncBefore="true">
      <bpmn:timerEventDefinition><bpmn:timeDuration>PT1S</bpmn:timeDuration></bpmn:timerEventDefinition></bpmn:boundaryEvent>
    <bpmn:endEvent id="E" camunda:asyncBefore="true">${io}</bpmn:endEvent>`));
  assert.equal(result.kind, "read", JSON.stringify(result));
  const p = (result as Extract<KernelRead, { kind: "read" }>).program as Json;
  const none = { asyncBefore: false, asyncAfter: false, exclusive: null, retryCycles: [], inputs: [], outputs: [], priorities: { job: null, task: null }, listeners: [] };
  const text = (value: string): Json => ({ expression: { body: { literal: { value: { kind: "string", value } } } } });
  const input = { target: "a", source: text("x"), dialect: "ioParameter", sources: [], scopeLocal: false };
  const output = { target: "b", source: text("y"), dialect: "ioParameter", sources: [], scopeLocal: false };
  // A structured parameter is one of the Event's mappings, at its document position, as an Activity's is.
  const items = { target: "items", source: { structured: { nodes: [
    { value: { body: { literal: { value: { kind: "string", value: "one" } } } } },
    { list: { items: [0] } },
  ] } }, dialect: "ioParameter", sources: [], scopeLocal: false };
  assert.deepEqual(element(p, "S").start.payload.envelope, { ...none, asyncAfter: true, exclusive: false });
  assert.deepEqual(element(p, "C").event.payload.envelope, { ...none, asyncBefore: true, retryCycles: [{ literal: { value: "R3/PT1M" } }], inputs: [input, items] });
  assert.deepEqual(element(p, "G").gateway.payload.envelope, { ...none, asyncBefore: true });
  assert.deepEqual(element(p, "T").activity.payload.envelope.boundaries[0].envelope, { ...none, asyncBefore: true });
  assert.deepEqual(element(p, "E").event.payload.envelope, { ...none, asyncBefore: true, inputs: [input], outputs: [output] });
  // A start's parameters, which CIB ignores, stay unconsumed for admission's inert table.
  assert.deepEqual((p.retainedExtensions as Json[]).map((entry) => [entry.element, entry.name.localName]), [["S", "inputOutput"]]);
});

test("a process's ItemAwareElements are declared with their ItemDefinitions, a Receive Task's and a catch's Data Outputs on their records", async () => {
  // BPMN 2.0.2 Tables 10.52, 10.59 and 10.60: each declares its own isCollection; a Property has none (Table 10.53's
  // Property carries no isCollection). Admission compares them (`data.itemCollection`, `data.associationItem`).
  const p = await program(model(`<bpmn:property id="Prop" itemSubjectRef="Single"/>
    <bpmn:dataObject id="Obj" itemSubjectRef="Many" isCollection="true"/><bpmn:dataObject id="Bare"/>
    <bpmn:userTask id="U"><bpmn:ioSpecification><bpmn:dataInput id="Ins" itemSubjectRef="Many" isCollection="true"/>
        <bpmn:dataOutput id="UOut" name="out" itemSubjectRef="Single"/>
        <bpmn:inputSet><bpmn:dataInputRefs>Ins</bpmn:dataInputRefs></bpmn:inputSet>
        <bpmn:outputSet><bpmn:dataOutputRefs>UOut</bpmn:dataOutputRefs></bpmn:outputSet></bpmn:ioSpecification>
      <bpmn:dataOutputAssociation><bpmn:sourceRef>UOut</bpmn:sourceRef><bpmn:targetRef>Prop</bpmn:targetRef></bpmn:dataOutputAssociation>
      <bpmn:multiInstanceLoopCharacteristics><bpmn:loopDataInputRef>Ins</bpmn:loopDataInputRef>
        <bpmn:inputDataItem id="Item" itemSubjectRef="Single"/></bpmn:multiInstanceLoopCharacteristics></bpmn:userTask>
    <bpmn:subProcess id="S"><bpmn:property id="SProp"/><bpmn:dataObject id="SObj" itemSubjectRef="Single"/></bpmn:subProcess>
    <bpmn:receiveTask id="R" messageRef="M"><bpmn:ioSpecification><bpmn:dataOutput id="ROut" itemSubjectRef="Single"/><bpmn:inputSet/>
      <bpmn:outputSet><bpmn:dataOutputRefs>ROut</bpmn:dataOutputRefs></bpmn:outputSet></bpmn:ioSpecification></bpmn:receiveTask>
    <bpmn:intermediateCatchEvent id="C"><bpmn:dataOutput id="COut" itemSubjectRef="Single"/><bpmn:messageEventDefinition messageRef="M"/></bpmn:intermediateCatchEvent>`,
  `<bpmn:itemDefinition id="Single"/><bpmn:itemDefinition id="Many" isCollection="true"/><bpmn:message id="M" name="M" itemRef="Single"/>`));
  const single = { id: "Single", isCollection: false };
  const many = { id: "Many", isCollection: true };
  assert.deepEqual(p.declarations, [
    { id: "Bare", name: null, itemRef: null, collection: false, unboundReference: false, unassociated: false, dataStore: null },
    { id: "Ins", name: null, itemRef: many, collection: true, unboundReference: false, unassociated: false, dataStore: null },
    { id: "Item", name: null, itemRef: single, collection: false, unboundReference: false, unassociated: false, dataStore: null },
    { id: "Obj", name: null, itemRef: many, collection: true, unboundReference: false, unassociated: false, dataStore: null },
    { id: "Prop", name: null, itemRef: single, collection: null, unboundReference: false, unassociated: false, dataStore: null },
    { id: "SObj", name: null, itemRef: single, collection: false, unboundReference: false, unassociated: false, dataStore: null },
    { id: "SProp", name: null, itemRef: null, collection: null, unboundReference: false, unassociated: false, dataStore: null },
    { id: "UOut", name: "out", itemRef: single, collection: false, unboundReference: false, unassociated: false, dataStore: null },
  ]);
  assert.deepEqual(element(p, "R").activity.payload.work.receive.payload.dataOutputs, [{ id: "ROut", name: null, itemRef: single, collection: false, unboundReference: false, unassociated: false, dataStore: null }]);
  assert.deepEqual(element(p, "C").event.payload.role.catch.subscription.dataOutputs, [{ id: "COut", name: null, itemRef: single, collection: false, unboundReference: false, unassociated: false, dataStore: null }]);
});

test("an Activity's Data Input or Output no Data Association or loop reference binds is declared unassociated", async () => {
  const p = await program(model(`<bpmn:dataObject id="DO"/><bpmn:userTask id="U"><bpmn:ioSpecification>
        <bpmn:dataInput id="In"/><bpmn:dataInput id="Free"/><bpmn:dataInput id="Ins"/>
        <bpmn:dataOutput id="Out"/><bpmn:dataOutput id="Lost"/><bpmn:dataOutput id="Outs"/>
        <bpmn:inputSet><bpmn:dataInputRefs>In</bpmn:dataInputRefs><bpmn:dataInputRefs>Free</bpmn:dataInputRefs><bpmn:dataInputRefs>Ins</bpmn:dataInputRefs></bpmn:inputSet>
        <bpmn:outputSet><bpmn:dataOutputRefs>Out</bpmn:dataOutputRefs><bpmn:dataOutputRefs>Lost</bpmn:dataOutputRefs><bpmn:dataOutputRefs>Outs</bpmn:dataOutputRefs></bpmn:outputSet></bpmn:ioSpecification>
      <bpmn:dataInputAssociation><bpmn:sourceRef>DO</bpmn:sourceRef><bpmn:targetRef>In</bpmn:targetRef></bpmn:dataInputAssociation>
      <bpmn:dataOutputAssociation><bpmn:sourceRef>Out</bpmn:sourceRef><bpmn:targetRef>DO</bpmn:targetRef></bpmn:dataOutputAssociation>
      <bpmn:multiInstanceLoopCharacteristics><bpmn:loopDataInputRef>Ins</bpmn:loopDataInputRef><bpmn:loopDataOutputRef>Outs</bpmn:loopDataOutputRef>
      </bpmn:multiInstanceLoopCharacteristics></bpmn:userTask>`));
  const unassociated = p.declarations.filter((decl: { unassociated: boolean }) => decl.unassociated).map((decl: { id: string }) => decl.id);
  assert.deepEqual(unassociated, ["Free", "Lost"]);
});

test("a Multi-Instance loop carries its own asynchronous continuations and the literal names CIB binds", async () => {
  const io = (id: string): string => `<bpmn:ioSpecification><bpmn:dataInput id="${id}s" isCollection="true"/><bpmn:dataInput id="${id}"/>
      <bpmn:inputSet><bpmn:dataInputRefs>${id}s</bpmn:dataInputRefs><bpmn:dataInputRefs>${id}</bpmn:dataInputRefs></bpmn:inputSet><bpmn:outputSet/></bpmn:ioSpecification>
    <bpmn:dataInputAssociation><bpmn:sourceRef>R</bpmn:sourceRef><bpmn:targetRef>${id}s</bpmn:targetRef></bpmn:dataInputAssociation>
    <bpmn:dataInputAssociation><bpmn:sourceRef>Item_${id}</bpmn:sourceRef><bpmn:targetRef>${id}</bpmn:targetRef></bpmn:dataInputAssociation>`;
  const p = await program(model(`<bpmn:dataObject id="O" isCollection="true"/><bpmn:dataObjectReference id="R" dataObjectRef="O"/>
    <bpmn:userTask id="U" camunda:asyncBefore="true">${io("In")}
      <bpmn:multiInstanceLoopCharacteristics camunda:async="true" camunda:asyncAfter="true">
        <bpmn:loopDataInputRef>Ins</bpmn:loopDataInputRef><bpmn:inputDataItem id="Item_In" name="item"/>
      </bpmn:multiInstanceLoopCharacteristics></bpmn:userTask>
    <bpmn:userTask id="V">${io("Vn")}
      <bpmn:multiInstanceLoopCharacteristics camunda:asyncBefore="true">
        <bpmn:loopDataInputRef>Vns</bpmn:loopDataInputRef><bpmn:inputDataItem id="Item_Vn"/>
      </bpmn:multiInstanceLoopCharacteristics></bpmn:userTask>`));
  const u = element(p, "U").activity.payload.envelope;
  assert.deepEqual([u.asyncBefore, u.asyncAfter], [true, false]);
  assert.deepEqual(u.multiInstance, {
    mode: "parallel", count: { collection: { items: { variable: { name: "O" } } } }, elementVariable: null,
    completionCondition: null, inputDataItem: "In", outputDataItem: null, outputCollection: null,
    asyncBefore: true, asyncAfter: true, exclusive: null, retryCycles: [], loopDataInputRef: "Ins", inputDataItemName: "item",
    associations: [
      { target: "Ins", source: { expression: { body: { variable: { name: "O" } } } }, dialect: "dataAssociation", sources: ["O"], scopeLocal: false },
      { target: "In", source: { expression: { body: { variable: { name: "Item_In" } } } }, dialect: "dataAssociation", sources: ["Item_In"], scopeLocal: false },
    ],
    behavior: "all", oneBehaviorEventRef: null, noneBehaviorEventRef: null, complexBehaviors: [],
  });
  const v = element(p, "V").activity.payload.envelope;
  assert.deepEqual([v.asyncBefore, v.asyncAfter], [false, false]);
  assert.deepEqual([v.multiInstance.asyncBefore, v.multiInstance.asyncAfter, v.multiInstance.loopDataInputRef, v.multiInstance.inputDataItemName],
    [true, false, "Vns", null]);
});

test("a Multi-Instance loop carries its behavior, the EventDefinitions it names and its complex behavior definitions", async () => {
  const looped = (id: string, attributes: string, behaviors = ""): string => `<bpmn:userTask id="${id}">
      <bpmn:multiInstanceLoopCharacteristics ${attributes}><bpmn:loopCardinality>2</bpmn:loopCardinality>${behaviors}</bpmn:multiInstanceLoopCharacteristics>
    </bpmn:userTask>`;
  const p = await program(model(`${looped("One", `behavior="One" oneBehaviorEventRef="SD"`)}${looped("None", `noneBehaviorEventRef="SD"`)}
    ${looped("Complex", `behavior="Complex"`, `<bpmn:complexBehaviorDefinition id="CB"><bpmn:condition>\${done}</bpmn:condition>
      <bpmn:event id="CE"/></bpmn:complexBehaviorDefinition><bpmn:complexBehaviorDefinition id="CB2">
      <bpmn:condition>\${late}</bpmn:condition></bpmn:complexBehaviorDefinition>`)}${looped("All", "")}`,
  `<bpmn:signal id="Sig" name="s"/><bpmn:signalEventDefinition id="SD" signalRef="Sig"/>`));
  const behavior = (id: string) => {
    const loop = element(p, id).activity.payload.envelope.multiInstance;
    return [loop.behavior, loop.oneBehaviorEventRef, loop.noneBehaviorEventRef, loop.complexBehaviors];
  };
  assert.deepEqual(behavior("One"), ["one", "SD", null, []]);
  assert.deepEqual(behavior("None"), ["all", null, "SD", []]);
  assert.deepEqual(behavior("All"), ["all", null, null, []]);
  const [kind, , , definitions] = behavior("Complex");
  assert.equal(kind, "complex");
  assert.deepEqual(definitions.map((definition: { throwsEvent: boolean }) => definition.throwsEvent), [true, false]);
  assert.equal(definitions.length, 2);
});

test("a Call's called element keeps its text and resolves to the QName its prefix binds", async () => {
  const xml = `<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:tns="urn:t" xmlns:other="urn:other" id="D" targetNamespace="urn:t">
<bpmn:process id="P" isExecutable="true"><bpmn:callActivity id="Own" calledElement="tns:Q"/><bpmn:callActivity id="Plain" calledElement="Q"/>
<bpmn:callActivity id="Foreign" calledElement="other:Q"/></bpmn:process>
<bpmn:process id="Q" isExecutable="true"><bpmn:task id="Inner"/></bpmn:process></bpmn:definitions>`;
  const p = await program(xml);
  const call = (id: string): Json => element(p, id).activity.payload.work.call.payload;
  assert.deepEqual([call("Own").calledElement, call("Own").calledQName],
    [{ literal: { value: "tns:Q" } }, { namespace: "urn:t", localName: "Q" }]);
  assert.deepEqual(call("Plain").calledQName, { namespace: "urn:t", localName: "Q" });
  assert.deepEqual([call("Foreign").calledElement, call("Foreign").calledQName],
    [{ literal: { value: "other:Q" } }, { namespace: "urn:other", localName: "Q" }]);
  assert.deepEqual(p.identity.namespace, "urn:t");
  assert.equal(p.identity.deployment, null);
  // `Semantic.xsd` types `calledElement` as `xsd:QName`, so the source schema already refuses an unbound prefix.
  assert.equal(await refusal(xml.replace(`calledElement="other:Q"`, `calledElement="nobound:Q"`)), ReadRefusalCode.SourceSchema);
});

test("a Call into another namespace leaves the same-id local Process a root candidate", async () => {
  const xml = (calledElement: string): string => `<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:tns="urn:t" xmlns:other="urn:other" id="D" targetNamespace="urn:t">
<bpmn:process id="Q" isExecutable="true"><bpmn:task id="Inner"/></bpmn:process>
<bpmn:process id="P" isExecutable="true"><bpmn:callActivity id="Call" calledElement="${calledElement}"/></bpmn:process></bpmn:definitions>`;
  assert.equal((await program(xml("other:Q"))).identity.processId, "Q");
  for (const own of ["tns:Q", "Q"]) assert.equal((await program(xml(own))).identity.processId, "P", own);
});

test("a Transaction carries its BPMN method, Compensate when absent", async () => {
  const p = await program(model(`<bpmn:transaction id="A"/><bpmn:transaction id="C" method="##Compensate"/><bpmn:transaction id="I" method="##Image"/>
    <bpmn:transaction id="S" method="##Store"/><bpmn:transaction id="O" method="urn:x:method"/>`));
  const method = (id: string): KernelJson => element(p, id).scope.payload.kind.transaction.payload.method;
  assert.deepEqual([method("A"), method("C"), method("I"), method("S"), method("O")],
    ["compensate", "compensate", "image", "store", { other: { uri: "urn:x:method" } }]);
});

test("throws carry their message, binding and Signal propagation", async () => {
  const p = await program(model(`<bpmn:endEvent id="Err"><bpmn:errorEventDefinition errorRef="E1"/></bpmn:endEvent>
    <bpmn:endEvent id="ErrX"><bpmn:errorEventDefinition errorRef="E2"/></bpmn:endEvent>
    <bpmn:intermediateThrowEvent id="Msg"><bpmn:messageEventDefinition messageRef="M"/></bpmn:intermediateThrowEvent>
    <bpmn:intermediateThrowEvent id="MsgD"><bpmn:messageEventDefinition messageRef="M" camunda:delegateExpression="\${sender}"/></bpmn:intermediateThrowEvent>
    <bpmn:intermediateThrowEvent id="Sig"><bpmn:signalEventDefinition signalRef="S" camunda:async="true"><bpmn:extensionElements>
      <camunda:in variables="all" local="true"/><camunda:in businessKey="\${key}"/><camunda:in source="a" target="b"/></bpmn:extensionElements></bpmn:signalEventDefinition></bpmn:intermediateThrowEvent>
    <bpmn:intermediateThrowEvent id="SigAll"><bpmn:signalEventDefinition signalRef="S"><bpmn:extensionElements>
      <camunda:in source="a" target="b"/><camunda:in variables="all"/></bpmn:extensionElements></bpmn:signalEventDefinition></bpmn:intermediateThrowEvent>
    <bpmn:intermediateThrowEvent id="SigNone"><bpmn:signalEventDefinition signalRef="S"/></bpmn:intermediateThrowEvent>`,
  `<bpmn:error id="E1" errorCode="c1" camunda:errorMessage="failed"/><bpmn:error id="E2" errorCode="c2" camunda:errorMessage="\${why}"/>
    <bpmn:message id="M"/><bpmn:signal id="S" name="s"/>`));
  const record = (id: string): Json => element(p, id).event.payload.role.throw.record;
  assert.deepEqual(record("Err"), { error: { payload: { code: "c1", message: { literal: { value: "failed" } } } } });
  assert.deepEqual(record("ErrX").error.payload.message, { expression: { body: { variable: { name: "why" } } } });
  assert.deepEqual(record("Msg"), { message: { payload: { binding: null, messageRef: "M", operationRef: null, keyed: false, delegateRoot: null, fields: [], payload: [], implementation: null, resultVariable: null, properties: [], connector: null } } });
  assert.deepEqual(record("MsgD").message.payload.binding, { protocol: "urn:bpmn-lean:effect-protocol:camunda-delegate-expression-v1", operation: "\${sender}" });
  assert.equal(record("MsgD").message.payload.delegateRoot, "sender");
  assert.deepEqual(record("Sig"), { signal: { payload: {
    signalRef: { namespace: "urn:t", localName: "S" },
    name: { literal: { value: "s" } },
    payload: [
      { allVariables: { scopeLocal: true } },
      { copy: { mapping: { target: "b", source: { expression: { body: { variable: { name: "a" } } } }, dialect: "callVariable", sources: [], scopeLocal: false } } },
    ],
    businessKey: { variable: { name: "key" } },
    asynchronous: true,
  } } });
  assert.deepEqual(record("SigAll").signal.payload.payload.map((entry: Json) => Object.keys(entry)[0]), ["copy", "allVariables"],
    "the copy of every variable follows the mapping before it");
  assert.deepEqual(record("SigNone").signal.payload.payload, []);
});

test("a Message throw's delegate selects its binding alone, since an event definition has no implementation", async () => {
  const p = await program(model(`<bpmn:intermediateThrowEvent id="Probe">
    <bpmn:messageEventDefinition camunda:delegateExpression="\${bpmnLeanEffectHandler}"/></bpmn:intermediateThrowEvent>
    <bpmn:endEvent id="Mapped"><bpmn:messageEventDefinition camunda:delegateExpression="\${mappedSuccessHandler}"/></bpmn:endEvent>`));
  const binding = (id: string): Json => element(p, id).event.payload.role.throw.record.message.payload.binding;
  assert.deepEqual(binding("Probe"), { protocol: "urn:bpmn-lean:effect-protocol:activity-v1", operation: "urn:bpmn-lean:effect-operation:probe-v1" });
  assert.deepEqual(binding("Mapped"), { protocol: "urn:bpmn-lean:effect-protocol:activity-v1", operation: "urn:bpmn-lean:effect-operation:mapped-success-v1" });
});

test("a Message throw carries the Message and Operation it names, and none it does not", async () => {
  const p = await program(model(`<bpmn:intermediateThrowEvent id="Msg"><bpmn:messageEventDefinition messageRef="M">
    <bpmn:operationRef>O</bpmn:operationRef></bpmn:messageEventDefinition></bpmn:intermediateThrowEvent>
    <bpmn:endEvent id="Bare"><bpmn:messageEventDefinition/></bpmn:endEvent>`,
  `<bpmn:message id="M"/><bpmn:interface id="If" name="If"><bpmn:operation id="O" name="O"><bpmn:inMessageRef>M</bpmn:inMessageRef></bpmn:operation></bpmn:interface>`));
  const record = (id: string): Json => element(p, id).event.payload.role.throw.record.message.payload;
  assert.deepEqual([record("Msg").messageRef, record("Msg").operationRef], ["M", "O"]);
  assert.deepEqual([record("Bare").messageRef, record("Bare").operationRef], [null, null]);
});

test("a Business Rule Task carries its decision binding and result mapping", async () => {
  const p = await program(model(`<bpmn:businessRuleTask id="R" camunda:decisionRef="d" camunda:decisionRefBinding="version"
    camunda:decisionRefVersion="3" camunda:mapDecisionResult="singleEntry" camunda:resultVariable="r"/><bpmn:businessRuleTask id="Latest" camunda:decisionRef="d"/>`));
  assert.deepEqual(element(p, "R").activity.payload.work, { rule: { payload: {
    decision: { literal: { value: "d" } },
    resultVariable: "r",
    binding: { version: { value: { literal: { value: "3" } } } },
    resultMapping: "singleEntry",
    tenant: null,
  } } });
  assert.deepEqual(element(p, "Latest").activity.payload.work.rule.payload.binding, "latest");
  assert.deepEqual(element(p, "Latest").activity.payload.work.rule.payload.resultMapping, "resultList");
  assert.equal(await refusal(model(`<bpmn:businessRuleTask id="R" camunda:decisionRef="d" camunda:mapDecisionResult="other"/>`)),
    ReadRefusalCode.UnknownAttributeValue);
});

test("the profile options are the full record, each non-default selected by the relation the kernel names", () => {
  assert.deepEqual(kernelProfileOptions([]), {
    relations: [],
    evaluator: "simpleBoolean",
    submission: "outputSet",
    scopeChainSubmissionBytes: null,
    bounds: { containerLevels: 4, containerMembers: 32, valueNodes: 256, canonicalBytes: 16384, textBytes: 8192, keyBytes: 1024, instanceIdentityBytes: 1024,
      scriptAnswers: 64, listenerAnswers: 64, scriptOperations: 64, closureSteps: 100000, closureWork: 10000000 },
    undeclaredWrite: "refused",
    errorPathOutputs: "none",
    raisedCallOutputs: "none",
    technicalFailure: "hostFailure",
    incidentProcessCancellation: false,
    continuationFailure: "rolledBack",
    conditionOrder: "afterOutputs",
    messageCorrelation: "modeledKey",
    deliveryVariables: "mappedOnly",
    multiInstanceFinalBody: "conditionEveryCompletion",
    multiInstanceOutputs: "aggregates",
    compensationOrder: "dependency",
    compensationHandlerFailure: "failsInstance",
    implicitCompensation: "refused",
    errorExitCompensation: "drops",
    multiInstanceCompensation: "perSubProcessInstance",
    cancelledInstanceCompensation: "notCompensable",
    transactionMethods: "compensateOnly",
    compensationReferenceScope: "visible",
    abnormalScopeEnd: "withoutOutflow",
    interruptedScopeEnd: "terminated",
    unhandledError: "failsInstance",
    rootOutputsRerun: "none",
    errorCatchVariables: "refused",
    callBindingTime: "programAssembly",
    timerZone: null,
    multiInstanceBinding: "dataAssociations",
    localValues: "outputSet",
    outputContext: "submission",
    multiInstanceCounters: "none",
    multiInstanceInputFailure: "hold",
    multiInstanceCount: "integer",
    multiInstanceCollection: "entrySnapshot",
    businessRuleTask: "refused",
    scriptTask: "refused",
    configuredTask: "externalWork",
    inclusiveJoinReach: "withBoundaries",
    branchSchedule: "orderInvariant",
    conditionalRetrigger: "edge",
    overtakenFiring: "dropped",
    malformedTimer: "refused",
    messageNames: "description",
    scopeStart: "implicit",
    signalNames: "identifier",
    signalPayload: "none",
    signalDelivery: "broadcastOnly",
    conditionalStart: "refused",
    calledElementResolution: "qualifiedName",
    messageThrowForms: "refused",
    deploymentErrors: "bpmnValidity",
    handlerEscalation: "passesHandler",
    taskDescription: "informational",
    soleConditionalOutflow: "refused",
    eventOutflow: "required",
    levelEnd: "required",
    linkCatchInflow: "refused",
    gatewayFlows: "mergeOrSplit",
    implementationKeys: "refused",
    calledBusinessKey: "refused",
    startForm: "refused",
    initiator: "refused",
    structuredParameters: "refused",
    taskOperations: "refused",
    defaultRetryCycle: null,
    defaultJobRetries: 1,
    inertExtensions: [],
  });
  const relations = ["CIB-EXT-0010", "CIB-EXT-0020", "CIB-EXT-0016", "CIB-CFG-0008", "CIB-OP-0009", "CIB-EXT-0026",
    "CIB-INT-0011", "CIB-EXT-0025", "CIB-INT-0009", "CIB-LIM-0001", "CIB-INT-0007", "CIB-INT-0013", "CIB-LIM-0006", "CIB-EXT-0028"];
  assert.deepEqual(kernelProfileOptions(relations), {
    relations,
    evaluator: "simpleBoolean",
    submission: "installsVariables",
    scopeChainSubmissionBytes: 16_384,
    bounds: { containerLevels: 4, containerMembers: 32, valueNodes: 256, canonicalBytes: 16384, textBytes: 8192, keyBytes: 1024, instanceIdentityBytes: 1024,
      scriptAnswers: 64, listenerAnswers: 64, scriptOperations: 64, closureSteps: 100000, closureWork: 10000000 },
    undeclaredWrite: "atInstanceRoot",
    errorPathOutputs: "mapped",
    raisedCallOutputs: "none",
    technicalFailure: "incident",
    incidentProcessCancellation: true,
    continuationFailure: "incident",
    conditionOrder: "beforeOutputs",
    messageCorrelation: "apiCriteria",
    deliveryVariables: "installs",
    multiInstanceFinalBody: "modeSpecific",
    multiInstanceOutputs: "none",
    compensationOrder: "dependency",
    compensationHandlerFailure: "failsInstance",
    implicitCompensation: "refused",
    errorExitCompensation: "drops",
    multiInstanceCompensation: "perSubProcessInstance",
    cancelledInstanceCompensation: "notCompensable",
    transactionMethods: "compensateOnly",
    compensationReferenceScope: "visible",
    abnormalScopeEnd: "completesNormally",
    interruptedScopeEnd: "completed",
    unhandledError: "endsThrowingPath",
    rootOutputsRerun: "rollsBack",
    errorCatchVariables: "eventScope",
    callBindingTime: "programAssembly",
    timerZone: null,
    multiInstanceBinding: "dataAssociations",
    localValues: "outputSet",
    outputContext: "submission",
    multiInstanceCounters: "none",
    multiInstanceInputFailure: "hold",
    multiInstanceCount: "integer",
    multiInstanceCollection: "entrySnapshot",
    businessRuleTask: "refused",
    scriptTask: "refused",
    configuredTask: "externalWork",
    inclusiveJoinReach: "withBoundaries",
    branchSchedule: "orderInvariant",
    conditionalRetrigger: "edge",
    overtakenFiring: "dropped",
    malformedTimer: "refused",
    messageNames: "description",
    scopeStart: "implicit",
    signalNames: "identifier",
    signalPayload: "none",
    signalDelivery: "broadcastOnly",
    conditionalStart: "refused",
    calledElementResolution: "qualifiedName",
    messageThrowForms: "refused",
    deploymentErrors: "bpmnValidity",
    handlerEscalation: "passesHandler",
    taskDescription: "informational",
    soleConditionalOutflow: "refused",
    eventOutflow: "required",
    levelEnd: "required",
    linkCatchInflow: "refused",
    gatewayFlows: "mergeOrSplit",
    implementationKeys: "refused",
    calledBusinessKey: "refused",
    startForm: "refused",
    initiator: "refused",
    structuredParameters: "refused",
    taskOperations: "refused",
    defaultRetryCycle: null,
    defaultJobRetries: 1,
    inertExtensions: [],
  });
  assert.equal(kernelProfileOptions(["CIB-EXT-0031"]).outputContext, "activityScope");
  // CIB-CFG-0022: CIB's DEFAULT_RETRIES where a profile selects it; one run, BPMN defining no retry, where none does.
  assert.equal(kernelProfileOptions(["CIB-CFG-0022"]).defaultJobRetries, 3);
  // CIB-EXT-0053..0056 each admit one form BPMN 2.0.2 forbids; a profile selects each on its own.
  assert.deepEqual(
    [["CIB-EXT-0053", "soleConditionalOutflow"], ["CIB-EXT-0054", "eventOutflow"], ["CIB-EXT-0055", "levelEnd"],
      ["CIB-EXT-0056", "linkCatchInflow"], ["CIB-EXT-0057", "gatewayFlows"]].map(([relation, field]) =>
      [field, (kernelProfileOptions([relation!]) as Record<string, unknown>)[field!]]),
    [["soleConditionalOutflow", "evaluated"], ["eventOutflow", "endsPath"], ["levelEnd", "implicit"],
      ["linkCatchInflow", "passesOn"], ["gatewayFlows", "passThrough"]]);
  // A2's window relations each select one option on its own.
  assert.deepEqual(
    [["CIB-EXT-0059", "calledBusinessKey"], ["CIB-EXT-0060", "startForm"], ["CIB-EXT-0061", "implementationKeys"],
      ["CIB-EXT-0062", "initiator"], ["CIB-EXT-0063", "structuredParameters"], ["CIB-EXT-0065", "taskOperations"]].map(([relation, field]) =>
      [field, (kernelProfileOptions([relation!]) as Record<string, unknown>)[field!]]),
    [["calledBusinessKey", "evaluated"], ["startForm", "initialMetadata"], ["implementationKeys", "opaque"],
      ["initiator", "installsActor"], ["structuredParameters", "built"], ["taskOperations", "taskService"]]);
  // The wire entry is the IL's `InertExtension`, whose form keeps an attribute and an element of one name apart; only
  // the harness type check (`check:harness-types`) sees a wire type without it.
  const inert: KernelProfileOptions["inertExtensions"][number] = {
    name: { namespace: "http://camunda.org/schema/1.0/bpmn", localName: "properties" }, form: "element", readOn: ["bpmn:ServiceTask"],
  };
  assert.equal(inert.form, "element");
  // AD1's inert table: each register entry selects its own items by name and form, each inert on every element type
  // outside its `readOn`, the element types CIB reads it on.
  const camunda = "http://camunda.org/schema/1.0/bpmn";
  const modeler = "http://camunda.org/schema/modeler/1.0";
  const entries = (relation: string) => kernelProfileOptions([relation]).inertExtensions
    .map(({ name, form, readOn }) => `${form} ${name.namespace ?? ""}#${name.localName} [${readOn.join(" ")}]`);
  const readOn = (relation: string, localName: string): readonly string[] | undefined =>
    kernelProfileOptions([relation]).inertExtensions.find((entry) => entry.name.localName === localName)?.readOn;
  // CIB reads `historyTimeToLive` and `isStartableInTasklist` on the Process for history and the repository alone, and
  // never the Modeler's names.
  assert.deepEqual(entries("CIB-AGR-0034"), [`attribute ${camunda}#historyTimeToLive []`]);
  assert.deepEqual(entries("CIB-AGR-0035"), [`attribute ${camunda}#isStartableInTasklist []`]);
  assert.deepEqual(entries("CIB-AGR-0036"),
    [`attribute ${modeler}#executionPlatform []`, `attribute ${modeler}#executionPlatformVersion []`]);
  // CIB hands an external task's worker its properties; these types may carry one, which the table cannot tell apart.
  assert.deepEqual(entries("CIB-AGR-0037"),
    [`element ${camunda}#properties [bpmn:ServiceTask bpmn:SendTask bpmn:BusinessRuleTask bpmn:IntermediateThrowEvent bpmn:EndEvent]`]);
  // CIB-AGR-0038 lists each Camunda attribute once, in the Camunda namespace, read only on the parser's element types.
  const map = kernelProfileOptions(["CIB-AGR-0038"]).inertExtensions;
  const names = map.map((entry) => entry.name.localName);
  assert.equal(new Set(names).size, names.length);
  assert.ok(map.every((entry) => entry.form === "attribute" && entry.name.namespace === camunda
    && entry.readOn.every((type) => bpmnElementTypes.includes(type))), names.join());
  // The schema's attribute names on BPMN elements and on its own extension elements are all there.
  for (const name of ["asyncBefore", "decisionRef", "formKey", "variableMappingClass", "errorMessage", "name", "variables"]) {
    assert.ok(names.includes(name), name);
  }
  // One witness per read family: a flow node's continuation, the implementation family with the Message Event
  // Definition, the Process's defaults, a Business Rule Task's decision, a User Task's assignment, a `bpmn:property`'s
  // mapping, and an extension element's attribute CIB never reads from a BPMN element.
  assert.deepEqual(readOn("CIB-AGR-0038", "asyncBefore"), ["bpmn:StartEvent", "bpmn:IntermediateCatchEvent",
    "bpmn:IntermediateThrowEvent", "bpmn:BoundaryEvent", "bpmn:EndEvent", "bpmn:ExclusiveGateway", "bpmn:InclusiveGateway",
    "bpmn:ParallelGateway", "bpmn:EventBasedGateway", "bpmn:Task", "bpmn:ManualTask", "bpmn:UserTask", "bpmn:ScriptTask",
    "bpmn:ServiceTask", "bpmn:SendTask", "bpmn:ReceiveTask", "bpmn:BusinessRuleTask", "bpmn:SubProcess", "bpmn:Transaction",
    "bpmn:CallActivity", "bpmn:MultiInstanceLoopCharacteristics"]);
  assert.ok(!readOn("CIB-AGR-0038", "asyncBefore")!.includes("bpmn:SequenceFlow"));
  assert.deepEqual(readOn("CIB-AGR-0038", "class"),
    ["bpmn:ServiceTask", "bpmn:BusinessRuleTask", "bpmn:SendTask", "bpmn:MessageEventDefinition"]);
  assert.deepEqual(readOn("CIB-AGR-0038", "taskPriority"),
    ["bpmn:ServiceTask", "bpmn:BusinessRuleTask", "bpmn:SendTask", "bpmn:MessageEventDefinition", "bpmn:Process"]);
  assert.deepEqual(readOn("CIB-AGR-0038", "decisionRefVersionTag"), ["bpmn:BusinessRuleTask"]);
  assert.deepEqual(readOn("CIB-AGR-0038", "candidateGroups"), ["bpmn:UserTask"]);
  assert.deepEqual(readOn("CIB-AGR-0038", "type"),
    ["bpmn:ServiceTask", "bpmn:BusinessRuleTask", "bpmn:SendTask", "bpmn:MessageEventDefinition", "bpmn:Property"]);
  assert.deepEqual(readOn("CIB-AGR-0038", "variables"), []);
  assert.deepEqual(kernelProfileOptions([]).inertExtensions, []);
  assert.equal(kernelProfileOptions(["CIB-EXT-0039"]).messageThrowForms, "cibForms");
  assert.equal(kernelProfileOptions(["CIB-LIM-0075"]).deploymentErrors, "cibDeployment");
  assert.equal(kernelProfileOptions(["CIB-INT-0027"]).messageThrowForms, "cibForms");
  assert.equal(kernelProfileOptions(["CIB-INT-0014"]).multiInstanceBinding, "loopReferences");
  assert.equal(kernelProfileOptions(["CIB-EXT-0015"]).localValues, "activityLocals");
  assert.equal(kernelProfileOptions(["CIB-INT-0018"]).multiInstanceCounters, "cibLocals");
  assert.equal(kernelProfileOptions(["CIB-INT-0019"]).multiInstanceInputFailure, "rollback");
  assert.equal(kernelProfileOptions(["CIB-EXT-0033"]).multiInstanceCount, "javaInt");
  assert.equal(kernelProfileOptions(["CIB-EXT-0032"]).businessRuleTask, "decisionTable");
  assert.equal(kernelProfileOptions(["CIB-INT-0020"]).inclusiveJoinReach, "outgoingOnly");
  assert.equal(kernelProfileOptions(["CIB-OP-0016"]).branchSchedule, "declarationDepthFirst");
  assert.equal(kernelProfileOptions(["CIB-EXT-0034"]).raisedCallOutputs, "atCalledRoot");
  assert.equal(kernelProfileOptions(["CIB-EXT-0035"]).conditionalRetrigger, "eachWrite");
  assert.equal(kernelProfileOptions(["CIB-INT-0028"]).signalNames, "addresses");
  assert.equal(kernelProfileOptions(["CIB-EXT-0040"]).signalPayload, "variables");
  assert.equal(kernelProfileOptions(["CIB-EXT-0043"]).signalPayload, "variables");
  assert.equal(kernelProfileOptions(["CIB-EXT-0042"]).signalDelivery, "occurrenceTargeted");
  assert.equal(kernelProfileOptions(["CIB-EXT-0036"]).malformedTimer, "rollsBackArming");
  assert.equal(kernelProfileOptions(["CIB-LIM-0022"]).messageNames, "addresses");
  assert.equal(kernelProfileOptions(["CIB-LIM-0024"]).scopeStart, "required");
  assert.equal(kernelProfileOptions(["CIB-LIM-0011"]).configuredTask, "refused");
  assert.equal(kernelProfileOptions(["CIB-EXT-0005"]).submission, "installsVariables");
  for (const creates of ["CIB-EXT-0005", "CIB-EXT-0007", "CIB-EXT-0009", "CIB-EXT-0020"]) {
    assert.equal(kernelProfileOptions([creates]).undeclaredWrite, "atInstanceRoot", creates);
  }
  assert.equal(kernelProfileOptions(["CIB-EXT-0010"]).undeclaredWrite, "refused");
  assert.equal(kernelProfileOptions(["CIB-EXT-0004"]).errorPathOutputs, "mapped");
  assert.equal(kernelProfileOptions(["CIB-EXT-0009"]).errorPathOutputs, "mapped");
  assert.equal(kernelProfileOptions(["CIB-EXT-0013"]).technicalFailure, "incident");
  assert.equal(kernelProfileOptions(["CIB-OP-0008"]).technicalFailure, "incident");
});

type CatalogProfile = Readonly<{ id: string; relationships: readonly string[] }>;

/** The profiles of the catalog under `profiles/`, read as data so no profile identifier is named here. */
async function catalogProfiles(): Promise<CatalogProfile[]> {
  const catalog = new URL("../../../profiles/", import.meta.url);
  const entries = (await readdir(catalog, { withFileTypes: true })).filter((entry) => entry.isDirectory());
  return Promise.all(entries.map(async (entry) => {
    const profile = JSON.parse(await readFile(new URL(`${entry.name}/profile.json`, catalog), "utf8")) as
      { id: string; bpmn: { relationships: string[] } };
    return { id: profile.id, relationships: profile.bpmn.relationships };
  }));
}

/** The premise the order-invariance proof takes (docs/REWRITE-2-PROPOSAL.md, KD3): an Inclusive join is confluent only
 * when its reach follows Boundary Events, since a boundary token outside an `outgoingOnly` reach fires it again. */
function profilePremiseFindings(profiles: readonly CatalogProfile[]): string[] {
  if (profiles.length === 0) return ["the profile catalog is empty, so the premise read nothing"];
  return profiles.flatMap(({ id, relationships }) => {
    const options = kernelProfileOptions(relationships);
    return options.branchSchedule === "orderInvariant" && options.inclusiveJoinReach !== "withBoundaries"
      ? [`${id}: branchSchedule orderInvariant with inclusiveJoinReach ${options.inclusiveJoinReach}`]
      : [];
  });
}

test("every catalog profile with an order-invariant branch schedule keeps the standards inclusive-join reach", async () => {
  assert.deepEqual(profilePremiseFindings(await catalogProfiles()), []);
});

test("the profile premise reports a planted profile that narrows the reach under an order-invariant schedule", () => {
  assert.deepEqual(profilePremiseFindings([{ id: "planted", relationships: ["CIB-INT-0020"] }]),
    ["planted: branchSchedule orderInvariant with inclusiveJoinReach outgoingOnly"]);
  assert.deepEqual(profilePremiseFindings([{ id: "planted", relationships: ["CIB-INT-0020", "CIB-OP-0016"] }]), []);
  assert.deepEqual(profilePremiseFindings([]), ["the profile catalog is empty, so the premise read nothing"]);
});

test("every User Task assignment and date attribute the BPMN sets is populated", async () => {
  const p = await program(model(`<bpmn:userTask id="U" name="N" camunda:assignee="\${who}" camunda:candidateUsers="a, b" camunda:candidateGroups="g"
    camunda:formKey="form" camunda:dueDate="2030-01-01" camunda:followUpDate="\${later}" camunda:priority="7"/>`));
  assert.deepEqual(element(p, "U").activity.payload.work.user.payload, {
    name: { literal: { value: "N" } },
    assignee: { expression: { body: { variable: { name: "who" } } } },
    candidateUsers: [{ literal: { value: "a" } }, { literal: { value: "b" } }],
    candidateGroups: [{ literal: { value: "g" } }],
    form: { key: { literal: { value: "form" } }, fields: [], ref: null },
    dueDate: { literal: { value: "2030-01-01" } },
    followUpDate: { expression: { body: { variable: { name: "later" } } } },
    priority: { literal: { value: "7" } },
    description: null,
    taskListeners: [], properties: [],
  });
});

test("under CIB-EXT-0051 an Activiti extension attribute and element read as their Camunda names, as CIB reads them when those are absent", async () => {
  const p = await program(model(`<bpmn:userTask id="U" activiti:assignee="ann" xmlns:activiti="http://activiti.org/bpmn">
    <bpmn:extensionElements><activiti:formData><activiti:formField id="route" type="string"/></activiti:formData></bpmn:extensionElements>
  </bpmn:userTask>`), ["CIB-EXT-0051"]);
  const work = element(p, "U").activity.payload.work.user.payload;
  assert.deepEqual(work.assignee, { literal: { value: "ann" } });
  assert.deepEqual(work.form.fields, [["route", "string"]]);
});

test("a retry cycle is an expression where CIB's isExpression holds, its trimmed text beginning with a marker", async () => {
  const cycles = async (text: string): Promise<unknown> =>
    element(await program(model(`<bpmn:task id="T" camunda:asyncBefore="true"><bpmn:extensionElements>
      <camunda:failedJobRetryTimeCycle>${text}</camunda:failedJobRetryTimeCycle></bpmn:extensionElements></bpmn:task>`)), "T")
      .activity.payload.envelope.retryCycles;
  assert.deepEqual(await cycles("\${cycle}"), [{ expression: { body: { variable: { name: "cycle" } } } }]);
  // CIB trims only to decide; the expression keeps the leading space, a composite as `createExpression` builds it.
  assert.deepEqual(Object.keys(((await cycles(" #{cycle}")) as Json[])[0] as object), ["expression"]);
  // CIB reads any other text as intervals (`ParseUtil.java:80-86`), so a marker inside it stays literal text.
  assert.deepEqual(await cycles("R3/\${period}"), [{ literal: { value: "R3/${period}" } }]);
});

test("a retry cycle at a Manual Task or at its loop is dropped with a notice, whatever it says, since CIB reads none there", async () => {
  const cycle = (text: string): string => `<camunda:failedJobRetryTimeCycle>${text}</camunda:failedJobRetryTimeCycle>`;
  const kept = (...cycles: string[]): string => cycles.length === 0 ? "" : `<bpmn:extensionElements>${cycles.map(cycle).join("")}</bpmn:extensionElements>`;
  const task = (kind: string, own: string, ofLoop: string | null = null): string => model(`<bpmn:${kind} id="T" camunda:asyncBefore="true" camunda:asyncAfter="true">${own}${ofLoop === null ? ""
    : `<bpmn:multiInstanceLoopCharacteristics camunda:asyncBefore="true">${ofLoop}<bpmn:loopCardinality>2</bpmn:loopCardinality></bpmn:multiInstanceLoopCharacteristics>`}</bpmn:${kind}>`);
  const accepted = async (xml: string) => {
    const result = await read(xml);
    assert.equal(result.kind, "read", JSON.stringify(result));
    const { program: { identity: _, ...rest }, notices } = result as Omit<Extract<KernelRead, { kind: "read" }>, "program"> & { readonly program: Readonly<Record<string, unknown>> };
    return { rest, notices };
  };
  const ignored = (detail: string) => [{ code: "reader.retryCycleIgnored", element: "T", detail }];
  const [plain, looping] = [await accepted(task("manualTask", "")), await accepted(task("manualTask", "", ""))];
  assert.deepEqual([plain.notices, looping.notices], [[], []]);
  // CIB's listener has no method for a Manual Task, so nothing there reads a second cycle, an expression or a text that is no cycle.
  for (const cycles of [["R1/PT1M"], ["${cycle}"], ["soon"], ["R1/PT1M", "R2/PT2M"], [" \n R1/PT1M "]]) {
    assert.deepEqual(await accepted(task("manualTask", kept(...cycles))), { ...plain, notices: ignored(cycles[0]!.trim()) });
  }
  assert.deepEqual(await accepted(task("manualTask", "", kept("PT1M,PT5M"))), { ...looping, notices: ignored("PT1M,PT5M") });
  // One notice for a task: its own cycle stands for its loop's too.
  assert.deepEqual(await accepted(task("manualTask", kept("R1/PT1M"), kept("R2/PT2M"))), { ...looping, notices: ignored("R1/PT1M") });
  // An empty element states no cycle, so nothing the author meant is lost.
  assert.deepEqual(await accepted(task("manualTask", kept(" "))), plain);
  assert.deepEqual(await accepted(task("manualTask", kept(" "), kept("R2/PT2M"))), { ...looping, notices: ignored("R2/PT2M") });
  const long = (await accepted(task("manualTask", kept("PT1M,".repeat(200))))).notices[0]?.detail;
  assert.ok(long !== undefined && long.length <= 80 && long.startsWith("PT1M,PT1M,"), "a long list is shortened");

  const other = await read(task("task", kept("R1/PT1M"), kept("R2/PT2M")));
  assert.ok(other.kind === "read" && other.notices.length === 0, "a task of another kind keeps its cycles");
  const { envelope } = element(other.program as Json, "T").activity.payload;
  assert.deepEqual([envelope.retryCycles, envelope.multiInstance.retryCycles], [[{ literal: { value: "R1/PT1M" } }], [{ literal: { value: "R2/PT2M" } }]]);
});

test("a User Task's documentation reads as CIB joins it: each text trimmed, a blank line once the text is non-empty", async () => {
  const description = async (documentation: string): Promise<unknown> =>
    element(await program(model(`<bpmn:userTask id="U">${documentation}</bpmn:userTask>`)), "U").activity.payload.work.user.payload.description;
  const doc = (text: string): string => `<bpmn:documentation>${text}</bpmn:documentation>`;
  assert.deepEqual(await description(doc(" Check \n") + doc("the amount ")), { literal: { value: "Check\n\nthe amount" } });
  assert.deepEqual(await description(doc("") + doc("Check")), { literal: { value: "Check" } });
  assert.deepEqual(await description(doc("Check") + doc(" ") + doc("again")), { literal: { value: "Check\n\n\n\nagain" } });
  assert.deepEqual(await description(doc("\${amount}")), { expression: { body: { variable: { name: "amount" } } } });
  assert.equal(await description(""), null);
});

test("the breadth facts are carried for admission to refuse: initiator, form reference, job settings, structured parameters, a catch's Data Outputs", async () => {
  const p = await program(model(`<bpmn:startEvent id="S" camunda:initiator="starter" camunda:formRef="request" camunda:formRefBinding="version" camunda:formRefVersion="3"/>
    <bpmn:userTask id="U" camunda:formRef="invoice" camunda:formRefBinding="latest" camunda:asyncBefore="true" camunda:exclusive="false">
      <bpmn:extensionElements><camunda:failedJobRetryTimeCycle>R3/PT10S</camunda:failedJobRetryTimeCycle>
        <camunda:inputOutput><camunda:inputParameter name="a">x</camunda:inputParameter>
          <camunda:inputParameter name="items"><camunda:list><camunda:value>one</camunda:value><camunda:value>\${two}</camunda:value></camunda:list></camunda:inputParameter>
          <camunda:outputParameter name="totals"><camunda:map><camunda:entry key="sum"><camunda:script scriptFormat="javascript">1</camunda:script></camunda:entry></camunda:map></camunda:outputParameter>
        </camunda:inputOutput></bpmn:extensionElements>
      <bpmn:multiInstanceLoopCharacteristics camunda:asyncAfter="true" camunda:exclusive="true" camunda:collection="xs">
        <bpmn:extensionElements><camunda:failedJobRetryTimeCycle>PT1M,PT5M</camunda:failedJobRetryTimeCycle></bpmn:extensionElements>
      </bpmn:multiInstanceLoopCharacteristics></bpmn:userTask>
    <bpmn:intermediateCatchEvent id="W"><bpmn:extensionElements><camunda:failedJobRetryTimeCycle>R5/PT1M</camunda:failedJobRetryTimeCycle></bpmn:extensionElements>
      <bpmn:timerEventDefinition camunda:exclusive="true"><bpmn:timeDuration>PT1S</bpmn:timeDuration></bpmn:timerEventDefinition></bpmn:intermediateCatchEvent>
    <bpmn:intermediateCatchEvent id="C"><bpmn:dataOutput id="Out" itemSubjectRef="Order"/><bpmn:messageEventDefinition messageRef="M"/></bpmn:intermediateCatchEvent>`,
  `<bpmn:itemDefinition id="Order"/><bpmn:message id="M" name="M" itemRef="Order"/>`));
  const started = element(p, "S").start.payload;
  assert.deepEqual([started.initiator, started.form.ref], ["starter", { key: "request", binding: "version", version: "3" }]);
  const user = element(p, "U").activity.payload;
  assert.deepEqual(user.work.user.payload.form.ref, { key: "invoice", binding: "latest", version: null });
  assert.deepEqual([user.envelope.exclusive, user.envelope.retryCycles], [false, [{ literal: { value: "R3/PT10S" } }]]);
  assert.deepEqual([user.envelope.multiInstance.exclusive, user.envelope.multiInstance.retryCycles], [true, [{ literal: { value: "PT1M,PT5M" } }]]);
  // A structured parameter is one of its direction's mappings, at its document position.
  assert.deepEqual(user.envelope.inputs.map((entry: Json) => entry.target), ["a", "items"]);
  assert.deepEqual(user.envelope.inputs[1], { target: "items", source: { structured: { nodes: [
    { value: { body: { literal: { value: { kind: "string", value: "one" } } } } },
    { value: { body: { variable: { name: "two" } } } },
    { list: { items: [0, 1] } },
  ] } }, dialect: "ioParameter", sources: [], scopeLocal: false });
  assert.deepEqual(user.envelope.outputs, [{ target: "totals", source: { structured: { nodes: [
    { script: { payload: { format: "javascript", source: "1", resource: null } } },
    { map: { entries: [{ key: "sum", keyValue: { literal: { value: { kind: "string", value: "sum" } } }, value: 0 }] } },
  ] } }, dialect: "ioParameter", sources: [], scopeLocal: false }]);
  const timer = element(p, "W").event.payload;
  assert.deepEqual([timer.role.catch.subscription.trigger.timer.payload.exclusive, timer.envelope.retryCycles], [true, [{ literal: { value: "R5/PT1M" } }]]);
  assert.deepEqual(element(p, "C").event.payload.role.catch.subscription.dataOutputs,
    [{ id: "Out", name: null, itemRef: { id: "Order", isCollection: false }, collection: false, unboundReference: false, unassociated: false, dataStore: null }]);
});

// BpmnParseUtil.java:152-215: a holder of several child elements is a deployment error CIB raises, so it is carried for
// admission to refuse; what CIB's parse ignores is refused by the reader, naming the element holding the parameters.
test("a structured parameter's holder of several values is carried, and the content CIB ignores is refused", async () => {
  const io = (parameter: string): string =>
    model(`<bpmn:userTask id="U"><bpmn:extensionElements><camunda:inputOutput>${parameter}</camunda:inputOutput></bpmn:extensionElements></bpmn:userTask>`);
  const nodes = async (parameter: string): Promise<unknown> =>
    element(await program(io(parameter)), "U").activity.payload.envelope.inputs[0].source.structured.nodes;
  const text = (value: string): Json => ({ value: { body: { literal: { value: { kind: "string", value } } } } });
  assert.deepEqual(await nodes(`<camunda:inputParameter name="p"><camunda:list/><camunda:value>b</camunda:value></camunda:inputParameter>`),
    [{ list: { items: [] } }, text("b"), { several: { values: [0, 1] } }]);
  assert.deepEqual(await nodes(`<camunda:inputParameter name="p"><camunda:map><camunda:entry><camunda:value>a</camunda:value><camunda:value>b</camunda:value></camunda:entry></camunda:map></camunda:inputParameter>`),
    [text("a"), text("b"), { several: { values: [0, 1] } },
      { map: { entries: [{ key: "", keyValue: { literal: { value: { kind: "string", value: "" } } }, value: 2 }] } }]);
  const refused = async (parameter: string): Promise<unknown> => {
    const result = await read(io(parameter));
    assert.equal(result.kind, "refused", JSON.stringify(result));
    const { code, element: named } = result as Extract<KernelRead, { kind: "refused" }>;
    return [code, named];
  };
  for (const parameter of [
    `<camunda:inputParameter name="p"><camunda:map><camunda:entry key="k">v</camunda:entry><camunda:other/></camunda:map></camunda:inputParameter>`,
    `<camunda:inputParameter name="p"><camunda:list><camunda:value>a<camunda:list/></camunda:value></camunda:list></camunda:inputParameter>`,
    `<camunda:inputParameter name="p"><camunda:list>stray<camunda:value>a</camunda:value></camunda:list></camunda:inputParameter>`,
    `<camunda:inputParameter name="p">stray<camunda:list/></camunda:inputParameter>`,
  ]) assert.deepEqual(await refused(parameter), [ReadRefusalCode.UnknownExtension, "U"], parameter);
});

test("a candidate list's entries are trimmed as Java's String.trim trims them, and a bare last comma ends the list", async () => {
  const p = await program(model(`<bpmn:userTask id="U" camunda:candidateUsers="&#160;a ,b," camunda:candidateGroups=" g , h&#8195;"/>`));
  const user = element(p, "U").activity.payload.work.user.payload;
  assert.deepEqual(user.candidateUsers, [{ literal: { value: " a" } }, { literal: { value: "b" } }]);
  assert.deepEqual(user.candidateGroups, [{ literal: { value: "g" } }, { literal: { value: "h " } }]);
  const empty = await program(model(`<bpmn:userTask id="U" camunda:candidateGroups=""/>`));
  assert.deepEqual(element(empty, "U").activity.payload.work.user.payload.candidateGroups, []);
});

test("a candidate list keeps a comma after `$` or `{` until `}` closes it, as CIB's parseCommaSeparatedList does", async () => {
  const p = await program(model(`<bpmn:userTask id="U" camunda:candidateUsers="a,\${x ? 'p,q' : 'r'},$s,t, \${y}"
    camunda:candidateGroups="cost$center,finance" name="Review \${caseId}"/>`));
  const user = element(p, "U").activity.payload.work.user.payload;
  assert.deepEqual((user.candidateUsers as Json[]).map((entry) => Object.keys(entry)[0]), ["literal", "expression", "expression"]);
  assert.deepEqual(user.candidateUsers[0], { literal: { value: "a" } });
  assert.deepEqual(user.candidateGroups, [{ literal: { value: "cost$center,finance" } }]);
  assert.ok("expression" in (user.name as Json), "a name holding an expression marker is read as an expression");
});

test("error and escalation variables are read from their event definitions", async () => {
  const p = await program(model(`<bpmn:task id="T"/><bpmn:boundaryEvent id="B" attachedToRef="T">
      <bpmn:errorEventDefinition errorRef="Err" camunda:errorCodeVariable="c" camunda:errorMessageVariable="m"/></bpmn:boundaryEvent>
    <bpmn:boundaryEvent id="C" attachedToRef="T" cancelActivity="false">
      <bpmn:escalationEventDefinition escalationRef="Esc" camunda:escalationCodeVariable="v"/></bpmn:boundaryEvent>`,
  `<bpmn:error id="Err" errorCode="E1"/><bpmn:escalation id="Esc" escalationCode="X1"/>`));
  const [error, escalation] = element(p, "T").activity.payload.envelope.boundaries as Json[];
  assert.deepEqual(error?.subscription.trigger.error.payload, { code: "E1", codeVariable: "c", messageVariable: "m" });
  assert.deepEqual(escalation?.subscription.trigger.escalation.payload, { code: "X1", codeVariable: "v" });
  assert.equal(escalation?.interrupting, false);
});

test("under CIB-INT-0097 an empty Escalation code is carried as none and an empty Error code as itself, as CIB parses them", async () => {
  const p = await program(model(`<bpmn:task id="T"/><bpmn:boundaryEvent id="B" attachedToRef="T">
      <bpmn:errorEventDefinition errorRef="Err"/></bpmn:boundaryEvent>
    <bpmn:boundaryEvent id="C" attachedToRef="T" cancelActivity="false"><bpmn:escalationEventDefinition escalationRef="Esc"/></bpmn:boundaryEvent>
    <bpmn:endEvent id="EE"><bpmn:errorEventDefinition errorRef="Err"/></bpmn:endEvent>
    <bpmn:endEvent id="XE"><bpmn:escalationEventDefinition escalationRef="Esc"/></bpmn:endEvent>`,
  `<bpmn:error id="Err" errorCode=""/><bpmn:escalation id="Esc" escalationCode=""/><bpmn:error id="Unnamed" errorCode=""/>`), ["CIB-INT-0097"]);
  const [error, escalation] = element(p, "T").activity.payload.envelope.boundaries as Json[];
  assert.equal(error?.subscription.trigger.error.payload.code, "");
  assert.equal(escalation?.subscription.trigger.escalation.payload.code, null);
  assert.equal(element(p, "EE").event.payload.role.throw.record.error.payload.code, "");
  assert.equal(element(p, "XE").event.payload.role.throw.record.escalation.payload.code, null);
});

test("semantic choices are emitted in full shape and left to Kernel.Admission", async () => {
  const eventSubProcess = await program(model(`<bpmn:startEvent id="S"/><bpmn:subProcess id="ESP" triggeredByEvent="true">
    <bpmn:startEvent id="ES"><bpmn:messageEventDefinition messageRef="M"/></bpmn:startEvent><bpmn:endEvent id="EE"/>
    <bpmn:sequenceFlow id="ef" sourceRef="ES" targetRef="EE"/></bpmn:subProcess>`, `<bpmn:message id="M"/>`));
  const kind = element(eventSubProcess, "ESP").scope.payload.kind.eventSubProcess;
  assert.equal(kind.interrupting, true);
  assert.equal(kind.start.trigger.message.payload.messageRef, "M");
  assert.equal(kind.start.trigger.message.payload.name, null);
  assert.ok(element(eventSubProcess, "ES").start.payload.subscription);

  const foreignCondition = await program(model(`<bpmn:exclusiveGateway id="X"/><bpmn:endEvent id="E"/>
    <bpmn:sequenceFlow id="f" sourceRef="X" targetRef="E"><bpmn:conditionExpression xsi:type="bpmn:tFormalExpression" xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance">\${a &gt; 1}</bpmn:conditionExpression></bpmn:sequenceFlow>`));
  assert.deepEqual(element(foreignCondition, "X").gateway.payload.kind.exclusive.candidates, ["f"]);
  assert.deepEqual(foreignCondition.flows[0].condition, { juel: { nodes: [
    { identifier: { name: "a" } }, { integer: { digits: "1" } }, { binary: { payload: { op: "gt", left: 0, right: 1 } } },
  ] } });

  const compensationInput = await program(model(`<bpmn:property id="Prop"/><bpmn:userTask id="U"/>
    <bpmn:boundaryEvent id="B" attachedToRef="U"><bpmn:compensateEventDefinition/></bpmn:boundaryEvent>
    <bpmn:serviceTask id="H" isForCompensation="true"><bpmn:ioSpecification><bpmn:dataInput id="I"/><bpmn:inputSet><bpmn:dataInputRefs>I</bpmn:dataInputRefs></bpmn:inputSet><bpmn:outputSet/></bpmn:ioSpecification>
      <bpmn:dataInputAssociation><bpmn:sourceRef>Prop</bpmn:sourceRef><bpmn:targetRef>I</bpmn:targetRef></bpmn:dataInputAssociation></bpmn:serviceTask>
    <bpmn:association id="A" sourceRef="B" targetRef="H"/>`));
  assert.deepEqual(element(compensationInput, "U").activity.payload.envelope.compensationHandlers, ["H"]);
  assert.equal(element(compensationInput, "U").activity.payload.envelope.forCompensation, false);
  assert.equal(element(compensationInput, "H").activity.payload.envelope.forCompensation, true);
  assert.deepEqual(element(compensationInput, "H").activity.payload.envelope.inputs, [{ target: "I", source: { expression: { body: { variable: { name: "Prop" } } } }, dialect: "dataAssociation", sources: ["Prop"], scopeLocal: false }]);
});

test("a definition the BPMN tables do not list for its position is read as written, for admission to refuse", async () => {
  const unlisted = (form: unknown): Json => ({ unlisted: { form } });
  const xsi = `xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance"`;
  const timer = `<bpmn:timerEventDefinition><bpmn:timeDuration>PT1S</bpmn:timeDuration></bpmn:timerEventDefinition>`;
  const conditional = `<bpmn:conditionalEventDefinition><bpmn:condition xsi:type="bpmn:tFormalExpression" ${xsi}>\${a}</bpmn:condition></bpmn:conditionalEventDefinition>`;
  const ended = async (definition: string): Promise<Json> =>
    element(await program(model(`<bpmn:endEvent id="E">${definition}</bpmn:endEvent>`)), "E").event.payload.role.throw.record;
  // The IL spells Terminate once, as a Terminate End Event's throw; an unlisted Terminate carries the same name.
  const terminate = await ended("<bpmn:terminateEventDefinition/>");
  assert.equal(typeof terminate, "string");
  const caught = async (definitions: string): Promise<Json> =>
    element(await program(model(`<bpmn:intermediateCatchEvent id="C">${definitions}</bpmn:intermediateCatchEvent>`, `<bpmn:message id="M"/>`)), "C")
      .event.payload.role.catch.subscription;
  assert.deepEqual((await caught("")).trigger, unlisted("absent"));
  assert.deepEqual((await caught("<bpmn:timerEventDefinition/>")).trigger, unlisted("timerWithoutTime"));
  assert.deepEqual((await caught("<bpmn:terminateEventDefinition/>")).trigger, unlisted(terminate));
  const multiple = await caught(`<bpmn:messageEventDefinition messageRef="M"/><bpmn:linkEventDefinition name="L"/>`);
  assert.deepEqual(multiple.alternatives, [unlisted("link")]);

  const started = async (definition: string): Promise<Json> =>
    element(await program(model(`<bpmn:startEvent id="S">${definition}</bpmn:startEvent>`)), "S").start.payload.subscription.trigger;
  assert.deepEqual(await started("<bpmn:terminateEventDefinition/>"), unlisted(terminate));
  assert.deepEqual(await started(`<bpmn:linkEventDefinition name="L"/>`), unlisted("link"));

  const attached = async (definition: string): Promise<Json> =>
    element(await program(model(`<bpmn:task id="T"/><bpmn:boundaryEvent id="B" attachedToRef="T">${definition}</bpmn:boundaryEvent>`)), "T")
      .activity.payload.envelope.boundaries[0].subscription.trigger;
  assert.deepEqual(await attached(""), unlisted("absent"));
  assert.deepEqual(await attached(`<bpmn:linkEventDefinition name="L"/>`), unlisted("link"));

  assert.deepEqual(await ended(timer), unlisted("timer"));
  assert.deepEqual(await ended(conditional), unlisted("condition"));
  assert.deepEqual(await ended(`<bpmn:linkEventDefinition name="L"/>`), unlisted("link"));
  const thrown = element(await program(model(`<bpmn:intermediateThrowEvent id="I"><bpmn:linkEventDefinition name="L"/><bpmn:terminateEventDefinition/></bpmn:intermediateThrowEvent>`)), "I")
    .event.payload;
  assert.deepEqual([thrown.role.throw.record, thrown.alternativeThrows], [unlisted("link"), [terminate]]);
});

test("an Event Sub-Process carries its triggered start's subscription wherever that start stands, else none", async () => {
  const kindOf = async (starts: string): Promise<Json> =>
    element(await program(model(`<bpmn:subProcess id="ESP" triggeredByEvent="true">${starts}</bpmn:subProcess>`)), "ESP")
      .scope.payload.kind.eventSubProcess;
  const none = `<bpmn:startEvent id="N" isInterrupting="false"/>`;
  const timed = `<bpmn:startEvent id="Z"><bpmn:timerEventDefinition><bpmn:timeDuration>PT1S</bpmn:timeDuration></bpmn:timerEventDefinition></bpmn:startEvent>`;
  const noneFirst = await kindOf(none + timed);
  assert.deepEqual(noneFirst, await kindOf(timed + none));
  assert.deepEqual(noneFirst.start.trigger, { timer: { payload: { schedule: { duration: { value: { literal: { value: "PT1S" } } } }, exclusive: null } } });
  assert.equal(noneFirst.interrupting, true);
  const untriggered = await kindOf(none);
  assert.deepEqual([untriggered.start.trigger, untriggered.interrupting], [{ unlisted: { form: "absent" } }, false]);
  assert.deepEqual((await kindOf("")).start.trigger, { unlisted: { form: "absent" } });
});

test("a compensation handler stays in the container that declares it", async () => {
  const compensable = `<bpmn:userTask id="U"/><bpmn:boundaryEvent id="B" attachedToRef="U"><bpmn:compensateEventDefinition/></bpmn:boundaryEvent>`;
  const handler = `<bpmn:manualTask id="H" isForCompensation="true"/>`;
  const association = `<bpmn:association id="A" sourceRef="B" targetRef="H"/>`;
  const children = (p: Json, id: string): string[] => element(p, id).scope.payload.children;
  const parent = (p: Json, id: string): string | null => (Object.values(element(p, id))[0] as Json).header.parent;
  // CIB links each (`BpmnParse.java:848-883`, recursive `CoreActivity.findActivity`); admission refuses the first two
  // as `compensation.handlerPlacement`, so the reader must not move the handler beside its subject.
  const outside = await program(model(`<bpmn:subProcess id="T">${compensable}</bpmn:subProcess>${handler}${association}`));
  assert.equal(parent(outside, "H"), null);
  assert.deepEqual(children(outside, "T"), ["U"]);
  assert.deepEqual(element(outside, "U").activity.payload.envelope.compensationHandlers, ["H"]);
  const sibling = await program(model(`${compensable}<bpmn:subProcess id="Y">${handler}</bpmn:subProcess>${association}`));
  assert.equal(parent(sibling, "H"), "Y");
  assert.deepEqual(children(sibling, "Y"), ["H"]);
  const nested = await program(model(`<bpmn:subProcess id="T">${compensable}${handler}</bpmn:subProcess>${association}`));
  assert.equal(parent(nested, "H"), "T");
  assert.deepEqual(children(nested, "T"), ["U", "H"]);
});

test("a Compensation Event Sub-Process is read whole, its start, end and flows included, whatever its end throws", async () => {
  const body = (end: string): string => model(`<bpmn:subProcess id="T"><bpmn:userTask id="U"/>
    <bpmn:subProcess id="Undo" triggeredByEvent="true">
      <bpmn:startEvent id="UndoStart"><bpmn:compensateEventDefinition/></bpmn:startEvent>
      <bpmn:task id="UndoTask"/><bpmn:endEvent id="UndoEnd">${end}</bpmn:endEvent>
      <bpmn:sequenceFlow id="u1" sourceRef="UndoStart" targetRef="UndoTask"/>
      <bpmn:sequenceFlow id="u2" sourceRef="UndoTask" targetRef="UndoEnd"/>
    </bpmn:subProcess></bpmn:subProcess>`, `<bpmn:escalation id="Esc" escalationCode="UNDO_ESCALATED"/>`);
  for (const end of ["", `<bpmn:escalationEventDefinition escalationRef="Esc"/>`]) {
    const p = await program(body(end));
    assert.deepEqual(element(p, "Undo").scope.payload.children, ["UndoStart", "UndoTask", "UndoEnd"]);
    assert.deepEqual(p.flows.map((flow: Json) => flow.id).filter((id: string) => id.startsWith("u")), ["u1", "u2"]);
    assert.deepEqual(element(p, "UndoStart").start.payload.outgoing, ["u1"]);
    assert.deepEqual(element(p, "UndoTask").activity.payload.envelope.incoming, ["u1"]);
    assert.deepEqual(element(p, "UndoEnd").event.payload.incoming, ["u2"]);
  }
  const escalated = await program(body(`<bpmn:escalationEventDefinition escalationRef="Esc"/>`));
  assert.equal(element(escalated, "UndoEnd").event.payload.role.throw.record.escalation.payload.code, "UNDO_ESCALATED");
});

test("a condition with no named language is read as JUEL (CIB-EXT-0030), never as Simple Boolean", async () => {
  const flowWith = (language: string): string => model(`<bpmn:exclusiveGateway id="X" default="z"/><bpmn:endEvent id="E"/>
    <bpmn:sequenceFlow id="c" sourceRef="X" targetRef="E"><bpmn:conditionExpression xsi:type="bpmn:tFormalExpression" xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance"${language}>isPresent(a)</bpmn:conditionExpression></bpmn:sequenceFlow>
    <bpmn:sequenceFlow id="z" sourceRef="X" targetRef="E"/>`);
  const condition = async (xml: string): Promise<unknown> => (await program(xml)).flows.find((entry: Json) => entry.id === "c").condition;
  assert.deepEqual(await condition(flowWith("")), { juel: { nodes: [{ text: { value: "isPresent(a)" } }] } });
  assert.deepEqual(await condition(declared(flowWith(""))), { simpleBoolean: { body: { isPresent: { name: "a" } } } });
  assert.deepEqual(await condition(flowWith(` language="urn:bpmn-lean:expression:simple-boolean:v1"`)), { simpleBoolean: { body: { isPresent: { name: "a" } } } });
});

test("a Send Task is read as an effect only as CIB-EXT-0023's configured handler", async () => {
  const p = await program(model(`<bpmn:sendTask id="Class" camunda:class="x.Y"/><bpmn:sendTask id="Bpmn" implementation="urn:x" operationRef="O"/>
    <bpmn:sendTask id="Named" messageRef="M" camunda:delegateExpression="\${d}"/>
    <bpmn:sendTask id="Output" camunda:delegateExpression="\${d}"><bpmn:extensionElements><camunda:inputOutput><camunda:outputParameter name="r">x</camunda:outputParameter></camunda:inputOutput></bpmn:extensionElements></bpmn:sendTask>`,
  `<bpmn:message id="M"/><bpmn:interface id="I" name="I"><bpmn:operation id="O" name="O"><bpmn:inMessageRef>M</bpmn:inMessageRef></bpmn:operation></bpmn:interface>`));
  for (const id of ["Class", "Bpmn", "Named", "Output"]) {
    assert.ok(Object.hasOwn(element(p, id).activity.payload.work, "send"), id);
    assert.equal(element(p, id).activity.header.sourceType, "sendTask", id);
  }
});

test("a Send Task without an implementation is read as Send work, a declared one as an effect", async () => {
  const p = await program(model(`<bpmn:sendTask id="Plain" messageRef="M"/><bpmn:sendTask id="Delegate" camunda:delegateExpression="\${d}"/>`, `<bpmn:message id="M"/>`));
  assert.deepEqual(element(p, "Plain").activity.payload.work, { send: { payload: {
    binding: { protocol: "##WebService", operation: "" },
    declared: null,
    delegateRoot: null,
    resultVariable: null,
    fields: [],
    recipient: null,
    correlation: [],
    messageRef: "M",
    operationRef: null,
    properties: [], connector: null,
  } } });
  assert.equal(element(p, "Plain").activity.header.sourceType, "sendTask");
  assert.deepEqual(element(p, "Delegate").activity.payload.work, { service: { payload: {
    protocol: "urn:bpmn-lean:effect-protocol:camunda-delegate-expression-v1", operation: "\${d}", keyed: true, declared: { family: "delegateExpression", text: "\${d}", topic: null, errorDefinitions: [] },
    delegateRoot: "d", resultVariable: null, fields: [], taskDefinition: false, properties: [], connector: null,
  } } });
  // CIB records the tag name as the activity type (`BpmnParse.java:1912`), whichever behaviour performs the task.
  assert.equal(element(p, "Delegate").activity.header.sourceType, "sendTask");
});

test("a Task's task-definition extension is read as Service work marked as the extension's, whatever the options", async () => {
  const xml = model(`<bpmn:task id="Configured"><bpmn:extensionElements>
    <bpmnLean:taskDefinition xmlns:bpmnLean="urn:bpmn-lean:bpmn:extensions:v1" type="urn:bpmn-lean:task-handler:probe-v1"/>
    </bpmn:extensionElements></bpmn:task><bpmn:task id="Plain"/>`);
  // Admission, not the reader, refuses the extension where CIB-LIM-0011 selects `configuredTask = refused`.
  for (const relations of [[], ["CIB-LIM-0011"]]) {
    const result = await readKernelProgram({
      bytes: new TextEncoder().encode(xml), overlay: null, profile: "any-profile", limits: { maxBytes: 1 << 20, parserDeadlineMs: 2_000 },
    }, kernelProfileOptions(relations));
    assert.equal(result.kind, "read", JSON.stringify(result));
    const p = (result as Extract<KernelRead, { kind: "read" }>).program as Json;
    assert.deepEqual(element(p, "Configured").activity.payload.work, { service: { payload: {
      protocol: "urn:bpmn-lean:effect-protocol:activity-v1", operation: "urn:bpmn-lean:effect-operation:probe-v1", keyed: false, declared: null,
      delegateRoot: null, resultVariable: null, fields: [], taskDefinition: true, properties: [], connector: null,
    } } }, relations.join());
    assert.equal(element(p, "Plain").activity.payload.work, "none", relations.join());
  }
});

test("an unknown element or attribute or an unsafe source is refused with a stable code", async () => {
  assert.equal(await refusal(model(`<bpmn:complexGateway id="G"/>`)), ReadRefusalCode.UnknownElement);
  assert.equal(await refusal(`<?xml version="1.0"?><bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" id="D" targetNamespace="urn:t"><bpmn:process id="P" isExecutable="true"><bpmn:task id="T" a="1"/></bpmn:process></bpmn:definitions>`), ReadRefusalCode.ParserWarning);
  assert.equal(await refusal(model(`<bpmn:unknownThing id="T"/>`)), ReadRefusalCode.ParserWarning);
  assert.equal(await refusal(model(`<bpmn:boundaryEvent id="B" cancelActivity="1"/>`)), ReadRefusalCode.SourceAmbiguousBoolean);
  assert.equal(await refusal(`<!DOCTYPE x><a/>`), ReadRefusalCode.SourceDoctype);
});

test("a CIB attribute the IL has no field for is retained for admission, never dropped", async () => {
  // CIB may act on an uncarried attribute, so only the profile's register-backed inert table lets it pass (AD1).
  const result = await read(model(`<bpmn:serviceTask id="T" camunda:delegateExpression="\${x}" camunda:asyncBefore="true"/>
    <bpmn:businessRuleTask id="R" camunda:decisionRef="d" camunda:resultVariableName="r"/>`));
  assert.equal(result.kind, "read", JSON.stringify(result));
  assert.deepEqual(((result as Extract<KernelRead, { kind: "read" }>).program as unknown as { retainedExtensions: unknown }).retainedExtensions, [{
    name: { namespace: "http://camunda.org/schema/1.0/bpmn", localName: "resultVariableName" }, elementType: "bpmn:BusinessRuleTask",
    element: "R", form: "attribute",
  }]);
});

test("a conditional Event without a condition has no schema", async () => {
  assert.equal(await refusal(model(`<bpmn:intermediateCatchEvent id="C"><bpmn:conditionalEventDefinition/></bpmn:intermediateCatchEvent>`)), ReadRefusalCode.SourceSchema);
});

test("the reader does not depend on the profile: only the program's identity changes", async () => {
  const xml = model(`<bpmn:userTask id="U"/>`);
  const left = await read(xml, "profile-a") as Extract<KernelRead, { kind: "read" }>;
  const right = await read(xml, "profile-b") as Extract<KernelRead, { kind: "read" }>;
  const withoutProfile = (program: KernelJson): Json => ({ ...(program as Json), identity: { ...(program as Json).identity, profile: "" } });
  assert.deepEqual(withoutProfile(left.program), withoutProfile(right.program));
});

test("the reader imports nothing from semantic-core", async () => {
  const directory = new URL("../src/kernel-reader/", import.meta.url);
  for (const name of await readdir(directory)) {
    const source = await readFile(new URL(name, directory), "utf8");
    assert.doesNotMatch(source, /@bpmn-lean\/semantic-core/u, name);
  }
});

test("a correlation key applies to a Message Flow from every container that groups it, the Collaboration and Sub-Conversations included", async () => {
  // BPMN 2.0.2 §8.4.2 (BPMN-2.0.2.md:2541): "The keys applying to a Message Flow are the keys of containers or
  // groupings of the Message Flow, such as Collaborations ... and Conversation Nodes".
  const original = await readFile(new URL("../../../scenarios/message-key-correlation/process.bpmn", import.meta.url), "utf8");
  const key = /\s*<bpmn:correlationKey[\s\S]*?<\/bpmn:correlationKey>/u.exec(original)?.[0] ?? "";
  const conversation = /<bpmn:conversation id="Conversation_Settlement">[\s\S]*?<\/bpmn:conversation>/u.exec(original)?.[0] ?? "";
  assert.ok(key !== "" && conversation !== "");
  const onCollaboration = original.replace(key, "").replace("</bpmn:collaboration>", `${key}</bpmn:collaboration>`);
  const onSubConversation = original.replace(conversation,
    `<bpmn:subConversation id="SubConversation_Settlement">${key}${conversation.replace(key, "")}</bpmn:subConversation>`);
  const criteria = async (xml: string): Promise<string> => {
    const result = await read(xml);
    assert.equal(result.kind, "read", JSON.stringify(result));
    const found: unknown[] = [];
    const visit = (node: unknown): void => {
      if (node === null || typeof node !== "object") return;
      if ("correlation" in node) found.push((node as { correlation: unknown }).correlation);
      for (const value of Object.values(node)) visit(value);
    };
    visit(result.kind === "read" ? result.program : null);
    return JSON.stringify(found);
  };
  const expected = await criteria(original);
  assert.match(expected, /CorrelationKey_SettlementReference/u);
  assert.equal(await criteria(onCollaboration), expected);
  assert.equal(await criteria(onSubConversation), expected);
});

test("a correlation criterion carries its key's Correlation Properties and the one its binding binds", async () => {
  // BPMN 2.0.2 Table 8.31 makes a key's properties its partial keys and Table 8.35 relates each binding to one of them;
  // admission compares the two (`message.correlation.compositeKey`, `message.correlation.bindingOutsideKey`).
  const original = await readFile(new URL("../../../scenarios/message-key-correlation/process.bpmn", import.meta.url), "utf8");
  const second = `<bpmn:correlationProperty id="CorrelationProperty_Second" name="second">
    <bpmn:correlationPropertyRetrievalExpression messageRef="Message_SettlementConfirmed"><bpmn:messagePath>payload</bpmn:messagePath>
    </bpmn:correlationPropertyRetrievalExpression></bpmn:correlationProperty>`;
  const keyRef = "<bpmn:correlationPropertyRef>CorrelationProperty_SettlementReference</bpmn:correlationPropertyRef>";
  const bound = `correlationPropertyRef="CorrelationProperty_SettlementReference"`;
  assert.ok(original.includes(keyRef) && original.includes(bound));
  const criteriaOf = async (xml: string): Promise<unknown[]> => {
    const result = await read(xml);
    assert.equal(result.kind, "read", JSON.stringify(result));
    const found: unknown[] = [];
    const visit = (node: unknown): void => {
      if (node === null || typeof node !== "object") return;
      if ("correlation" in node) found.push(...(node as { correlation: unknown[] }).correlation);
      for (const value of Object.values(node)) visit(value);
    };
    visit(result.kind === "read" ? result.program : null);
    return found;
  };
  const withSecond = (xml: string): string => xml.replace("<bpmn:correlationProperty", `${second}<bpmn:correlationProperty`);
  const pick = (criteria: unknown[]) => criteria.map((entry) => {
    const { keyProperties, property } = entry as { keyProperties: unknown; property: unknown };
    return { keyProperties, property };
  });
  assert.deepEqual(pick(await criteriaOf(original)),
    [{ keyProperties: ["CorrelationProperty_SettlementReference"], property: "CorrelationProperty_SettlementReference" }]);
  assert.deepEqual(pick(await criteriaOf(withSecond(original).replace(keyRef,
    `${keyRef}<bpmn:correlationPropertyRef>CorrelationProperty_Second</bpmn:correlationPropertyRef>`))),
  [{ keyProperties: ["CorrelationProperty_SettlementReference", "CorrelationProperty_Second"], property: "CorrelationProperty_SettlementReference" }]);
  assert.deepEqual(pick(await criteriaOf(withSecond(original).replace(bound, `correlationPropertyRef="CorrelationProperty_Second"`))),
    [{ keyProperties: ["CorrelationProperty_SettlementReference"], property: "CorrelationProperty_Second" }]);
});

test("camunda:executionListener is read in document order on a process, a flow node, a boundary and a Sequence Flow", async () => {
  const xml = `<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="${camunda}" id="D" targetNamespace="urn:t">
<bpmn:error id="Err" errorCode="E"/>
<bpmn:process id="P" isExecutable="true">
<bpmn:extensionElements><camunda:executionListener event="start" class="org.example.Audit"/></bpmn:extensionElements>
<bpmn:startEvent id="S"/>
<bpmn:userTask id="W"><bpmn:extensionElements>
<camunda:executionListener event="end" delegateExpression="\${audit.notify(execution)}"><camunda:field name="to" stringValue="ops"/></camunda:executionListener>
<camunda:executionListener event="start" expression="\${execution.setVariable('a', 1)}"/>
<camunda:executionListener event="end"><camunda:script scriptFormat="javascript">x = 1;</camunda:script></camunda:executionListener>
</bpmn:extensionElements></bpmn:userTask>
<bpmn:boundaryEvent id="B" attachedToRef="W"><bpmn:extensionElements><camunda:executionListener event="start"/></bpmn:extensionElements>
<bpmn:errorEventDefinition errorRef="Err"/></bpmn:boundaryEvent>
<bpmn:endEvent id="E"/>
<bpmn:sequenceFlow id="F1" sourceRef="S" targetRef="W"/>
<bpmn:sequenceFlow id="F2" sourceRef="W" targetRef="E"><bpmn:extensionElements><camunda:executionListener event="ignored" class="org.example.Take"/></bpmn:extensionElements></bpmn:sequenceFlow>
</bpmn:process></bpmn:definitions>`;
  const p = await program(xml);
  const handler = (family: string, text: string, delegateRoot: string | null, fields: Json[] = []): Json =>
    ({ handler: { payload: { family, text, delegateRoot, fields } } });
  assert.deepEqual(p["listeners"], [{ event: "start", implementation: handler("javaClass", "org.example.Audit", null) }]);
  const envelope = (element(p, "W").activity.payload as Json).envelope as Json;
  assert.deepEqual(envelope["listeners"], [
    { event: "end", implementation: handler("delegateExpression", "${audit.notify(execution)}", "audit", [{ name: "to", stringValue: "ops", expression: null }]) },
    { event: "start", implementation: handler("expression", "${execution.setVariable('a', 1)}", "execution") },
    { event: "end", implementation: { script: { payload: { format: "javascript", source: "x = 1;", resource: null } } } },
  ]);
  const boundaries = envelope["boundaries"] as Json[];
  assert.deepEqual((boundaries[0]?.["envelope"] as Json)["listeners"], [{ event: "start", implementation: null }]);
  const flows = p["flows"] as Json[];
  assert.deepEqual(flows.find((entry) => entry["id"] === "F2")?.["listeners"], [{ event: "ignored", implementation: handler("javaClass", "org.example.Take", null) }]);
  assert.deepEqual(flows.find((entry) => entry["id"] === "F1")?.["listeners"], []);
  assert.deepEqual(p["retainedExtensions"], []);
});

test("camunda:jobPriority is read on a flow node and a process, camunda:taskPriority on a Service Task and a process", async () => {
  const xml = `<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="${camunda}" id="D" targetNamespace="urn:t">
<bpmn:process id="P" isExecutable="true" camunda:jobPriority="3" camunda:taskPriority="\${base}">
<bpmn:startEvent id="S" camunda:jobPriority="\${urgent ? 9 : 1}"/>
<bpmn:serviceTask id="W" camunda:type="external" camunda:topic="t" camunda:jobPriority="5" camunda:taskPriority="7"/>
</bpmn:process></bpmn:definitions>`;
  const p = await program(xml);
  const literal = (value: string): Json => ({ literal: { value } });
  assert.deepEqual((p["priorities"] as Json)["job"], literal("3"));
  assert.notEqual((p["priorities"] as Json)["task"], null);
  assert.deepEqual(((element(p, "W").activity.payload as Json).envelope as Json)["priorities"], { job: literal("5"), task: literal("7") });
  const start = ((element(p, "S").start.payload as Json).envelope as Json)["priorities"] as Json;
  assert.notEqual(start["job"], null);
  assert.equal(start["task"], null);
  assert.deepEqual(p["jobPriorityOverrides"], []);
});
