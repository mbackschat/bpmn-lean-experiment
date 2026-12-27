/**
 * A Data Association connects an item of its own Activity or Event with an item of a Scope around it (BPMN 2.0.2
 * §10.4.1): an input association fills the element's own item from outside and an output association copies one out.
 * Any other end is refused as `source.dataAssociationEnd` under every profile, since BPMN gives the copy no meaning, and an
 * Activity whose source stayed absent would wait for ever. A Data Store, a Data Object Reference without its Data Object
 * and an item of a Sub-Process elsewhere at the far end are admission's to refuse.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { kernelProfileOptions, readKernelProgram } from "@bpmn-lean/bpmn-source";
import type { KernelRead } from "@bpmn-lean/bpmn-source";

const code = "source.dataAssociationEnd";
const drawnDataRelations = ["CIB-LIM-0202", "CIB-LIM-0203", "CIB-LIM-0204"];

/** A process holding `body` and the Data Objects `O` and `O2`, each with a Reference, `R` and `R2`. */
const model = (body: string): string => `<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" id="D" targetNamespace="urn:t">
<bpmn:process id="P" isExecutable="true">${body}<bpmn:dataObject id="O"/><bpmn:dataObjectReference id="R" dataObjectRef="O"/>
<bpmn:dataObject id="O2"/><bpmn:dataObjectReference id="R2" dataObjectRef="O2"/></bpmn:process></bpmn:definitions>`;

const read = (body: string, relations: readonly string[] = []): Promise<KernelRead> => readKernelProgram({
  bytes: new TextEncoder().encode(model(body)), overlay: null, profile: "association-ends", limits: { maxBytes: 1 << 20, parserDeadlineMs: 2_000 },
}, kernelProfileOptions(relations));

const input = (source: string, target: string, id = "In"): string =>
  `<bpmn:dataInputAssociation id="${id}"><bpmn:sourceRef>${source}</bpmn:sourceRef><bpmn:targetRef>${target}</bpmn:targetRef></bpmn:dataInputAssociation>`;
const output = (sources: readonly string[], target: string, id = "Out"): string =>
  `<bpmn:dataOutputAssociation id="${id}">${sources.map((source) => `<bpmn:sourceRef>${source}</bpmn:sourceRef>`).join("")}<bpmn:targetRef>${target}</bpmn:targetRef></bpmn:dataOutputAssociation>`;
/** An `ioSpecification` with the Data Input `<prefix>I` and the Data Output `<prefix>O`. */
const io = (prefix: string): string => `<bpmn:ioSpecification id="${prefix}Io"><bpmn:dataInput id="${prefix}I"/><bpmn:dataOutput id="${prefix}O"/>` +
  `<bpmn:inputSet id="${prefix}Is"><bpmn:dataInputRefs>${prefix}I</bpmn:dataInputRefs></bpmn:inputSet>` +
  `<bpmn:outputSet id="${prefix}Os"><bpmn:dataOutputRefs>${prefix}O</bpmn:dataOutputRefs></bpmn:outputSet></bpmn:ioSpecification>`;
const activity = (type: string, content: string, id = "T"): string => `<bpmn:${type} id="${id}">${content}</bpmn:${type}>`;

const loop = (content: string): string => `<bpmn:multiInstanceLoopCharacteristics id="L" isSequential="true">${content}</bpmn:multiInstanceLoopCharacteristics>`;

const taskKinds = ["task", "manualTask", "userTask", "serviceTask", "sendTask", "receiveTask", "scriptTask", "businessRuleTask", "callActivity"];
const scopeKinds = ["subProcess", "transaction"];

async function refusedAt(body: string, element: string, evidence: string): Promise<void> {
  for (const relations of [[], drawnDataRelations]) {
    const result = await read(body, relations);
    assert.deepEqual(result, { kind: "refused", code, element, evidence }, body);
  }
}

test("an association between two items of the Scope around it is refused at every Activity, with and without an ioSpecification", async () => {
  for (const kind of [...taskKinds, ...scopeKinds]) for (const own of ["", io("T") + input("R", "TI", "Fill")]) {
    await refusedAt(activity(kind, own + input("R", "O2")), "T", "dataInputAssociation.targetRef O2 is no item its element fills");
    await refusedAt(activity(kind, own + output(["O"], "O2")), "T", "dataOutputAssociation.sourceRef O is no item its element copies out");
    await refusedAt(activity(kind, own + output(["R"], "R2")), "T", "dataOutputAssociation.sourceRef R is no item its element copies out");
  }
});

test("an own end in another Activity is refused, an enclosing one's included", async () => {
  const other = activity("userTask", io("U") + input("R", "UI", "Fill"), "U");
  await refusedAt(other + activity("userTask", input("R", "UI")), "T", "dataInputAssociation.targetRef UI is no item its element fills");
  await refusedAt(other + activity("userTask", output(["UO"], "O2")), "T", "dataOutputAssociation.sourceRef UO is no item its element copies out");
  const around = (content: string): string => activity("subProcess", `${io("S")}<bpmn:property id="SP"/>${input("R", "SI", "Fill")}${content}<bpmn:dataObject id="SD"/>`, "S");
  for (const kind of ["userTask", ...scopeKinds]) {
    await refusedAt(around(activity(kind, output(["SI"], "O2"))), "T", "dataOutputAssociation.sourceRef SI is no item its element copies out");
  }
  for (const item of ["SP", "SD"]) {
    await refusedAt(around(activity("subProcess", output([item], "O2"))), "T", `dataOutputAssociation.sourceRef ${item} is no item its element copies out`);
    await refusedAt(around(activity("subProcess", input("R", item))), "T", `dataInputAssociation.targetRef ${item} is no item its element fills`);
  }
});

/** The far end `item` of an association at `T` outside every Scope around it. */
const beyond = (association: string, item: string): string => `${association} ${item} is no item of a Scope around its element`;

test("an association between an Activity's own items, or with another element's, is refused", async () => {
  const both = (inputs: string, outputs = ""): string => io("T") + input("R", "TI", "Fill") + inputs + output(["TO"], "R2") + outputs;
  for (const kind of [...taskKinds, ...scopeKinds]) {
    await refusedAt(activity(kind, both(input("TO", "TI"))), "T", beyond("dataInputAssociation.sourceRef", "TO"));
    await refusedAt(activity(kind, both(input("R2", "TO"))), "T", "dataInputAssociation.targetRef TO is no item its element fills");
    await refusedAt(activity(kind, both("", output(["TO"], "TI", "Out2"))), "T", beyond("dataOutputAssociation.targetRef", "TI"));
    const user = activity("userTask", io("U") + input("R", "UI", "UFill"), "U");
    await refusedAt(user + activity(kind, both("", output(["TO"], "UI", "Out2"))), "T", beyond("dataOutputAssociation.targetRef", "UI"));
    await refusedAt(user + activity(kind, both(input("UO", "TI"))), "T", beyond("dataInputAssociation.sourceRef", "UO"));
  }
});

test("a loop's item stands at the ends its loop gives it alone", async () => {
  const looping = (content: string, id = "T"): string => activity("userTask", io(id) + input("R", `${id}I`, "Fill") + content +
    loop(`<bpmn:loopDataInputRef>R</bpmn:loopDataInputRef><bpmn:inputDataItem id="Item"/><bpmn:outputDataItem id="OutItem"/>`), id);
  await refusedAt(looping(input("R", "Item")), "T", "dataInputAssociation.targetRef Item is no item its element fills");
  await refusedAt(looping(input("OutItem", "TI")), "T", beyond("dataInputAssociation.sourceRef", "OutItem"));
  await refusedAt(looping(output(["Item"], "O2")), "T", "dataOutputAssociation.sourceRef Item is no item its element copies out");
  await refusedAt(looping(output(["TO"], "Item")), "T", beyond("dataOutputAssociation.targetRef", "Item"));
  await refusedAt(looping("", "U") + activity("userTask", io("T") + input("Item", "TI")), "T", beyond("dataInputAssociation.sourceRef", "Item"));
});

test("a far end in another Process is refused", async () => {
  const elsewhere = `</bpmn:process><bpmn:process id="Q"><bpmn:property id="QP"/><bpmn:dataObject id="QD"/><bpmn:dataObjectReference id="QR" dataObjectRef="QD"/>`;
  for (const item of ["QP", "QD", "QR"]) {
    await refusedAt(activity("userTask", io("T") + input(item, "TI")) + elsewhere, "T", beyond("dataInputAssociation.sourceRef", item));
    await refusedAt(activity("userTask", io("T") + output(["TO"], item)) + elsewhere, "T", beyond("dataOutputAssociation.targetRef", item));
  }
});

const throwing = (definition: string, content: string, type = "intermediateThrowEvent"): string => `<bpmn:${type} id="T">${content}${definition}</bpmn:${type}>`;
const escalation = `<bpmn:escalationEventDefinition id="Def"/>`;
const message = `<bpmn:messageEventDefinition id="Def"/>`;

test("an Event's association that fills or copies no item of the Event is refused", async () => {
  for (const type of ["intermediateThrowEvent", "endEvent"]) for (const definition of ["", escalation, message]) {
    await refusedAt(throwing(definition, input("R", "O2"), type), "T", "dataInputAssociation.targetRef O2 is no item its element fills");
  }
  const own = `<bpmn:dataOutput id="EO"/>`;
  const set = `<bpmn:outputSet id="EOs"><bpmn:dataOutputRefs>EO</bpmn:dataOutputRefs></bpmn:outputSet>`;
  const catching = (type: string, association: string): string => (type === "boundaryEvent" ? activity("userTask", "", "Host") : "") +
    `<bpmn:${type} id="T"${type === "boundaryEvent" ? ` attachedToRef="Host"` : ""}>${own}${association}${set}${message}</bpmn:${type}>`;
  for (const type of ["intermediateCatchEvent", "startEvent", "boundaryEvent"]) {
    await refusedAt(catching(type, output(["O"], "O2")), "T", "dataOutputAssociation.sourceRef O is no item its element copies out");
    await refusedAt(catching(type, output(["EO"], "UI")) + activity("userTask", io("U") + input("R", "UI", "UFill"), "U"), "T",
      beyond("dataOutputAssociation.targetRef", "UI"));
    assert.equal((await read(catching(type, output(["EO"], "O2")))).kind, "read", type);
  }
});

test("one foreign source among an output association's sources is refused", async () => {
  await refusedAt(activity("userTask", io("T") + input("R", "TI", "Fill") + output(["TO", "O"], "O2")), "T",
    "dataOutputAssociation.sourceRef O is no item its element copies out");
});

/** Forms whose own end is the Activity's, or that have none: what each means stays admission's to judge. */
const own: ReadonlyArray<Readonly<{ description: string; body: string }>> = [
  { description: "a Data Input filled and a Data Output read", body: activity("userTask", io("T") + input("R", "TI") + output(["TO"], "O2")) },
  { description: "a Data Input that an output association reads", body: activity("callActivity", io("T") + input("R", "TI") + output(["TI"], "O2")) },
  { description: "an output association without a source", body: activity("userTask", output([], "O2")) },
  { description: "a loop's items", body: activity("userTask", io("T") + input("R", "TI", "Fill") + input("Item", "TI") + output(["TO"], "OutItem") +
    output(["TO"], "O2", "Out2") + loop(`<bpmn:loopDataInputRef>TI</bpmn:loopDataInputRef><bpmn:inputDataItem id="Item"/><bpmn:outputDataItem id="OutItem"/>`)) },
  { description: "a loop's output item that an output association reads", body: activity("userTask", output(["OutItem"], "O2") +
    loop(`<bpmn:loopDataInputRef>R</bpmn:loopDataInputRef><bpmn:outputDataItem id="OutItem"/>`)) },
  ...scopeKinds.flatMap((kind) => [
    { description: `a ${kind}'s Property`, body: activity(kind, `<bpmn:property id="SP"/>${input("R", "SP")}${output(["SP"], "O2")}`) },
    { description: `a ${kind}'s Data Object, by itself and by its Reference`, body: activity(kind, `${input("R", "SD")}${output(["SR"], "O2")}` +
      `<bpmn:dataObject id="SD"/><bpmn:dataObjectReference id="SR" dataObjectRef="SD"/>`) },
  ]),
  { description: "a Data Store at the far end", body: activity("userTask", io("T") + input("SR", "TI") + output(["TO"], "SR")) + `<bpmn:dataStoreReference id="SR"/>` },
  { description: "a Data Object Reference without its Data Object at the far end", body: activity("userTask", io("T") + input("Loose", "TI") + output(["TO"], "Loose")) +
    `<bpmn:dataObjectReference id="Loose"/>` },
  { description: "an item of a Sub-Process elsewhere at the far end", body: activity("userTask", io("T") + input("Inner", "TI") + output(["TO"], "Inner")) +
    activity("subProcess", `<bpmn:dataObject id="Inner"/>`, "Sub") },
  { description: "an item of every Scope around the Activity", body: activity("subProcess", `${io("S")}<bpmn:property id="SP"/>${input("R", "SI", "SFill")}` +
    `${activity("userTask", io("T") + input("SI", "TI", "A1") + input("SP", "TI", "A2") + input("SD", "TI", "A3") + input("R", "TI", "A4") +
      output(["TO"], "SO", "B1") + output(["TO"], "SP", "B2") + output(["TO"], "O2", "B3"))}<bpmn:dataObject id="SD"/>`, "S") },
];

for (const { description, body } of own) {
  test(`${description} is read`, async () => {
    const result = await read(body);
    assert.equal(result.kind, "read", JSON.stringify(result));
  });
}

test("a Property no reading of its Activity takes is refused as such, whatever the association's other forms", async () => {
  const result = await read(activity("serviceTask", `<bpmn:property id="Prop"/>${input("R", "Prop")}${input("R", "O2", "In2")}`));
  assert.equal(result.kind === "refused" ? result.code : result.kind, "reader.unknownProperty");
});
