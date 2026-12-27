/**
 * A Data Association of an Activity connects an item of that Activity with one of the Scopes around it (BPMN 2.0.2
 * §10.4.1): an input association ends at the Activity's own item and an output association starts at one. Any other own
 * end is refused as `source.dataAssociationEnd` under every profile, since the kernel would copy between two items of the
 * Scope, a meaning BPMN gives no Data Association, and an Activity whose source is absent would wait for ever.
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
    await refusedAt(activity(kind, own + input("R", "O2")), "T", "dataInputAssociation.targetRef O2 is no item of the Activity");
    await refusedAt(activity(kind, own + output(["O"], "O2")), "T", "dataOutputAssociation.sourceRef O is no item of the Activity");
    await refusedAt(activity(kind, own + output(["R"], "R2")), "T", "dataOutputAssociation.sourceRef R is no item of the Activity");
  }
});

test("an own end in another Activity is refused, an enclosing one's included", async () => {
  const other = activity("userTask", io("U") + input("R", "UI", "Fill"), "U");
  await refusedAt(other + activity("userTask", input("R", "UI")), "T", "dataInputAssociation.targetRef UI is no item of the Activity");
  await refusedAt(other + activity("userTask", output(["UO"], "O2")), "T", "dataOutputAssociation.sourceRef UO is no item of the Activity");
  const around = (content: string): string => activity("subProcess", `${io("S")}<bpmn:property id="SP"/>${input("R", "SI", "Fill")}${content}<bpmn:dataObject id="SD"/>`, "S");
  await refusedAt(around(activity("userTask", output(["SI"], "O2"))), "T", "dataOutputAssociation.sourceRef SI is no item of the Activity");
  for (const item of ["SP", "SD"]) {
    await refusedAt(around(activity("subProcess", output([item], "O2"))), "T", `dataOutputAssociation.sourceRef ${item} is no item of the Activity`);
    await refusedAt(around(activity("subProcess", input("R", item))), "T", `dataInputAssociation.targetRef ${item} is no item of the Activity`);
  }
});

test("one foreign source among an output association's sources is refused", async () => {
  await refusedAt(activity("userTask", io("T") + input("R", "TI", "Fill") + output(["TO", "O"], "O2")), "T",
    "dataOutputAssociation.sourceRef O is no item of the Activity");
});

const loop = (content: string): string => `<bpmn:multiInstanceLoopCharacteristics id="L" isSequential="true">${content}</bpmn:multiInstanceLoopCharacteristics>`;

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
    { description: `a Data Input of the Sub-Process around a ${kind}`, body: activity("subProcess", io("S") + input("R", "SI", "Fill") +
      activity(kind, output(["SI"], "O2")), "S") },
  ]),
  { description: "a throw Event's and a catch Event's association", body: `<bpmn:intermediateThrowEvent id="T">${input("R", "O2")}</bpmn:intermediateThrowEvent>` +
    `<bpmn:intermediateCatchEvent id="C">${output(["O"], "O2")}<bpmn:messageEventDefinition id="M"/></bpmn:intermediateCatchEvent>` },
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
