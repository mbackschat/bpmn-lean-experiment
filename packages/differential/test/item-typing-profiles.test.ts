/**
 * The static ItemDefinition typing rules, read from BPMN under every catalog profile's own relations: an
 * ItemAwareElement's `isCollection` equals its ItemDefinition's (BPMN 2.0.2 Tables 10.52, 10.59, 10.60;
 * `data.itemCollection`), and a Data Association between two typed ends links one ItemDefinition (§10.4.1;
 * `data.associationItem`). CIB reads none of the typing attributes, so no profile selects another reading; each refused
 * form's control differs from it only in the attribute the rule reads.
 */
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readdirSync } from "node:fs";
import { test } from "node:test";

import { kernelAdmission, readCaseSource } from "./kernel-program.ts";

const profiles = readdirSync(new URL("../../../profiles/", import.meta.url), { withFileTypes: true })
  .filter((entry) => entry.isDirectory()).map((entry) => entry.name);

const definitions = (body: string): Uint8Array => new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn"
  id="Definitions_Typing"
  targetNamespace="urn:bpmn-lean:test:item-typing">
<bpmn:itemDefinition id="Order"/><bpmn:itemDefinition id="Invoice"/><bpmn:itemDefinition id="Orders" isCollection="true"/>
<bpmn:message id="M" name="M" itemRef="Order"/>
<bpmn:process id="Process_Typing" isExecutable="true">${body}</bpmn:process></bpmn:definitions>`);

/** `S -> X -> E`, `X` being `node`, beside the process-level `items`. */
const through = (node: string, items = ""): string => `${items}<bpmn:startEvent id="S"/>${node}<bpmn:endEvent id="E"/>
  <bpmn:sequenceFlow id="f1" sourceRef="S" targetRef="X"/><bpmn:sequenceFlow id="f2" sourceRef="X" targetRef="E"/>`;

/** The User Task `X` reading the Data Object `D` (`source`) into its Data Input `I` (`input`). */
const reading = (source: string, input: string): string => through(`<bpmn:userTask id="X">
  <bpmn:ioSpecification>${input}<bpmn:inputSet><bpmn:dataInputRefs>I</bpmn:dataInputRefs></bpmn:inputSet><bpmn:outputSet/></bpmn:ioSpecification>
  <bpmn:dataInputAssociation><bpmn:sourceRef>D</bpmn:sourceRef><bpmn:targetRef>I</bpmn:targetRef></bpmn:dataInputAssociation></bpmn:userTask>`,
source);

/** The catch Event `X` of `M` writing its Data Output (`output`) into the Property `P` (`target`). */
const catching = (output: string, target: string): string => through(`<bpmn:intermediateCatchEvent id="X">${output}
  <bpmn:dataOutputAssociation><bpmn:sourceRef>Out</bpmn:sourceRef><bpmn:targetRef>P</bpmn:targetRef></bpmn:dataOutputAssociation>
  <bpmn:outputSet><bpmn:dataOutputRefs>Out</bpmn:dataOutputRefs></bpmn:outputSet>
  <bpmn:messageEventDefinition messageRef="M"/></bpmn:intermediateCatchEvent>`, target);

/** The Service Task `X` looping over its Data Input `Is`, which the collection Data Object `D` fills, by the item `item`. */
const looping = (item: string): string => through(`<bpmn:serviceTask id="X" implementation="urn:bpmn-lean:effect:probe-v1"
  camunda:delegateExpression="\${bpmnLeanEffectHandler}">
  <bpmn:ioSpecification><bpmn:dataInput id="Is" itemSubjectRef="Orders" isCollection="true"/>
    <bpmn:inputSet><bpmn:dataInputRefs>Is</bpmn:dataInputRefs></bpmn:inputSet><bpmn:outputSet/></bpmn:ioSpecification>
  <bpmn:dataInputAssociation><bpmn:sourceRef>D</bpmn:sourceRef><bpmn:targetRef>Is</bpmn:targetRef></bpmn:dataInputAssociation>
  <bpmn:multiInstanceLoopCharacteristics><bpmn:loopDataInputRef>Is</bpmn:loopDataInputRef>
    <bpmn:inputDataItem id="Item" name="order" ${item}/></bpmn:multiInstanceLoopCharacteristics></bpmn:serviceTask>`,
`<bpmn:dataObject id="D" itemSubjectRef="Orders" isCollection="true"/>`);

const object = (attributes: string): string => `<bpmn:dataObject id="D" ${attributes}/>`;
const input = (attributes: string): string => `<bpmn:dataInput id="I" ${attributes}/>`;
const output = (attributes: string): string => `<bpmn:dataOutput id="Out" name="part" ${attributes}/>`;
const property = (attributes: string): string => `<bpmn:property id="P" ${attributes}/>`;

const cases: ReadonlyArray<readonly [description: string, refused: string, admitted: string, code: string]> = [
  ["a Data Object that is no collection, of a collection ItemDefinition",
    reading(object(`itemSubjectRef="Orders"`), input(`isCollection="true"`)),
    reading(object(`itemSubjectRef="Orders" isCollection="true"`), input(`isCollection="true"`)), "data.itemCollection"],
  ["a Data Input that is a collection, of a single ItemDefinition",
    reading(object(""), input(`itemSubjectRef="Order" isCollection="true"`)),
    reading(object(""), input(`itemSubjectRef="Order"`)), "data.itemCollection"],
  ["a Multi-Instance input data item that is a collection, of a single ItemDefinition",
    looping(`itemSubjectRef="Order" isCollection="true"`), looping(`itemSubjectRef="Order"`), "data.itemCollection"],
  ["a catch Event's Data Output that is a collection, of a single ItemDefinition",
    catching(output(`itemSubjectRef="Order" isCollection="true"`), property("")),
    catching(output(`itemSubjectRef="Order"`), property("")), "data.itemCollection"],
  ["a Data Input Association from an Order into an Invoice",
    reading(object(`itemSubjectRef="Order"`), input(`itemSubjectRef="Invoice"`)),
    reading(object(`itemSubjectRef="Order"`), input(`itemSubjectRef="Order"`)), "data.associationItem"],
  // §10.4.1: an ItemAwareElement "MAY be underspecified", so an untyped end is admitted.
  ["a Data Input Association from an Order into an Invoice, admitted into an untyped Data Input",
    reading(object(`itemSubjectRef="Order"`), input(`itemSubjectRef="Invoice"`)),
    reading(object(`itemSubjectRef="Order"`), input("")), "data.associationItem"],
  ["a catch Event's Data Output Association from an Order into an Invoice Property",
    catching(output(`itemSubjectRef="Order"`), property(`itemSubjectRef="Invoice"`)),
    catching(output(`itemSubjectRef="Order"`), property(`itemSubjectRef="Order"`)), "data.associationItem"],
];

async function admission(body: string, profile: string) {
  const bytes = definitions(body);
  const sha256 = createHash("sha256").update(bytes).digest("hex");
  return kernelAdmission(await readCaseSource({ relativePath: "inline.bpmn", bytes, sha256, overlay: null }, profile));
}

test("the profile catalog is read", () => assert.ok(profiles.length >= 3, profiles.join(", ")));

for (const [description, refused, admitted, code] of cases) {
  test(`${description} is refused as ${code} under every profile, and its control admitted`, async () => {
    for (const profile of profiles) {
      assert.deepEqual(await admission(refused, profile), { status: "rejected", refusal: code }, profile);
      assert.deepEqual(await admission(admitted, profile), { status: "accepted" }, profile);
    }
  });
}
