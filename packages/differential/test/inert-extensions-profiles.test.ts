/**
 * AD1's inert tier as the shipped profiles select it (CIB-AGR-0034 to CIB-AGR-0038): `historyTimeToLive`,
 * `isStartableInTasklist` and the Camunda Modeler's `executionPlatform` and its version anywhere, and
 * `camunda:properties` and every other Camunda attribute on the element types CIB never reads it on, are admitted under
 * every catalog profile. On an element type its entry's `readOn` lists, the same name keeps `extension.retained`; each
 * refused form has a control that differs from it only in that name and is admitted under every profile.
 */
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync, readdirSync } from "node:fs";
import { test } from "node:test";

import { kernelAdmission, readCaseSource } from "./kernel-program.ts";

const profiles = readdirSync(new URL("../../../profiles/", import.meta.url), { withFileTypes: true })
  .filter((entry) => entry.isDirectory()).map((entry) => entry.name);
const relations = (profile: string): readonly string[] => (JSON.parse(readFileSync(
  new URL(`../../../profiles/${profile}/profile.json`, import.meta.url), "utf8")) as { bpmn: { relationships: string[] } }).bpmn.relationships;

type Form = Readonly<{ definitions?: string; process?: string; body: string }>;

const document = (form: Form): Uint8Array => new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn"
  xmlns:activiti="http://activiti.org/bpmn" xmlns:modeler="http://camunda.org/schema/modeler/1.0" id="Definitions_Inert"
  targetNamespace="urn:bpmn-lean:test:inert" ${form.definitions ?? ""}>
<bpmn:process id="Process_Inert" isExecutable="true" ${form.process ?? ""}>${form.body}</bpmn:process></bpmn:definitions>`);

const properties = `<bpmn:extensionElements><camunda:properties><camunda:property name="kpi" value="1"/></camunda:properties></bpmn:extensionElements>`;
/** `S -> X -> E`, `X` being `node`. */
const through = (node: string): string => `<bpmn:startEvent id="S"/>${node}<bpmn:endEvent id="E"/>
  <bpmn:sequenceFlow id="f1" sourceRef="S" targetRef="X"/><bpmn:sequenceFlow id="f2" sourceRef="X" targetRef="E"/>`;
const userTask = (extensions = ""): string => through(`<bpmn:userTask id="X">${extensions}</bpmn:userTask>`);
/** A Service Task bound to the probe effect, which every profile admits. */
const serviceTask = (extensions = ""): string => through(`<bpmn:serviceTask id="X" implementation="urn:bpmn-lean:effect:probe-v1"
  camunda:delegateExpression="\${bpmnLeanEffectHandler}">${extensions}</bpmn:serviceTask>`);
const subProcess = (attributes = ""): string => through(`<bpmn:subProcess id="X" ${attributes}><bpmn:startEvent id="XS"/><bpmn:endEvent id="XE"/>
  <bpmn:sequenceFlow id="xf" sourceRef="XS" targetRef="XE"/></bpmn:subProcess>`);

/** A Call Activity of a callee without wait states, `S -> X -> E`. */
const callActivity = (attributes = ""): string => `${through(`<bpmn:callActivity id="X" calledElement="Process_Callee" ${attributes}/>`)}
  </bpmn:process><bpmn:process id="Process_Callee" isExecutable="true"><bpmn:startEvent id="CS"/><bpmn:endEvent id="CE"/>
  <bpmn:sequenceFlow id="cf" sourceRef="CS" targetRef="CE"/>`;

/** Every selected item on the element types it is inert on: the Definitions, the Process, a start, a User Task, a gateway and a flow. */
const everyItem: Form = {
  definitions: `modeler:executionPlatform="Camunda Platform" modeler:executionPlatformVersion="7.21.0"`,
  process: `camunda:historyTimeToLive="P180D" camunda:isStartableInTasklist="false"`,
  body: `${properties}<bpmn:startEvent id="S">${properties}</bpmn:startEvent><bpmn:userTask id="X">${properties}</bpmn:userTask>
  <bpmn:parallelGateway id="G">${properties}</bpmn:parallelGateway><bpmn:endEvent id="E"/><bpmn:endEvent id="E2"/>
  <bpmn:sequenceFlow id="f1" sourceRef="S" targetRef="X">${properties}</bpmn:sequenceFlow>
  <bpmn:sequenceFlow id="f2" sourceRef="X" targetRef="G"/><bpmn:sequenceFlow id="f3" sourceRef="G" targetRef="E"/>
  <bpmn:sequenceFlow id="f4" sourceRef="G" targetRef="E2"/>`,
};

async function admission(form: Form, profile: string) {
  const bytes = document(form);
  const sha256 = createHash("sha256").update(bytes).digest("hex");
  return kernelAdmission(await readCaseSource({ relativePath: "inline.bpmn", bytes, sha256, overlay: null }, profile));
}

test("the profile catalog is read", () => assert.ok(profiles.length >= 3, profiles.join(", ")));

test("every selected inert item on the element types it is inert on is admitted under every profile", async () => {
  for (const profile of profiles) assert.deepEqual(await admission(everyItem, profile), { status: "accepted" }, profile);
});

/** A name outside the element types its entry lists, beside a control without it. */
const misplaced: ReadonlyArray<readonly [description: string, refused: Form, control: Form]> = [
  ["a None throw's camunda:properties, which CIB ignores but the table cannot tell from a Message throw's",
    { body: through(`<bpmn:intermediateThrowEvent id="X">${properties}</bpmn:intermediateThrowEvent>`) },
    { body: through(`<bpmn:intermediateThrowEvent id="X"/>`) }],
  ["a Process's candidateStarterUsers, which CIB authorizes its starters by",
    { process: `camunda:candidateStarterUsers="alice"`, body: userTask() }, { body: userTask() }],
  ["a historyTimeToLive written as an extension element",
    { body: userTask(`<bpmn:extensionElements><camunda:historyTimeToLive>P180D</camunda:historyTimeToLive></bpmn:extensionElements>`) },
    { body: userTask() }],
];

for (const [description, refused, control] of misplaced) {
  test(`${description} stays refused as extension.retained under every profile, and its control is admitted`, async () => {
    for (const profile of profiles) {
      assert.deepEqual(await admission(refused, profile), { status: "rejected", refusal: "extension.retained" }, profile);
      assert.deepEqual(await admission(control, profile), { status: "accepted" }, profile);
    }
  });
}

test("a Process's taskPriority, CIB's default priority of its external tasks, is carried and refused as work.taskPriority under every profile", async () => {
  // CIB-LIM-0173: the reader carries it in the program's priorities, so it is no longer retained for the inert table.
  for (const profile of profiles) {
    assert.deepEqual(await admission({ process: `camunda:taskPriority="5"`, body: userTask() }, profile), { status: "rejected", refusal: "work.taskPriority" }, profile);
  }
});

/** A misplaced item on an element type CIB never reads it on, inert there under every profile. */
const misplacedInert: ReadonlyArray<readonly [description: string, form: Form]> = [
  ["a Sub-Process's historyTimeToLive, a value CIB would refuse on a Process", { body: subProcess(`camunda:historyTimeToLive="P-1D"`) }],
  ["the Definitions' historyTimeToLive", { definitions: `camunda:historyTimeToLive="P-1D"`, body: userTask() }],
  ["a User Task's camunda:expression", { body: through(`<bpmn:userTask id="X" camunda:expression="\${true}"/>`) }],
  ["a Call Activity's camunda:expression", { body: callActivity(`camunda:expression="\${true}"`) }],
  ["a None throw's camunda:class, which CIB reads on a Message throw's Event Definition only",
    { body: through(`<bpmn:intermediateThrowEvent id="X" camunda:class="org.example.Never"/>`) }],
  ["a Process's executionPlatform, which the Modeler writes on the Definitions",
    { process: `modeler:executionPlatform="Camunda Platform"`, body: userTask() }],
  ["a Sequence Flow's asyncBefore, which CIB reads on a flow node", { body: through(`<bpmn:userTask id="X"/>`).replace(
    `<bpmn:sequenceFlow id="f1"`, `<bpmn:sequenceFlow camunda:asyncBefore="true" id="f1"`) }],
  ["a Sub-Process's isStartableInTasklist", { body: subProcess(`camunda:isStartableInTasklist="false"`) }],
  ["a Call Activity's camunda:variables, which CIB reads on a camunda:in mapping only", { body: callActivity(`camunda:variables="all"`) }],
  ["a Manual Task's camunda:assignee", { body: through(`<bpmn:manualTask id="X" camunda:assignee="alice"/>`) }],
  ["a User Task's external-task attributes", { body: through(`<bpmn:userTask id="X" camunda:type="external" camunda:topic="t"
    camunda:taskPriority="5" camunda:resultVariable="r" camunda:resultVariableName="r" camunda:delegateExpression="\${d}"/>`) }],
];

for (const [description, form] of misplacedInert) {
  test(`${description} is inert under every profile`, async () => {
    for (const profile of profiles) assert.deepEqual(await admission(form, profile), { status: "accepted" }, profile);
  });
}

test("a Service Task's camunda:properties beside a delegate expression are carried, not retained, under every profile", async () => {
  for (const profile of profiles) assert.deepEqual(await admission({ body: serviceTask(properties) }, profile), { status: "accepted" }, profile);
});

test("an Activiti historyTimeToLive is inert where the profile reads it as Camunda's and foreign elsewhere", async () => {
  for (const profile of profiles) {
    const expected = relations(profile).includes("CIB-EXT-0051") ? { status: "accepted" } : { status: "rejected", refusal: "extension.retained" };
    assert.deepEqual(await admission({ process: `activiti:historyTimeToLive="P180D"`, body: userTask() }, profile), expected, profile);
  }
});

test("an empty historyTimeToLive is inert under BPMN validity and refused where CIB's deployment errors are selected", async () => {
  for (const profile of profiles) {
    const expected = relations(profile).includes("CIB-LIM-0075")
      ? { status: "rejected", refusal: "deployment.historyTimeToLive" } : { status: "accepted" };
    assert.deepEqual(await admission({ process: `camunda:historyTimeToLive=""`, body: userTask() }, profile), expected, profile);
  }
});
