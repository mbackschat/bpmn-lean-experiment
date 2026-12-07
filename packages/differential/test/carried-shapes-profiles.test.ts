/**
 * Source shapes the reader once refused and now carries for admission (A1.3): read from BPMN under every catalog
 * profile's own relations and refused at admission there, whatever the profile selects. Each refused form has a control
 * that differs from it only in the refused fact and is admitted under every profile, so the fact alone decides; a
 * condition's control is written once per evaluator, since no condition text is admitted by both.
 */
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readdirSync } from "node:fs";
import { test } from "node:test";

import { kernelAdmission, readCaseSource } from "./kernel-program.ts";

const profiles = readdirSync(new URL("../../../profiles/", import.meta.url), { withFileTypes: true })
  .filter((entry) => entry.isDirectory()).map((entry) => entry.name);

type Form = Readonly<{ body: string; root?: string }>;

/** A document holding `root` at the Definitions level and `body` in its executable process. */
const definitions = (body: string, root = ""): Uint8Array => new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance"
  xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="Definitions_Carried" targetNamespace="urn:bpmn-lean:test:carried">
${root}<bpmn:process id="Process_Carried" isExecutable="true">${body}</bpmn:process></bpmn:definitions>`);

/** `S -> X -> E`, `X` being `node`. */
const through = (node: string, start = `<bpmn:startEvent id="S"/>`): string => `${start}${node}<bpmn:endEvent id="E"/>
  <bpmn:sequenceFlow id="f1" sourceRef="S" targetRef="X"/><bpmn:sequenceFlow id="f2" sourceRef="X" targetRef="E"/>`;
/** `S -> E`, with `end` the End Event's definitions. */
const ending = (end: string): string => `<bpmn:startEvent id="S"/><bpmn:endEvent id="E">${end}</bpmn:endEvent>
  <bpmn:sequenceFlow id="f1" sourceRef="S" targetRef="E"/>`;
/** `S -> G`, the Exclusive Gateway `G` leading to `A` when `condition` holds and to `B` by default. */
const choice = (condition: string): string => `<bpmn:startEvent id="S"/>
  <bpmn:exclusiveGateway id="G" default="fb"/><bpmn:endEvent id="A"/><bpmn:endEvent id="B"/>
  <bpmn:sequenceFlow id="f1" sourceRef="S" targetRef="G"/>
  <bpmn:sequenceFlow id="fa" sourceRef="G" targetRef="A"><bpmn:conditionExpression ${condition}</bpmn:conditionExpression></bpmn:sequenceFlow>
  <bpmn:sequenceFlow id="fb" sourceRef="G" targetRef="B"/>`;
/** A User Task `X` whose Data Input `In` is filled from the Data Objects `sources` name. */
const filled = (sources: readonly string[]): string => `<bpmn:dataObject id="One"/><bpmn:dataObject id="Two"/>` + through(`<bpmn:userTask id="X">
  <bpmn:ioSpecification><bpmn:dataInput id="In" name="in"/><bpmn:inputSet><bpmn:dataInputRefs>In</bpmn:dataInputRefs></bpmn:inputSet><bpmn:outputSet/></bpmn:ioSpecification>
  <bpmn:dataInputAssociation id="DA">${sources.map((source) => `<bpmn:sourceRef>${source}</bpmn:sourceRef>`).join("")}<bpmn:targetRef>In</bpmn:targetRef></bpmn:dataInputAssociation>
</bpmn:userTask>`);
/** A Call `X` of the second process `Called`, with `copies` its Camunda variable copies. */
const calling = (copies: string): Readonly<{ body: string; root: string }> => ({
  body: through(`<bpmn:callActivity id="X" calledElement="Called"><bpmn:extensionElements>${copies}</bpmn:extensionElements></bpmn:callActivity>`),
  root: `<bpmn:process id="Called" isExecutable="true"><bpmn:startEvent id="CS"/><bpmn:endEvent id="CE"/>
    <bpmn:sequenceFlow id="cf" sourceRef="CS" targetRef="CE"/></bpmn:process>`,
});
const cycle = (text: string): string => `<camunda:failedJobRetryTimeCycle>${text}</camunda:failedJobRetryTimeCycle>`;
const timer = `<bpmn:timerEventDefinition id="T"><bpmn:timeDuration>PT1S</bpmn:timeDuration></bpmn:timerEventDefinition>`;
/** The condition `a`, in JUEL and in Simple Boolean, so each profile's own evaluator admits one. */
const conditions: readonly Form[] = [
  { body: choice(`xsi:type="bpmn:tFormalExpression">\${a}`) },
  { body: choice(`xsi:type="bpmn:tFormalExpression" language="urn:bpmn-lean:expression:simple-boolean:v1">isPresent(a)`) },
];
const loop = (attributes: string): string => through(`<bpmn:userTask id="X">${attributes}</bpmn:userTask>`);

const cases: ReadonlyArray<readonly [description: string, refused: Form, control: Form | readonly Form[], code: string]> = [
  ["a Sequence Flow condition typed tExpression",
    { body: choice(`xsi:type="bpmn:tExpression">\${a}`) }, conditions, "expression.informal"],
  ["a Sequence Flow condition naming a camunda:resource",
    { body: choice(`xsi:type="bpmn:tFormalExpression" language="javascript" camunda:resource="r.js">`) }, conditions, "expression.resource"],
  ["a Data Association with two sources", { body: filled(["One", "Two"]) }, { body: filled(["One"]) }, "data.associationSources"],
  ["a Data Association with no source", { body: filled([]) }, { body: filled(["One"]) }, "data.associationSources"],
  ["a Call input copied local", calling(`<camunda:in source="a" target="b" local="true"/>`), calling(`<camunda:in source="a" target="b"/>`), "mapping.local"],
  ["a Call output copied local", calling(`<camunda:out source="a" target="b" local="true"/>`), calling(`<camunda:out source="a" target="b"/>`), "mapping.local"],
  ["an Activity with two retry cycles",
    { body: through(`<bpmn:userTask id="X"><bpmn:extensionElements>${cycle("R3/PT1M")}${cycle("R2/PT1M")}</bpmn:extensionElements></bpmn:userTask>`) },
    { body: through(`<bpmn:userTask id="X"/>`) }, "job.retryCycleRepeated"],
  ["a catching Timer with two retry cycles",
    { body: through(`<bpmn:intermediateCatchEvent id="X"><bpmn:extensionElements>${cycle("R3/PT1M")}${cycle("R2/PT1M")}</bpmn:extensionElements>${timer}</bpmn:intermediateCatchEvent>`) },
    { body: through(`<bpmn:intermediateCatchEvent id="X">${timer}</bpmn:intermediateCatchEvent>`) }, "job.retryCycleRepeated"],
  ["a Parallel Multiple catch without a definition",
    { body: through(`<bpmn:intermediateCatchEvent id="X" parallelMultiple="true"/>`) },
    { body: through(`<bpmn:intermediateCatchEvent id="X">${timer}</bpmn:intermediateCatchEvent>`) }, "event.parallelMultiple.withoutDefinition"],
  ["a Parallel Multiple None start",
    { body: through(`<bpmn:userTask id="X"/>`, `<bpmn:startEvent id="S" parallelMultiple="true"/>`) },
    { body: through(`<bpmn:userTask id="X"/>`) }, "event.parallelMultiple.withoutDefinition"],
  ["a catch naming a root-level Timer definition",
    { body: through(`<bpmn:intermediateCatchEvent id="X"><bpmn:eventDefinitionRef>T</bpmn:eventDefinitionRef></bpmn:intermediateCatchEvent>`), root: timer },
    { body: through(`<bpmn:intermediateCatchEvent id="X">${timer}</bpmn:intermediateCatchEvent>`) }, "event.definitionRef"],
  ["an End Event naming a root-level Error definition",
    { body: ending(`<bpmn:eventDefinitionRef>ED</bpmn:eventDefinitionRef>`), root: `<bpmn:error id="Err" errorCode="e"/><bpmn:errorEventDefinition id="ED" errorRef="Err"/>` },
    { body: ending(`<bpmn:errorEventDefinition errorRef="Err"/>`), root: `<bpmn:error id="Err" errorCode="e"/>` }, "event.definitionRef"],
  ["a Standard Loop", { body: loop(`<bpmn:standardLoopCharacteristics testBefore="true" loopMaximum="3"/>`) }, { body: loop("") }, "activity.standardLoop"],
  ["an Error End whose Error has no code",
    { body: ending(`<bpmn:errorEventDefinition errorRef="Err"/>`), root: `<bpmn:error id="Err" name="E"/>` },
    { body: ending(`<bpmn:errorEventDefinition errorRef="Err"/>`), root: `<bpmn:error id="Err" name="E" errorCode="e"/>` }, "throw.error.withoutCode"],
  ["an Error End naming no Error", { body: ending(`<bpmn:errorEventDefinition/>`) },
    { body: ending(`<bpmn:errorEventDefinition errorRef="Err"/>`), root: `<bpmn:error id="Err" errorCode="e"/>` }, "throw.error.withoutCode"],
  ["an Escalation End whose Escalation has no code",
    { body: ending(`<bpmn:escalationEventDefinition escalationRef="Esc"/>`), root: `<bpmn:escalation id="Esc" name="E"/>` },
    { body: ending(`<bpmn:escalationEventDefinition escalationRef="Esc"/>`), root: `<bpmn:escalation id="Esc" name="E" escalationCode="e"/>` },
    "throw.escalation.withoutCode"],
  ["a candidate group list with a leading comma", { body: through(`<bpmn:userTask id="X" camunda:candidateGroups=",leads"/>`) },
    { body: through(`<bpmn:userTask id="X" camunda:candidateGroups="leads"/>`) }, "work.user.emptyCandidate"],
  ["a candidate user list with an empty entry", { body: through(`<bpmn:userTask id="X" camunda:candidateUsers="a, ,b"/>`) },
    { body: through(`<bpmn:userTask id="X" camunda:candidateUsers="a,b"/>`) }, "work.user.emptyCandidate"],
  ["a Signal catch without a signalRef", { body: through(`<bpmn:intermediateCatchEvent id="X"><bpmn:signalEventDefinition/></bpmn:intermediateCatchEvent>`) },
    { body: through(`<bpmn:intermediateCatchEvent id="X"><bpmn:signalEventDefinition signalRef="Sig"/></bpmn:intermediateCatchEvent>`),
      root: `<bpmn:signal id="Sig" name="go"/>` }, "signal.unspecified"],
];

async function admission(form: Form, profile: string) {
  const bytes = definitions(form.body, form.root);
  const sha256 = createHash("sha256").update(bytes).digest("hex");
  return kernelAdmission(await readCaseSource({ relativePath: "inline.bpmn", bytes, sha256, overlay: null }, profile));
}

test("the profile catalog is read", () => assert.ok(profiles.length >= 3, profiles.join(", ")));

for (const [description, refused, control, code] of cases) {
  test(`${description} is read and refused as ${code} under every profile, and its control is admitted`, async () => {
    for (const profile of profiles) {
      assert.deepEqual(await admission(refused, profile), { status: "rejected", refusal: code }, profile);
      const admitted = await Promise.all((Array.isArray(control) ? control : [control]).map((form: Form) => admission(form, profile)));
      assert.ok(admitted.some((result) => result.status === "accepted"), `${profile} control: ${JSON.stringify(admitted)}`);
    }
  });
}
