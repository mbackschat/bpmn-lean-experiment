/**
 * Source shapes the reader once refused and now carries for admission (A1.3): read from BPMN under every catalog
 * profile's own relations and refused at admission there, whatever the profile selects. Each refused form has a control
 * that differs from it only in the refused fact and is admitted under every profile, so the fact alone decides; a
 * condition's control is written once per evaluator, since no condition text is admitted by both. A Message throw's
 * control is admitted where a profile admits Message throws and refused elsewhere by that profile's own refusal of the
 * construct, never by the refused fact's code.
 */
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readdirSync } from "node:fs";
import { test } from "node:test";

import { kernelAdmission, readCaseSource } from "./kernel-program.ts";

const profiles = readdirSync(new URL("../../../profiles/", import.meta.url), { withFileTypes: true })
  .filter((entry) => entry.isDirectory()).map((entry) => entry.name);

type Form = Readonly<{ body: string; root?: string; after?: string }>;

/**
 * A document holding `root` at the Definitions level, `body` in its executable process and `after` behind it, where a
 * second Process stays outside root selection, which takes the first Process no Call names.
 */
const definitions = (body: string, root = "", after = ""): Uint8Array => new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance"
  xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="Definitions_Carried" targetNamespace="urn:bpmn-lean:test:carried">
${root}<bpmn:process id="Process_Carried" isExecutable="true">${body}</bpmn:process>${after}</bpmn:definitions>`);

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
/** A User Task `X` with the Data Input `In` and Data Output `Out`, filled and read by `associations` only. */
const specified = (associations: string): string => `<bpmn:dataObject id="One"/>` + through(`<bpmn:userTask id="X">
  <bpmn:ioSpecification><bpmn:dataInput id="In"/><bpmn:dataOutput id="Out"/><bpmn:inputSet><bpmn:dataInputRefs>In</bpmn:dataInputRefs></bpmn:inputSet>
  <bpmn:outputSet><bpmn:dataOutputRefs>Out</bpmn:dataOutputRefs></bpmn:outputSet></bpmn:ioSpecification>${associations}</bpmn:userTask>`);
const fillsIn = `<bpmn:dataInputAssociation id="DI"><bpmn:sourceRef>One</bpmn:sourceRef><bpmn:targetRef>In</bpmn:targetRef></bpmn:dataInputAssociation>`;
const readsOut = `<bpmn:dataOutputAssociation id="DO"><bpmn:sourceRef>Out</bpmn:sourceRef><bpmn:targetRef>One</bpmn:targetRef></bpmn:dataOutputAssociation>`;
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
/** A User Task `X` whose Data Input `In` is filled from the Data Object reference `Ref`, written `reference`. */
const referenced = (reference: string): string => `<bpmn:dataObject id="One"/>${reference}` + through(`<bpmn:userTask id="X">
  <bpmn:ioSpecification><bpmn:dataInput id="In" name="in"/><bpmn:inputSet><bpmn:dataInputRefs>In</bpmn:dataInputRefs></bpmn:inputSet><bpmn:outputSet/></bpmn:ioSpecification>
  <bpmn:dataInputAssociation id="DA"><bpmn:sourceRef>Ref</bpmn:sourceRef><bpmn:targetRef>In</bpmn:targetRef></bpmn:dataInputAssociation>
</bpmn:userTask>`);
/**
 * A Service Task `X` looping over its Data Input `Is`, which the collection Data Objects `sources` name fill, its loop
 * written with `attributes` and holding `behaviors`.
 */
const looping = (sources: readonly string[], attributes = "", behaviors = ""): string => `<bpmn:dataObject id="D" isCollection="true"/><bpmn:dataObject id="D2" isCollection="true"/>` + through(`<bpmn:serviceTask id="X"
  implementation="urn:bpmn-lean:effect:probe-v1" camunda:delegateExpression="\${bpmnLeanEffectHandler}">
  <bpmn:ioSpecification><bpmn:dataInput id="Is" isCollection="true"/>
    <bpmn:inputSet><bpmn:dataInputRefs>Is</bpmn:dataInputRefs></bpmn:inputSet><bpmn:outputSet/></bpmn:ioSpecification>
  <bpmn:dataInputAssociation>${sources.map((source) => `<bpmn:sourceRef>${source}</bpmn:sourceRef>`).join("")}<bpmn:targetRef>Is</bpmn:targetRef></bpmn:dataInputAssociation>
  <bpmn:multiInstanceLoopCharacteristics ${attributes}><bpmn:loopDataInputRef>Is</bpmn:loopDataInputRef>
    <bpmn:inputDataItem id="Item" name="order"/>${behaviors}</bpmn:multiInstanceLoopCharacteristics></bpmn:serviceTask>`);
/** A `complexBehaviorDefinition` throwing an Event without a definition when its condition holds. */
const complexBehavior = `<bpmn:complexBehaviorDefinition id="CB"><bpmn:condition xsi:type="bpmn:tFormalExpression">\${true}</bpmn:condition>
  <bpmn:event id="CE"/></bpmn:complexBehaviorDefinition>`;
const behaviorSignal = `<bpmn:signal id="Sig" name="done"/><bpmn:signalEventDefinition id="SD" signalRef="Sig"/>`;
/** `S -> X -> E`, `X` a Message throw with the attributes `attributes`, the extensions `extensions` and the definition `definition`. */
const sending = (definition: string, extensions = "", attributes = ""): Form => ({ body: through(`<bpmn:intermediateThrowEvent id="X" ${attributes}>${
  extensions === "" ? "" : `<bpmn:extensionElements>${extensions}</bpmn:extensionElements>`}${definition}</bpmn:intermediateThrowEvent>`) });
const unboundSend = sending(`<bpmn:messageEventDefinition/>`);
/** `S -> U -> E`, `U` a User Task with the compensation boundary `B`; `H` its handler and `A` the Association from `B` to `H`. */
const compensable = through(`<bpmn:userTask id="X"/>`) +
  `<bpmn:boundaryEvent id="B" attachedToRef="X"><bpmn:compensateEventDefinition/></bpmn:boundaryEvent>`;
const handler = `<bpmn:manualTask id="H" isForCompensation="true"/>`;
const association = `<bpmn:association id="A" sourceRef="B" targetRef="H"/>`;
/** The non-interrupting Timer Event Sub-Process `id`, `${id}S -> ${id}E`, with the attributes `marks`. */
const timedEventSubProcess = (id: string, marks = ""): string => `<bpmn:subProcess id="${id}" triggeredByEvent="true"${marks}>
  <bpmn:startEvent id="${id}S" isInterrupting="false">${timer}</bpmn:startEvent><bpmn:endEvent id="${id}E"/>
  <bpmn:sequenceFlow id="${id}f" sourceRef="${id}S" targetRef="${id}E"/></bpmn:subProcess>`;
/** A second executable Process `Q` holding `body`. */
const second = (body: string): string => `<bpmn:process id="Q" isExecutable="true"><bpmn:startEvent id="QS"/><bpmn:endEvent id="QE"/>
  <bpmn:sequenceFlow id="qf" sourceRef="QS" targetRef="QE"/>${body}</bpmn:process>`;

/** A case: its refused form, its control, the refusal code and, for a construct a profile refuses whole, that refusal. */
type Case = readonly [description: string, refused: Form, control: Form | readonly Form[], code: string, elsewhere?: string];

const cases: ReadonlyArray<Case> = [
  ["a Sequence Flow condition typed tExpression",
    { body: choice(`xsi:type="bpmn:tExpression">\${a}`) }, conditions, "expression.informal"],
  ["a Sequence Flow condition naming a camunda:resource",
    { body: choice(`xsi:type="bpmn:tFormalExpression" language="javascript" camunda:resource="r.js">`) }, conditions, "expression.resource"],
  ["a Data Association with two sources", { body: filled(["One", "Two"]) }, { body: filled(["One"]) }, "data.associationSources"],
  ["a Data Association with no source", { body: filled([]) }, { body: filled(["One"]) }, "data.associationSources"],
  ["a Data Input no Data Association fills", { body: specified(readsOut) }, { body: specified(fillsIn + readsOut) }, "data.ioUnassociated"],
  ["a Data Output no Data Association reads", { body: specified(fillsIn) }, { body: specified(fillsIn + readsOut) }, "data.ioUnassociated"],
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
  ["a Data Association reading a Data Object reference that references no Data Object",
    { body: referenced(`<bpmn:dataObjectReference id="Ref"/>`) }, { body: referenced(`<bpmn:dataObjectReference id="Ref" dataObjectRef="One"/>`) },
    "data.objectReferenceUnbound"],
  ["a Data Association reading a Data Store reference that references no Data Store",
    { body: referenced(`<bpmn:dataStoreReference id="Ref"/>`) }, { body: referenced(`<bpmn:dataObjectReference id="Ref" dataObjectRef="One"/>`) },
    "data.store"],
  ["a Data Association reading a Data Store reference to a Data Store",
    { body: referenced(`<bpmn:dataStoreReference id="Ref" dataStoreRef="Db"/>`), root: `<bpmn:dataStore id="Db"/>` },
    { body: referenced(`<bpmn:dataObjectReference id="Ref" dataObjectRef="One"/>`), root: `<bpmn:dataStore id="Db"/>` }, "data.store"],
  ["a Data Association reading a Data Store", { body: referenced(""), root: `<bpmn:dataStore id="Ref"/>` },
    { body: referenced(`<bpmn:dataObjectReference id="Ref" dataObjectRef="One"/>`) }, "data.store"],
  ["a Multi-Instance loop throwing an Event for each completing instance", { body: looping(["D"], `behavior="None"`) },
    { body: looping(["D"]) }, "multiInstance.behavior"],
  ["a Multi-Instance loop throwing an Event for its first completing instance",
    { body: looping(["D"], `behavior="One" oneBehaviorEventRef="SD"`), root: behaviorSignal }, { body: looping(["D"]), root: behaviorSignal },
    "multiInstance.behavior"],
  ["a Multi-Instance loop whose complex behavior throws an Event", { body: looping(["D"], `behavior="Complex"`, complexBehavior) },
    { body: looping(["D"]) }, "multiInstance.behavior"],
  ["a Multi-Instance loop of behavior All naming the Event behavior None throws",
    { body: looping(["D"], `noneBehaviorEventRef="SD"`), root: behaviorSignal }, { body: looping(["D"]), root: behaviorSignal },
    "multiInstance.behaviorEvent"],
  ["a Multi-Instance loop of behavior All with a complex behavior definition", { body: looping(["D"], "", complexBehavior) },
    { body: looping(["D"]) }, "multiInstance.complexBehavior"],
  ["a loop's collection association with two sources", { body: looping(["D", "D2"]) }, { body: looping(["D"]) }, "data.associationSources"],
  ["a loop's collection association with no source", { body: looping([]) }, { body: looping(["D"]) }, "data.associationSources"],
  ["a Call copying all variables local", calling(`<camunda:in variables="all" local="true"/>`), calling(""), "mapping.local"],
  ["a Call copying all variables out local", calling(`<camunda:out variables="all" local="true"/>`), calling(""), "mapping.local"],
  ["a Call copying all variables", calling(`<camunda:in variables="all"/>`), calling(""), "work.call.propagateAll"],
  ["a Message throw naming a Java class", sending(`<bpmn:messageEventDefinition camunda:class="org.example.Sender"/>`), unboundSend,
    "throw.message.implementation", "throw.message.unbound"],
  ["a Message throw writing a result variable", sending(`<bpmn:messageEventDefinition camunda:resultVariable="r"/>`), unboundSend,
    "throw.message.resultVariable", "throw.message.unbound"],
  ["a Message throw with CIB input parameters",
    sending(`<bpmn:messageEventDefinition/>`, `<camunda:inputOutput><camunda:inputParameter name="a">1</camunda:inputParameter></camunda:inputOutput>`),
    unboundSend, "throw.message.ioMapping", "throw.message.unbound"],
  ["a Message throw with an asynchronous continuation", sending(`<bpmn:messageEventDefinition/>`, "", `camunda:asyncBefore="true"`),
    unboundSend, "throw.message.asynchronous", "throw.message.unbound"],
  ["a Message throw with an execution listener, which is its Event's",
    sending(`<bpmn:messageEventDefinition/>`, `<camunda:executionListener event="start" delegateExpression="\${audit}"/>`), unboundSend,
    "listener.execution.profile", "throw.message.unbound"],
  ["a Sequence Flow's take listener", { body: `<bpmn:startEvent id="S"/><bpmn:endEvent id="E"/>
      <bpmn:sequenceFlow id="f" sourceRef="S" targetRef="E"><bpmn:extensionElements><camunda:executionListener class="org.example.Take"/></bpmn:extensionElements></bpmn:sequenceFlow>` },
    { body: `<bpmn:startEvent id="S"/><bpmn:endEvent id="E"/><bpmn:sequenceFlow id="f" sourceRef="S" targetRef="E"/>` }, "listener.execution.profile"],
  ["a compensation Association to a handler in another Process",
    { body: compensable + association, after: second(handler) }, { body: compensable + handler + association, after: second("") },
    "compensation.associationScope"],
  ["a compensation Association declared in another Process than its boundary and handler",
    { body: compensable + handler, after: second(association) }, { body: compensable + handler + association, after: second("") },
    "compensation.associationScope"],
  ["a compensation Association declared in a Sub-Process holding neither its boundary nor its handler",
    { body: compensable + handler + `<bpmn:subProcess id="Y"><bpmn:startEvent id="YS"/><bpmn:endEvent id="YE"/>
      <bpmn:sequenceFlow id="yf" sourceRef="YS" targetRef="YE"/>${association}</bpmn:subProcess>` },
    { body: compensable + handler + association }, "compensation.associationScope"],
  // BPMN 2.0.2 §10.7.1 and §13.5.5 make an Event Sub-Process a handler only by its Compensation start; the control keeps
  // the Timer Event Sub-Process unnamed beside an Association to a marked Task.
  ["a compensation Association to a Timer Event Sub-Process",
    { body: compensable + timedEventSubProcess("H") + association },
    { body: compensable + handler + timedEventSubProcess("Z") + association }, "compensation.handlerEventSubProcessStart"],
  ["a compensation Association to a Timer Event Sub-Process marked isForCompensation",
    { body: compensable + timedEventSubProcess("H", ` isForCompensation="true"`) + association },
    { body: compensable + handler + timedEventSubProcess("Z") + association },
    "compensation.handlerEventSubProcessStart"],
];

async function admission(form: Form, profile: string) {
  const bytes = definitions(form.body, form.root, form.after);
  const sha256 = createHash("sha256").update(bytes).digest("hex");
  return kernelAdmission(await readCaseSource({ relativePath: "inline.bpmn", bytes, sha256, overlay: null }, profile));
}

test("the profile catalog is read", () => assert.ok(profiles.length >= 3, profiles.join(", ")));

for (const [description, refused, control, code, elsewhere] of cases) {
  test(`${description} is read and refused as ${code} under every profile, and its control is admitted`, async () => {
    let admittedSomewhere = false;
    for (const profile of profiles) {
      assert.deepEqual(await admission(refused, profile), { status: "rejected", refusal: code }, profile);
      const results = await Promise.all((Array.isArray(control) ? control : [control]).map((form: Form) => admission(form, profile)));
      const admitted = results.some((result) => result.status === "accepted");
      admittedSomewhere ||= admitted;
      assert.ok(admitted || (elsewhere !== undefined && results.every((result) => JSON.stringify(result) ===
        JSON.stringify({ status: "rejected", refusal: elsewhere }))), `${profile} control: ${JSON.stringify(results)}`);
    }
    assert.ok(admittedSomewhere, "the control is admitted under some profile");
  });
}

test("a Message throw whose asyncBefore is false has no continuation and is admitted as one without the attribute", async () => {
  for (const profile of profiles) {
    assert.deepEqual(await admission(sending(`<bpmn:messageEventDefinition/>`, "", `camunda:asyncBefore="false"`), profile),
      await admission(unboundSend, profile), profile);
  }
});
