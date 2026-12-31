/**
 * The notices for a loop's output collection, which CIB never fills (CIB-LIM-0001): one names the loop's Activity and the
 * list, then one each step of the same process that names the list, as far as the definition shows it. The program and
 * its admission stay as they are.
 */
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFile } from "node:fs/promises";
import { test } from "node:test";

import { kernelProfileOptions, readKernelProgram } from "@bpmn-lean/bpmn-source";
import type { KernelRead } from "@bpmn-lean/bpmn-source";

type Accepted = Extract<KernelRead, { kind: "read" }>;

const loop = (more = "", list = "Out"): string => `<bpmn:multiInstanceLoopCharacteristics><bpmn:loopCardinality>2</bpmn:loopCardinality>
<bpmn:loopDataOutputRef>${list}</bpmn:loopDataOutputRef><bpmn:outputDataItem id="Item"/>${more}</bpmn:multiInstanceLoopCharacteristics>`;
const io = `<bpmn:ioSpecification id="IO"><bpmn:dataOutput id="Out"/><bpmn:dataOutput id="One"/><bpmn:inputSet id="IS"/>
<bpmn:outputSet id="OS"><bpmn:dataOutputRefs>Out</bpmn:dataOutputRefs><bpmn:dataOutputRefs>One</bpmn:dataOutputRefs></bpmn:outputSet></bpmn:ioSpecification>
<bpmn:dataOutputAssociation id="A1"><bpmn:sourceRef>Out</bpmn:sourceRef><bpmn:targetRef>R</bpmn:targetRef></bpmn:dataOutputAssociation>
<bpmn:dataOutputAssociation id="A2"><bpmn:sourceRef>One</bpmn:sourceRef><bpmn:targetRef>Item</bpmn:targetRef></bpmn:dataOutputAssociation>`;
const review = (more = ""): string => `<bpmn:userTask id="Review">${io}${loop(more)}</bpmn:userTask>`;
const parameter = (value: string): string =>
  `<bpmn:extensionElements><camunda:inputOutput><camunda:inputParameter name="p">${value}</camunda:inputParameter></camunda:inputOutput></bpmn:extensionElements>`;

const model = (body: string, roots = ""): string => `<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn"
  xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance" id="D" targetNamespace="urn:t">
<bpmn:process id="P" isExecutable="true"><bpmn:dataObject id="Results" isCollection="true"/>
<bpmn:dataObjectReference id="R" dataObjectRef="Results"/>${body}</bpmn:process>${roots}</bpmn:definitions>`;

/** The relations of the whole CIB profile, for the forms that `CIB-LIM-0001` alone does not read. */
const { bpmn: { relationships: relations } } = JSON.parse(await readFile(new URL("../../../profiles/cibseven-2.2.0/profile.json", import.meta.url), "utf8")) as
  Readonly<{ bpmn: Readonly<{ relationships: readonly string[] }> }>;

async function noticesOf(xml: string, selected: readonly string[] = ["CIB-LIM-0001"], dmn?: string): Promise<Accepted["notices"]> {
  const file = dmn === undefined ? null : new TextEncoder().encode(dmn);
  const result = await readKernelProgram({
    bytes: new TextEncoder().encode(xml), overlay: null, profile: "output-collection", limits: { maxBytes: 1 << 20, parserDeadlineMs: 2_000 },
    decisions: file === null ? [] : [{ name: "a.dmn", bytes: file, sha256: createHash("sha256").update(file).digest("hex") }],
  }, kernelProfileOptions(selected));
  assert.equal(result.kind, "read", JSON.stringify(result));
  return (result as Accepted).notices;
}

const ignored = { code: "reader.outputCollectionIgnored", element: "Review", detail: "Results" };
const named = (element: string) => ({ code: "reader.ignoredCollectionNamed", element, detail: "Results" });

test("a loop's output collection is one notice where the profile fills none, and no notice where it does", async () => {
  assert.deepEqual(await noticesOf(model(review())), [ignored]);
  assert.deepEqual(await noticesOf(model(review()), []), []);
  const without = `<bpmn:userTask id="Review"><bpmn:multiInstanceLoopCharacteristics><bpmn:loopCardinality>2</bpmn:loopCardinality></bpmn:multiInstanceLoopCharacteristics></bpmn:userTask>`;
  assert.deepEqual(await noticesOf(model(without)), []);
});

test("each step that names the list is told once, wherever the definition shows it", async () => {
  const flow = (condition: string): string => `<bpmn:exclusiveGateway id="G"/><bpmn:sequenceFlow id="F" sourceRef="G" targetRef="U">
<bpmn:conditionExpression xsi:type="bpmn:tFormalExpression">${condition}</bpmn:conditionExpression></bpmn:sequenceFlow><bpmn:userTask id="U"/>`;
  const steps: ReadonlyArray<readonly [step: string, body: string]> = [
    ["U", `<bpmn:userTask id="U">${parameter("${Results.size() > 1 and Results != null}")}</bpmn:userTask>`],
    ["U", `<bpmn:userTask id="U"><bpmn:ioSpecification id="IO2"><bpmn:dataInput id="In"/><bpmn:inputSet id="IS2"><bpmn:dataInputRefs>In</bpmn:dataInputRefs></bpmn:inputSet><bpmn:outputSet id="OS2"/></bpmn:ioSpecification>
<bpmn:dataInputAssociation id="A3"><bpmn:sourceRef>R</bpmn:sourceRef><bpmn:targetRef>In</bpmn:targetRef></bpmn:dataInputAssociation></bpmn:userTask>`],
    ["U", `<bpmn:userTask id="U"><bpmn:multiInstanceLoopCharacteristics camunda:collection="Results"/></bpmn:userTask>`],
    ["S", `<bpmn:scriptTask id="S" scriptFormat="javascript"><bpmn:script>execution.setVariable("count", Results.size())</bpmn:script></bpmn:scriptTask>`],
    ["G", flow("${Results.size() > 1}")],
    ["C", `<bpmn:callActivity id="C" calledElement="Q"><bpmn:extensionElements><camunda:in source="Results" target="t"/></bpmn:extensionElements></bpmn:callActivity>`],
  ];
  for (const [step, body] of steps) assert.deepEqual(await noticesOf(model(review() + body)), [ignored, named(step)], body);
  assert.deepEqual(await noticesOf(model(review("<bpmn:completionCondition xsi:type=\"bpmn:tFormalExpression\">${Results.size() == 2}</bpmn:completionCondition>"))),
    [ignored, named("Review")]);
});

test("an expression that the program holds as a text names the list too, wherever one can stand", async () => {
  const sum = "${bean.sum(Results)}";
  const field = `<bpmn:extensionElements><camunda:field name="f" expression="${sum}"/></bpmn:extensionElements>`;
  const listener = (inner: string): string => `<bpmn:extensionElements>${inner}</bpmn:extensionElements>`;
  const steps: ReadonlyArray<readonly [step: string, body: string]> = [
    ["S", `<bpmn:serviceTask id="S" camunda:expression="${sum}"/>`],
    ["S", `<bpmn:serviceTask id="S" camunda:expression="\${Results.size()}"/>`],
    ["S", `<bpmn:serviceTask id="S" camunda:expression="\${bean.sum(Results, ü)}"/>`],
    ["S", `<bpmn:serviceTask id="S" camunda:delegateExpression="${sum}"/>`],
    ["S", `<bpmn:serviceTask id="S" camunda:class="a.B">${field}</bpmn:serviceTask>`],
    ["S", `<bpmn:sendTask id="S" camunda:expression="${sum}"/>`],
    ["S", `<bpmn:businessRuleTask id="S" camunda:expression="${sum}"/>`],
    ["T", `<bpmn:intermediateThrowEvent id="T"><bpmn:messageEventDefinition id="MD" camunda:expression="${sum}"/></bpmn:intermediateThrowEvent>`],
    ["U", `<bpmn:userTask id="U">${listener(`<camunda:taskListener event="create" expression="${sum}"/>`)}</bpmn:userTask>`],
    ["U", `<bpmn:userTask id="U">${listener(`<camunda:executionListener event="start" expression="${sum}"/>`)}</bpmn:userTask>`],
    ["G", `<bpmn:exclusiveGateway id="G"/><bpmn:userTask id="U"/><bpmn:sequenceFlow id="F" sourceRef="G" targetRef="U">${listener(`<camunda:executionListener event="take" expression="${sum}"/>`)}</bpmn:sequenceFlow>`],
  ];
  for (const [step, body] of steps) assert.deepEqual(await noticesOf(model(review() + body)), [ignored, named(step)], body);
});

test("an Event is named itself, not the task it stands at or the Event Sub-Process it starts", async () => {
  const condition = (variable = "", text = "${Results != null}"): string =>
    `<bpmn:conditionalEventDefinition id="CD"${variable}><bpmn:condition xsi:type="bpmn:tFormalExpression">${text}</bpmn:condition></bpmn:conditionalEventDefinition>`;
  const steps: ReadonlyArray<readonly [step: string, body: string]> = [
    ["B", `<bpmn:userTask id="U"/><bpmn:boundaryEvent id="B" attachedToRef="U">${condition()}</bpmn:boundaryEvent>`],
    ["B", `<bpmn:userTask id="U"/><bpmn:boundaryEvent id="B" attachedToRef="U"><bpmn:timerEventDefinition id="TD"><bpmn:timeDuration xsi:type="bpmn:tFormalExpression">\${Results}</bpmn:timeDuration></bpmn:timerEventDefinition></bpmn:boundaryEvent>`],
    ["Begin", `<bpmn:subProcess id="E" triggeredByEvent="true"><bpmn:startEvent id="Begin">${condition()}</bpmn:startEvent></bpmn:subProcess>`],
    ["C", `<bpmn:intermediateCatchEvent id="C">${condition(' camunda:variableName="Results"', "${true}")}</bpmn:intermediateCatchEvent>`],
  ];
  for (const [step, body] of steps) assert.deepEqual(await noticesOf(model(review() + body), relations), [ignored, named(step)], body);
});

test("a Business Rule Task whose decision reads the list names it, and another decision of the file does not", async () => {
  const table = (id: string, input: string): string => `<decision id="${id}" name="${id}">
<decisionTable id="T_${id}" hitPolicy="FIRST"><input id="I_${id}"><inputExpression id="IE_${id}" typeRef="integer"><text>${input}</text></inputExpression></input><output id="O_${id}" name="o_${id}" typeRef="integer"/>
<rule id="Rule_${id}"><inputEntry id="IN_${id}"><text/></inputEntry><outputEntry id="OE_${id}"><text>5</text></outputEntry></rule></decisionTable></decision>`;
  const file = (...tables: readonly string[]): string =>
    `<definitions xmlns="https://www.omg.org/spec/DMN/20191111/MODEL/" id="Defs" name="N" namespace="urn:t">${tables.join("")}</definitions>`;
  const rule = `<bpmn:businessRuleTask id="Rate" camunda:decisionRef="rate" camunda:mapDecisionResult="singleEntry" camunda:resultVariable="r"/>`;
  const told = async (dmn: string) => await noticesOf(model(review() + rule), relations, dmn);
  assert.deepEqual(await told(file(table("rate", "Results"))), [ignored, named("Rate")]);
  assert.deepEqual(await told(file(table("rate", "amount"), table("other", "Results"))), [ignored]);
});

test("a longer name, a text and another process are no reader of the list", async () => {
  const others = `<bpmn:userTask id="U">${parameter("${Results2 == 'Results' and other.Results}")}</bpmn:userTask>
<bpmn:scriptTask id="S" scriptFormat="javascript"><bpmn:script>execution.setVariable("x", myResults + Results_2 + $Results)</bpmn:script></bpmn:scriptTask>
<bpmn:serviceTask id="V" camunda:expression="\${bean.sum('Results', other.Results, bean.Results())}"/>
<bpmn:serviceTask id="W" camunda:class="org.Results"/><bpmn:serviceTask id="X" camunda:type="external" camunda:topic="Results"/>`;
  assert.deepEqual(await noticesOf(model(review() + others)), [ignored]);
  const called = `<bpmn:process id="Q" isExecutable="true"><bpmn:userTask id="V">${parameter("${Results}")}</bpmn:userTask></bpmn:process>`;
  assert.deepEqual(await noticesOf(model(review(), called)), [ignored]);
});

test("a repetition inside a Sub-Process and its readers around it are found", async () => {
  const nested = `<bpmn:subProcess id="Sub">${review()}<bpmn:userTask id="Inner">${parameter("${Results}")}</bpmn:userTask></bpmn:subProcess>`;
  assert.deepEqual(await noticesOf(model(`${nested}<bpmn:userTask id="Outer">${parameter("${Results}")}</bpmn:userTask>`)),
    [ignored, named("Inner"), named("Outer")]);
});
