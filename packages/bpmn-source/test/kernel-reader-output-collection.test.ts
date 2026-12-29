/**
 * The notices for a loop's output collection, which CIB never fills (CIB-LIM-0001): one names the loop's Activity and the
 * list, then one each step of the same process that names the list, as far as the definition shows it. The program and
 * its admission stay as they are.
 */
import assert from "node:assert/strict";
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

async function noticesOf(xml: string, relations: readonly string[] = ["CIB-LIM-0001"]): Promise<Accepted["notices"]> {
  const result = await readKernelProgram({
    bytes: new TextEncoder().encode(xml), overlay: null, profile: "output-collection", limits: { maxBytes: 1 << 20, parserDeadlineMs: 2_000 },
  }, kernelProfileOptions(relations));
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

test("a longer name, a text and another process are no reader of the list", async () => {
  const others = `<bpmn:userTask id="U">${parameter("${Results2 == 'Results' and other.Results}")}</bpmn:userTask>
<bpmn:scriptTask id="S" scriptFormat="javascript"><bpmn:script>execution.setVariable("x", myResults + Results_2 + $Results)</bpmn:script></bpmn:scriptTask>`;
  assert.deepEqual(await noticesOf(model(review() + others)), [ignored]);
  const called = `<bpmn:process id="Q" isExecutable="true"><bpmn:userTask id="V">${parameter("${Results}")}</bpmn:userTask></bpmn:process>`;
  assert.deepEqual(await noticesOf(model(review(), called)), [ignored]);
});

test("a repetition inside a Sub-Process and its readers around it are found", async () => {
  const nested = `<bpmn:subProcess id="Sub">${review()}<bpmn:userTask id="Inner">${parameter("${Results}")}</bpmn:userTask></bpmn:subProcess>`;
  assert.deepEqual(await noticesOf(model(`${nested}<bpmn:userTask id="Outer">${parameter("${Results}")}</bpmn:userTask>`)),
    [ignored, named("Inner"), named("Outer")]);
});
