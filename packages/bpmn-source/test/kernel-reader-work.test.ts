/**
 * The reader's User Task form fields: a field without an id or type reads as an empty key or type, which
 * `Kernel.Admission.Work` refuses (`work.user.formField`) as CIB refuses it at deployment
 * (`DefaultFormHandler#parseFormField`, `FormTypes#parseFormPropertyType`), never as a field named `undefined`. A Script
 * Task's `camunda:resource` is read, never dropped, so admission refuses it (`work.script.resource`) rather than run the
 * empty inline source in its place; an absent `script` element reads as no source, distinct from an empty one, and
 * `camunda:resultVariableName` reads as the result variable only where `camunda:resultVariable` is absent, as CIB's
 * `BpmnParse#parseResultVariable` does. A Service Task's declared CIB implementation that no binding matches reads as
 * no operation, so admission refuses it (`work.service.unboundImplementation`) and no bean, class or topic name enters
 * the program.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { kernelProfileOptions, readKernelProgram } from "@bpmn-lean/bpmn-source";

type Json = Record<string, any>;

async function readOf(task: string) {
  const xml = `<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" xmlns:x="urn:x" id="D" targetNamespace="urn:t">
<bpmn:process id="P" isExecutable="true">${task}</bpmn:process></bpmn:definitions>`;
  return readKernelProgram({
    bytes: new TextEncoder().encode(xml), overlay: null, profile: "any-profile", limits: { maxBytes: 1 << 20, parserDeadlineMs: 2_000 },
  }, kernelProfileOptions([]));
}

async function workOf(task: string): Promise<Json> {
  const result = await readOf(task);
  assert.equal(result.kind, "read", JSON.stringify(result));
  const program = (result as Extract<typeof result, { kind: "read" }>).program as Json;
  const element = program.elements.find((entry: Json) => (Object.values(entry)[0] as Json).header.id === "U");
  return element.activity.payload.work;
}

async function formFieldsOf(fields: string): Promise<unknown> {
  const work = await workOf(`<bpmn:userTask id="U"><bpmn:extensionElements><camunda:formData>${fields}</camunda:formData>
</bpmn:extensionElements></bpmn:userTask>`);
  return work.user.payload.form.fields;
}

test("a form field's id and type are read as declared", async () => {
  assert.deepEqual(await formFieldsOf(`<camunda:formField id="route" type="string"/>`), [["route", "string"]]);
});

test("a form field without an id or type reads as empty", async () => {
  assert.deepEqual(await formFieldsOf(`<camunda:formField type="string"/><camunda:formField id="route"/>`), [["", "string"], ["route", ""]]);
});

const userTaskForm = (formData: string): string =>
  `<bpmn:userTask id="U"><bpmn:extensionElements>${formData}</bpmn:extensionElements></bpmn:userTask>`;

test("a form's business key and its fields' details are inert: read nowhere, refused nowhere", async () => {
  const result = await readOf(userTaskForm(`<camunda:formData businessKey="route">
<camunda:formField id="route" type="enum" label="Route" defaultValue="a" datePattern="dd.MM.yyyy">
<camunda:properties><camunda:property id="hint" value="h"/></camunda:properties>
<camunda:validation><camunda:constraint name="required"/><camunda:constraint name="maxlength" config="9"/></camunda:validation>
<camunda:value id="a" name="A"/><camunda:value id="b" name="B"/>
</camunda:formField></camunda:formData>`));
  assert.equal(result.kind, "read", JSON.stringify(result));
  const read = result as Extract<typeof result, { kind: "read" }>;
  assert.deepEqual(read.notCarried, []);
  const program = read.program as Json;
  assert.deepEqual(program.retainedExtensions, []);
  const element = program.elements.find((entry: Json) => (Object.values(entry)[0] as Json).header.id === "U");
  assert.deepEqual(element.activity.payload.work.user.payload.form.fields, [["route", "enum"]]);
});

test("a Start Event's form is read as a User Task's is, on every start, for admission to place", async () => {
  const result = await readOf(`<bpmn:startEvent id="U" camunda:formKey="embedded:app:forms/request.html"><bpmn:extensionElements>
<camunda:formData businessKey="order"><camunda:formField id="order" type="string" label="Order"/></camunda:formData>
</bpmn:extensionElements></bpmn:startEvent>`);
  assert.equal(result.kind, "read", JSON.stringify(result));
  const program = (result as Extract<typeof result, { kind: "read" }>).program as Json;
  assert.deepEqual(program.retainedExtensions, []);
  const element = program.elements.find((entry: Json) => (Object.values(entry)[0] as Json).header.id === "U");
  assert.deepEqual(element.start.payload.form,
    { key: { literal: { value: "embedded:app:forms/request.html" } }, fields: [["order", "string"]], ref: null });
});

test("a form key holding an expression marker is read as the expression CIB evaluates it as", async () => {
  const result = await readOf(`<bpmn:startEvent id="U" camunda:formKey="\${form}"/>`);
  assert.equal(result.kind, "read", JSON.stringify(result));
  const program = (result as Extract<typeof result, { kind: "read" }>).program as Json;
  const element = program.elements.find((entry: Json) => (Object.values(entry)[0] as Json).header.id === "U");
  assert.deepEqual(element.start.payload.form.key, { expression: { body: { variable: { name: "form" } } } });
});

test("a Start Event's camunda:formHandlerClass stays unconsumed, so admission refuses it as a retained extension", async () => {
  const result = await readOf(`<bpmn:startEvent id="U" camunda:formHandlerClass="org.example.Handler"/>`);
  assert.equal(result.kind, "read", JSON.stringify(result));
  const program = (result as Extract<typeof result, { kind: "read" }>).program as Json;
  assert.deepEqual(program.retainedExtensions.map((entry: Json) => entry.name.localName), ["formHandlerClass"]);
});

for (const [name, attributes, fields, code, evidence] of [
  ["an unknown field attribute", "", `<camunda:formField id="f" type="string" placeholder="p"/>`, "reader.unknownAttribute", "camunda:formField placeholder"],
  ["a foreign field attribute", "", `<camunda:formField id="f" type="string" x:hint="p"/>`, "reader.unknownAttribute", "camunda:formField x:hint"],
  ["an unknown form attribute", ` key="k"`, `<camunda:formField id="f" type="string"/>`, "reader.unknownAttribute", "camunda:formData key"],
  ["a foreign field child", "", `<camunda:formField id="f" type="string"><x:hint/></camunda:formField>`, "reader.unknownExtension", "camunda:formField x:hint"],
  ["an unknown field child", "", `<camunda:formField id="f" type="string"><camunda:hint/></camunda:formField>`, "reader.unknownExtension",
    "camunda:formField camunda:hint"],
  ["a foreign constraint", "", `<camunda:formField id="f" type="string"><camunda:validation><x:constraint name="required"/></camunda:validation></camunda:formField>`,
    "reader.unknownExtension", "camunda:validation x:constraint"],
  ["a form child other than a field", "", `<camunda:formProperty id="f"/>`, "reader.unknownExtension", "camunda:formData camunda:formProperty"],
  ["text in a field", "", `<camunda:formField id="f" type="string">note</camunda:formField>`, "reader.unknownExtension", "camunda:formField text"],
] as const) {
  test(`${name} in a form is refused by the reader, never dropped`, async () => {
    const result = await readOf(userTaskForm(`<camunda:formData${attributes}>${fields}</camunda:formData>`));
    assert.deepEqual(result, { kind: "refused", code, element: "U", evidence });
  });
}

test("a Script Task's camunda:resource is read beside an absent inline script", async () => {
  const work = await workOf(`<bpmn:scriptTask id="U" scriptFormat="javascript" camunda:resource="scripts/total.js"/>`);
  assert.deepEqual(work.script.payload, { format: "javascript", source: null, resultVariable: null, resource: "scripts/total.js" });
});

test("an inline Script Task reads no resource", async () => {
  const work = await workOf(`<bpmn:scriptTask id="U" scriptFormat="javascript"><bpmn:script>1</bpmn:script></bpmn:scriptTask>`);
  assert.equal(work.script.payload.resource, null);
});

test("an absent scriptFormat reads as none and an empty one as the empty text", async () => {
  const absent = await workOf(`<bpmn:scriptTask id="U"><bpmn:script>1</bpmn:script></bpmn:scriptTask>`);
  assert.equal(absent.script.payload.format, null);
  const empty = await workOf(`<bpmn:scriptTask id="U" scriptFormat=""><bpmn:script>1</bpmn:script></bpmn:scriptTask>`);
  assert.equal(empty.script.payload.format, "");
});

test("an empty script element is an empty source, not an absent one", async () => {
  const work = await workOf(`<bpmn:scriptTask id="U" scriptFormat="javascript"><bpmn:script></bpmn:script></bpmn:scriptTask>`);
  assert.equal(work.script.payload.source, "");
});

test("camunda:resultVariableName names the result variable only where camunda:resultVariable is absent", async () => {
  const legacy = await workOf(`<bpmn:scriptTask id="U" scriptFormat="javascript" camunda:resultVariableName="total"><bpmn:script>1</bpmn:script></bpmn:scriptTask>`);
  assert.equal(legacy.script.payload.resultVariable, "total");
  const both = await workOf(
    `<bpmn:scriptTask id="U" scriptFormat="javascript" camunda:resultVariable="sum" camunda:resultVariableName="total"><bpmn:script>1</bpmn:script></bpmn:scriptTask>`);
  assert.equal(both.script.payload.resultVariable, "sum");
});

test("a declared implementation no binding matches reads as its family's protocol keyed by its exact text (OD1)", async () => {
  const protocol = (family: string): string => `urn:bpmn-lean:effect-protocol:camunda-${family}-v1`;
  const cases: ReadonlyArray<readonly [string, unknown]> = [
    [`implementation="urn:bpmn-lean:effect:probe-v1" camunda:delegateExpression="\${noSuchHandler}"`,
      [protocol("delegate-expression"), "${noSuchHandler}", { family: "delegateExpression", text: "${noSuchHandler}" }]],
    [`camunda:class="org.example.Notify"`, [protocol("class"), "org.example.Notify", { family: "javaClass", text: "org.example.Notify" }]],
    [`camunda:expression=" #{notifier.send()} "`,
      [protocol("expression"), " #{notifier.send()} ", { family: "expression", text: " #{notifier.send()} " }]],
    [`camunda:type="External" camunda:topic="invoices"`, [protocol("external-task"), "invoices", { family: "externalTask", text: "invoices" }]],
  ];
  for (const [declared, expected] of cases) {
    const work = await workOf(`<bpmn:serviceTask id="U" ${declared}/>`);
    assert.deepEqual([work.service.payload.protocol, work.service.payload.operation, work.service.payload.declared], expected, declared);
  }
});

test("a Call carries each nonempty business key in order, and reads an empty one as the ordinary copy CIB reads", async () => {
  const keys = await workOf(`<bpmn:callActivity id="U" calledElement="P"><bpmn:extensionElements>
    <camunda:in businessKey="\${orderId}"/><camunda:in businessKey="fixed"/>
    <camunda:in businessKey="" source="a" target="b"/></bpmn:extensionElements></bpmn:callActivity>`);
  assert.deepEqual(keys.call.payload.businessKeys.map((key: Json) => Object.keys(key)[0]), ["variable", "literal"]);
  assert.deepEqual(keys.call.payload.inputs.map((input: Json) => input.copy.mapping.target), ["b"]);
});

test("only a descriptor the declared implementation itself keys is marked keyed, never a binding's", async () => {
  const family = await workOf(`<bpmn:serviceTask id="U" camunda:delegateExpression="\${noSuchHandler}"/>`);
  const builtIn = await workOf(
    `<bpmn:serviceTask id="U" implementation="urn:bpmn-lean:effect:probe-v1" camunda:delegateExpression="\${bpmnLeanEffectHandler}"/>`);
  assert.deepEqual([family.service.payload.keyed, builtIn.service.payload.keyed], [true, false]);
});

test("a type naming no family, an external one without a topic or a mail task, reads as no operation", async () => {
  for (const declared of [`camunda:type="external"`, `camunda:type="mail"`, `camunda:type="other"`]) {
    const work = await workOf(`<bpmn:serviceTask id="U" ${declared}/>`);
    assert.deepEqual([work.service.payload.operation, work.service.payload.declared], ["", null], declared);
  }
});

test("a result variable and field injections are carried beside the declaration CIB reads them for", async () => {
  const expression = await workOf(`<bpmn:serviceTask id="U" camunda:expression="\${calc.total()}" camunda:resultVariableName="sum"/>`);
  assert.deepEqual([expression.service.payload.resultVariable, expression.service.payload.delegateRoot], ["sum", "calc"]);
  const delegate = await workOf(`<bpmn:serviceTask id="U" camunda:delegateExpression="\${notifier}"><bpmn:extensionElements>` +
    `<camunda:field name="to" stringValue="ops"/><camunda:field name="subject"><camunda:expression>\${title}</camunda:expression></camunda:field>` +
    `</bpmn:extensionElements></bpmn:serviceTask>`);
  assert.deepEqual(delegate.service.payload.fields, [
    { name: "to", stringValue: "ops", expression: null }, { name: "subject", stringValue: null, expression: "${title}" },
  ]);
});

test("a delegate that a built-in binding matches reads as its operation", async () => {
  const work = await workOf(
    `<bpmn:serviceTask id="U" implementation="urn:bpmn-lean:effect:probe-v1" camunda:delegateExpression="\${bpmnLeanEffectHandler}"/>`);
  assert.deepEqual([work.service.payload.protocol, work.service.payload.operation],
    ["urn:bpmn-lean:effect-protocol:activity-v1", "urn:bpmn-lean:effect-operation:probe-v1"]);
});

/** The `camunda:properties` block of a Service Task declaring `declared`. */
const propertiesTask = (declared: string, block: string): string =>
  `<bpmn:serviceTask id="U" ${declared}><bpmn:extensionElements>${block}</bpmn:extensionElements></bpmn:serviceTask>`;

test("a Service Task's camunda:properties are carried in document order with repeats and absent parts, never retained", async () => {
  const block = `<camunda:properties><camunda:property name="b" value="2"/><camunda:property id="p" name="a" value="1"/>` +
    `<camunda:property name="b" value="2"/><camunda:property name="c"/><camunda:property value="v"/></camunda:properties>`;
  for (const declared of [`camunda:class="org.example.Notify"`, `camunda:type="external" camunda:topic="invoices"`]) {
    const result = await readOf(propertiesTask(declared, block));
    assert.equal(result.kind, "read", JSON.stringify(result));
    const program = (result as Extract<typeof result, { kind: "read" }>).program as Json;
    const work = program.elements.find((entry: Json) => entry.activity?.header.id === "U").activity.payload.work;
    assert.deepEqual(work.service.payload.properties, [
      { name: "b", value: "2" }, { name: "a", value: "1" }, { name: "b", value: "2" }, { name: "c", value: null }, { name: null, value: "v" },
    ], declared);
    assert.deepEqual(program.retainedExtensions, [], declared);
  }
});

test("a Message throw carries its Event's camunda:properties, where CIB reads them", async () => {
  const result = await readOf(`<bpmn:intermediateThrowEvent id="U"><bpmn:extensionElements><camunda:properties>` +
    `<camunda:property name="k" value="v"/></camunda:properties></bpmn:extensionElements>` +
    `<bpmn:messageEventDefinition camunda:delegateExpression="\${sender}"/></bpmn:intermediateThrowEvent>`);
  assert.equal(result.kind, "read", JSON.stringify(result));
  const program = (result as Extract<typeof result, { kind: "read" }>).program as Json;
  const event = program.elements.find((entry: Json) => entry.event?.header.id === "U").event;
  assert.deepEqual(event.payload.role.throw.record.message.payload.properties, [{ name: "k", value: "v" }]);
  assert.deepEqual(program.retainedExtensions, []);
});

test("content of a camunda:properties block beyond its properties' id, name and value is refused", async () => {
  for (const [block, code] of [
    [`<camunda:properties><camunda:property name="k" value="v" x:other="o"/></camunda:properties>`, "reader.unknownAttribute"],
    [`<camunda:properties><camunda:property name="k" value="v"><camunda:value/></camunda:property></camunda:properties>`, "reader.unknownExtension"],
    [`<camunda:properties><camunda:field name="k"/></camunda:properties>`, "reader.unknownExtension"],
    [`<camunda:properties>text</camunda:properties>`, "reader.unknownExtension"],
  ] as const) {
    const result = await readOf(propertiesTask(`camunda:class="org.example.Notify"`, block));
    assert.deepEqual([result.kind, (result as { code?: string }).code], ["refused", code], block);
  }
});
