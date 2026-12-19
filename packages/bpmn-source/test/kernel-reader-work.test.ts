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
  const declared = (family: string, text: string, topic: unknown = null) => ({ family, text, topic, errorDefinitions: [] });
  const cases: ReadonlyArray<readonly [string, unknown]> = [
    [`implementation="urn:bpmn-lean:effect:probe-v1" camunda:delegateExpression="\${noSuchHandler}"`,
      [protocol("delegate-expression"), "${noSuchHandler}", declared("delegateExpression", "${noSuchHandler}")]],
    [`camunda:class="org.example.Notify"`, [protocol("class"), "org.example.Notify", declared("javaClass", "org.example.Notify")]],
    [`camunda:expression=" #{notifier.send()} "`,
      [protocol("expression"), " #{notifier.send()} ", declared("expression", " #{notifier.send()} ")]],
    [`camunda:type="External" camunda:topic="invoices"`,
      [protocol("external-task"), "invoices", declared("externalTask", "invoices", { literal: { value: "invoices" } })]],
  ];
  for (const [declared, expected] of cases) {
    const work = await workOf(`<bpmn:serviceTask id="U" ${declared}/>`);
    assert.deepEqual([work.service.payload.protocol, work.service.payload.operation, work.service.payload.declared], expected, declared);
  }
});

test("an external task's topic is a value source: CIB makes an expression of any text with a marker, not only a leading one", async () => {
  const topicOf = async (topic: string): Promise<Json> =>
    (await workOf(`<bpmn:serviceTask id="U" camunda:type="external" camunda:topic="${topic}"/>`)).service.payload.declared.topic;
  assert.deepEqual(await topicOf("invoices"), { literal: { value: "invoices" } });
  for (const topic of ["\${route}", "orders-\${kind}", " #{route}"]) assert.deepEqual(Object.keys(await topicOf(topic)), ["expression"], topic);
});

/** An external Service Task holding the extension elements `extensions`. */
const externalTask = (extensions: string, declared = `camunda:type="external" camunda:topic="invoices"`): string =>
  `<bpmn:serviceTask id="U" ${declared}><bpmn:extensionElements>${extensions}</bpmn:extensionElements></bpmn:serviceTask>`;

test("an external task's camunda:errorEventDefinitions are carried in order, the code resolved as CIB resolves it", async () => {
  const result = await readOf(externalTask(`<camunda:errorEventDefinition id="E1" errorRef="Err" expression="\${failed}"
    camunda:errorCodeVariable="code" camunda:errorMessageVariable="message"/>
    <camunda:errorEventDefinition id="E2" errorRef="NoSuchError"/><camunda:errorEventDefinition id="E3" expression="\${x}"/>`)
    .replace(`<bpmn:serviceTask`, `</bpmn:process><bpmn:error id="Err" errorCode="E-42"/><bpmn:process id="Q" isExecutable="false"><bpmn:serviceTask`));
  assert.equal(result.kind, "read", JSON.stringify(result));
  const program = (result as Extract<typeof result, { kind: "read" }>).program as Json;
  const work = program.elements.find((entry: Json) => entry.activity?.header.id === "U")?.activity.payload.work;
  assert.ok(work !== undefined, JSON.stringify(program.elements).slice(0, 300));
  const [first, second, third] = work.service.payload.declared.errorDefinitions;
  assert.deepEqual([first.errorRef, first.code, Object.keys(first.expression), first.codeVariable, first.messageVariable],
    ["Err", "E-42", ["variable"], "code", "message"]);
  assert.deepEqual(second, { errorRef: "NoSuchError", code: "NoSuchError", expression: null, codeVariable: null, messageVariable: null });
  assert.deepEqual([third.errorRef, third.code], [null, null]);
  assert.deepEqual(program.retainedExtensions, []);
});

test("an errorEventDefinition attribute CIB does not read is refused, and beside another family the element stays retained", async () => {
  const unqualified = await readOf(externalTask(`<camunda:errorEventDefinition id="E1" errorRef="Err" errorCodeVariable="code"/>`));
  assert.deepEqual(unqualified.kind === "refused" ? unqualified.code : unqualified.kind, "reader.unknownAttribute");
  const javaClass = await readOf(externalTask(`<camunda:errorEventDefinition id="E1" errorRef="Err"/>`, `camunda:class="org.example.Notify"`));
  assert.equal(javaClass.kind, "read", JSON.stringify(javaClass));
  const program = (javaClass as Extract<typeof javaClass, { kind: "read" }>).program as Json;
  assert.deepEqual(program.retainedExtensions.map((entry: Json) => entry.name.localName), ["errorEventDefinition"]);
});

test("a Send Task carries its declared implementation and its result variable, as CIB's service-like parse reads them", async () => {
  const send = await workOf(`<bpmn:sendTask id="U" camunda:expression="\${mailer.send()}" camunda:resultVariableName="receipt"/>`);
  assert.deepEqual([send.send.payload.resultVariable, send.send.payload.declared.family], ["receipt", "expression"]);
  const external = await workOf(`<bpmn:sendTask id="U" camunda:type="external" camunda:topic="mails"/>`);
  assert.deepEqual([external.send.payload.resultVariable, external.send.payload.declared.topic], [null, { literal: { value: "mails" } }]);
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

/** A `camunda:connector` block with a padded `connectorId` and one parameter each way. */
const connectorBlock = `<camunda:connector><camunda:connectorId> http-connector </camunda:connectorId><camunda:inputOutput>` +
  `<camunda:inputParameter name="url">u</camunda:inputParameter><camunda:outputParameter name="status">\${s}</camunda:outputParameter>` +
  `</camunda:inputOutput></camunda:connector>`;

test("a camunda:connector is carried with its trimmed id and own parameters on Service-Task-like work and Message throws, never retained", async () => {
  const expected = (connector: Json): void => {
    assert.equal(connector.id, "http-connector");
    assert.deepEqual([connector.inputs.map((each: Json) => each.target), connector.outputs.map((each: Json) => each.target)], [["url"], ["status"]]);
  };
  for (const [task, kind] of [[`<bpmn:serviceTask id="U">`, "service"], [`<bpmn:businessRuleTask id="U">`, "service"],
    [`<bpmn:sendTask id="U">`, "send"]] as const) {
    const result = await readOf(`${task}<bpmn:extensionElements>${connectorBlock}</bpmn:extensionElements>${task.replace("<bpmn:", "</bpmn:").replace(' id="U"', "")}`);
    assert.equal(result.kind, "read", JSON.stringify(result));
    const program = (result as Extract<typeof result, { kind: "read" }>).program as Json;
    const work = program.elements.find((entry: Json) => entry.activity?.header.id === "U").activity.payload.work;
    expected(work[kind].payload.connector);
    assert.deepEqual(program.retainedExtensions, [], task);
  }
  const result = await readOf(`<bpmn:intermediateThrowEvent id="U"><bpmn:messageEventDefinition><bpmn:extensionElements>${connectorBlock}` +
    `</bpmn:extensionElements></bpmn:messageEventDefinition></bpmn:intermediateThrowEvent>`);
  assert.equal(result.kind, "read", JSON.stringify(result));
  const program = (result as Extract<typeof result, { kind: "read" }>).program as Json;
  expected(program.elements.find((entry: Json) => entry.event?.header.id === "U").event.payload.role.throw.record.message.payload.connector);
  assert.deepEqual(program.retainedExtensions, []);
});

test("a Service Task without a camunda:connector carries none", async () => {
  const work = await workOf(`<bpmn:serviceTask id="U" camunda:class="org.example.Notify"/>`);
  assert.equal(work.service.payload.connector, null);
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

/** The task listeners of a User Task `U` whose extension elements hold `listeners`. */
async function taskListenersOf(listeners: string): Promise<Json[]> {
  const work = await workOf(`<bpmn:userTask id="U"><bpmn:extensionElements>${listeners}</bpmn:extensionElements></bpmn:userTask>`);
  return work.user.payload.taskListeners;
}

test("a User Task's task listeners are read in document order, each as written, an execution listener's implementation read alike", async () => {
  // `BpmnParse#parseTaskListeners` (`:3041-3064`) and `#parseTaskListener` (`:3066-3093`): a class's fields are read, an
  // expression's are not; a script child stands where no attribute does; an id or Timer of a non-timeout event is ignored.
  assert.deepEqual(await taskListenersOf(`
    <camunda:taskListener event="create" class="org.example.Created" id="ignored"><camunda:field name="to" stringValue="ops"/>
      <bpmn:timerEventDefinition><bpmn:timeDuration>PT1H</bpmn:timeDuration></bpmn:timerEventDefinition></camunda:taskListener>
    <camunda:taskListener event="assignment"><camunda:script scriptFormat="javascript">task.x = 1</camunda:script></camunda:taskListener>
    <camunda:taskListener event="complete" expression="\${audit.done(task)}"><camunda:field name="unread" stringValue="x"/></camunda:taskListener>
    <camunda:taskListener delegateExpression="\${audit}"/>`), [
    { event: "create", id: null, timer: null, implementation: { handler: { payload: {
      family: "javaClass", text: "org.example.Created", delegateRoot: null, fields: [{ name: "to", stringValue: "ops", expression: null }] } } } },
    { event: "assignment", id: null, timer: null,
      implementation: { script: { payload: { format: "javascript", source: "task.x = 1", resource: null } } } },
    { event: "complete", id: null, timer: null, implementation: { handler: { payload: {
      family: "expression", text: "${audit.done(task)}", delegateRoot: "audit", fields: [] } } } },
    { event: null, id: null, timer: null, implementation: { handler: { payload: {
      family: "delegateExpression", text: "${audit}", delegateRoot: "audit", fields: [] } } } },
  ]);
});

test("a timeout listener's Timer is read as CIB's parseTimer reads it: date, then cycle, then duration, trimmed", async () => {
  // `BpmnParse.java:3580-3622`; `camunda:exclusive` as a Timer Event Definition's (`:3602`).
  const [dated, cycled, none, empty] = await taskListenersOf(`
    <camunda:taskListener event="timeout" id="A" expression="\${a}"><bpmn:timerEventDefinition camunda:exclusive="true">
      <bpmn:timeDuration>PT1H</bpmn:timeDuration><bpmn:timeDate> 2026-12-31T00:00:00Z </bpmn:timeDate></bpmn:timerEventDefinition></camunda:taskListener>
    <camunda:taskListener event="timeout" id="B" expression="\${b}"><bpmn:timerEventDefinition>
      <bpmn:timeDuration>PT1H</bpmn:timeDuration><bpmn:timeCycle>R2/PT5M</bpmn:timeCycle></bpmn:timerEventDefinition></camunda:taskListener>
    <camunda:taskListener event="timeout" id="C" expression="\${c}"/>
    <camunda:taskListener event="timeout" expression="\${d}"><bpmn:timerEventDefinition/></camunda:taskListener>`);
  assert.deepEqual([dated.id, dated.timer], ["A", { schedule: { date: { value: { literal: { value: "2026-12-31T00:00:00Z" } } } }, exclusive: true }]);
  assert.deepEqual([cycled.id, cycled.timer],
    ["B", { schedule: { cycle: { value: { literal: { value: "R2/PT5M" } }, dialect: "iso8601" } }, exclusive: null }]);
  assert.deepEqual([none.id, none.timer], ["C", null]);
  assert.deepEqual([empty.id, empty.timer], [null, null]);
});

test("a timeout listener with two Timer definitions, which CIB refuses deploying, is refused as a repeated singleton", async () => {
  // CIB's `Element#element` throws on a second child of the name (`util/xml/Element.java:109-111`).
  const result = await readOf(`<bpmn:userTask id="U"><bpmn:extensionElements><camunda:taskListener event="timeout" id="A" expression="\${a}">
    <bpmn:timerEventDefinition><bpmn:timeDuration>PT1H</bpmn:timeDuration></bpmn:timerEventDefinition>
    <bpmn:timerEventDefinition><bpmn:timeDuration>PT2H</bpmn:timeDuration></bpmn:timerEventDefinition>
  </camunda:taskListener></bpmn:extensionElements></bpmn:userTask>`);
  assert.equal(result.kind, "refused");
  assert.equal((result as Json).code, "source.containmentCardinality");
});
