/**
 * The reader's interchange forms (PC-BASIC-04, [flow semantics](../../../docs/kernel/semantics/FLOW-SEMANTICS-SPEC.md#interchange-forms-and-diagnostics-pc-basic-04)):
 * QName references, referenced event definitions, the source facts pinned CIB erases, and the `source.schema`
 * invariant on the reader's path. The pinned CIB Seven `2.2.0` parser bounds each case; the line it cites settles it.
 */
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { test } from "node:test";

import { kernelProfileOptions, ParserWarningException, readKernelProgram } from "@bpmn-lean/bpmn-source";
import type { KernelRead } from "@bpmn-lean/bpmn-source";

const bpmn = "http://www.omg.org/spec/BPMN/20100524/MODEL";
const target = "urn:t";

function model(body: string, roots = "", namespaces = `xmlns:tns="${target}"`, process = ""): string {
  return `<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="${bpmn}" ${namespaces} id="D" targetNamespace="${target}">
${roots}<bpmn:process id="P" isExecutable="true" ${process}>${body}</bpmn:process></bpmn:definitions>`;
}

/** The parser-warning exceptions every catalog profile selects; the cibseven profiles add CIB-EXT-0064's. */
const exceptions = [ParserWarningException.OpaqueRendering, ParserWarningException.BoundReference];

const read = (xml: string, relations: readonly string[] = exceptions): Promise<KernelRead> => readKernelProgram({
  bytes: new TextEncoder().encode(xml),
  overlay: null,
  profile: "any-profile",
  limits: { maxBytes: 1 << 20, parserDeadlineMs: 2_000 },
}, kernelProfileOptions(relations));

async function refused(xml: string, code: string, evidence?: string): Promise<void> {
  const result = await read(xml);
  assert.ok(result.kind === "refused", JSON.stringify(result));
  assert.equal(result.code, code, result.evidence);
  if (evidence !== undefined) assert.ok(result.evidence.includes(evidence), result.evidence);
}

async function admitted(xml: string): Promise<string> {
  const result = await read(xml);
  assert.ok(result.kind === "read", JSON.stringify(result));
  return JSON.stringify(result.program);
}

const witness = (name: string): Promise<string> =>
  readFile(new URL(`../../../scenarios/open-rows/event-reference-forms/${name}.bpmn`, import.meta.url), "utf8");

const catching = (definition: string): string =>
  `<bpmn:intermediateCatchEvent id="C">${definition}</bpmn:intermediateCatchEvent>`;
const message = `<bpmn:message id="Msg" name="reply"/><bpmn:signal id="Sg" name="present"/>`;

test("a message reference prefixed with the target namespace's root prefix binds like an unprefixed one", async () => {
  // `BpmnParse#resolveName` qualifies a messageRef with the Definitions' targetNamespace (pinned `BpmnParse:1264`).
  assert.match(await admitted(await witness("message-ref-qname")), /"messageRef":"Message_Reply"/u);
  assert.match(await admitted(model(catching(`<bpmn:messageEventDefinition messageRef="tns:Msg"/>`), message)),
    /"messageRef":"Msg"/u);
});

test("a signal reference prefixed with the target namespace's root prefix binds", async () => {
  // Pinned `BpmnParse:3542` resolves a signalRef the same way.
  assert.match(await admitted(model(catching(`<bpmn:signalEventDefinition signalRef="tns:Sg"/>`), message)),
    /"signalRef":\{"namespace":"urn:t","localName":"Sg"\},"name":\{"literal":\{"value":"present"\}\}/u);
});

test("a parser warning is admitted only under the relation that proves it safe, and the three exceptions are the only ones", async () => {
  const qualified = model(catching(`<bpmn:messageEventDefinition messageRef="tns:Msg"/>`), message);
  const lean = `xmlns:tns="${target}" xmlns:bpmnLean="urn:bpmn-lean:bpmn:extensions:v1"`;
  const form = `<bpmn:extensionElements><bpmnLean:structuredForm>{}</bpmnLean:structuredForm></bpmn:extensionElements>`;
  const rendered = model(`<bpmn:userTask id="U"><bpmn:rendering id="R">${form}</bpmn:rendering></bpmn:userTask>`, "", lean);
  for (const xml of [qualified, rendered]) {
    const unproved = await read(xml, []);
    assert.ok(unproved.kind === "refused" && unproved.code === "parser.warning", JSON.stringify(unproved));
  }
  assert.ok((await read(qualified, [ParserWarningException.BoundReference])).kind === "read");
  assert.ok((await read(rendered, [ParserWarningException.OpaqueRendering])).kind === "read");
  assert.ok((await read(rendered, [ParserWarningException.BoundReference])).kind === "refused");
  assert.deepEqual(Object.keys(ParserWarningException).sort(), ["BoundReference", "OpaqueRendering", "UnreadNotationReference"]);
  // The same unparsable content outside a rendering refuses with every exception selected.
  const outside = await read(model(`<bpmn:userTask id="U">${form}</bpmn:userTask>`, "", lean));
  assert.ok(outside.kind === "refused" && outside.code === "parser.warning", JSON.stringify(outside));
  // A warning of another kind, a duplicate identifier, also refuses with both selected: the loop has no third skip.
  const duplicate = await read(model(`<bpmn:task id="D"/><bpmn:task id="D"/>`, "", lean));
  assert.ok(duplicate.kind === "refused" && duplicate.code === "parser.warning", JSON.stringify(duplicate));
});

test("a warning's position is read as saxen reports it, zero-based, so content past a rendering is not taken for its own", async () => {
  // Unparsable content in a Task, on the line after a rendering, at a column that line's rendering spans: read one line
  // early, the position fell inside the rendering and the content was admitted unproven.
  const lean = `xmlns:tns="${target}" xmlns:bpmnLean="urn:bpmn-lean:bpmn:extensions:v1"`;
  const above = `<bpmn:userTask id="U"><bpmn:rendering id="R"><bpmn:extensionElements/>${" ".repeat(60)}</bpmn:rendering></bpmn:userTask>`;
  const below = `<bpmn:task id="T"><bpmn:extensionElements>${" ".repeat(60)}<bpmnLean:structuredForm>{}</bpmnLean:structuredForm></bpmn:extensionElements></bpmn:task>`;
  const result = await read(model(`\n${above}\n${below}\n`, "", lean));
  assert.ok(result.kind === "refused" && result.code === "parser.warning", JSON.stringify(result));
  const first = model(`\n<bpmn:userTask id="U"><bpmn:rendering id="R"><bpmn:extensionElements><bpmnLean:structuredForm>{}</bpmnLean:structuredForm></bpmn:extensionElements></bpmn:rendering></bpmn:userTask>\n`, "", lean);
  assert.equal((await read(first)).kind, "read", "content inside a rendering on its own line is opaque");
});

test("an unresolvable reference is one code, renamed or not", async () => {
  await refused(await witness("typo-message-ref"), "source.reference", "Message_Rply");
  await refused(await witness("typo-message-ref-renamed"), "source.reference", "Message_Rply");
  await refused(await witness("dangling-signal-ref"), "source.reference", "Signal_Missing");
});

/** `S -> E` in Process `P` under a Collaboration whose Participant names `processRef`, then one diagram of `plane`. */
function notation(processRef: string, plane: string, shown: string): string {
  const di = `xmlns:bpmndi="http://www.omg.org/spec/BPMN/20100524/DI" xmlns:dc="http://www.omg.org/spec/DD/20100524/DC" xmlns:di="http://www.omg.org/spec/DD/20100524/DI"`;
  return `<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="${bpmn}" ${di} id="D" targetNamespace="${target}">`
    + `<bpmn:collaboration id="C"><bpmn:participant id="Pa" processRef="${processRef}"/></bpmn:collaboration>`
    + `<bpmn:process id="P" isExecutable="true"><bpmn:startEvent id="S"/><bpmn:endEvent id="E"/>`
    + `<bpmn:sequenceFlow id="f" sourceRef="S" targetRef="E"/></bpmn:process>`
    + `<bpmndi:BPMNDiagram id="Di"><bpmndi:BPMNPlane id="Pl" bpmnElement="${plane}">${shown}</bpmndi:BPMNPlane></bpmndi:BPMNDiagram></bpmn:definitions>`;
}
const shapeOf = (element: string): string =>
  `<bpmndi:BPMNShape id="Sh" bpmnElement="${element}"><dc:Bounds x="0" y="0" width="10" height="10"/><bpmndi:BPMNLabel id="Lb" labelStyle="Missing_Style"/></bpmndi:BPMNShape>`;
const edgeOf = (element: string, ends: string): string =>
  `<bpmndi:BPMNEdge id="Ed" bpmnElement="${element}"${ends}><di:waypoint x="0" y="0"/><di:waypoint x="1" y="0"/></bpmndi:BPMNEdge>`;
const unread = ParserWarningException.UnreadNotationReference;

test("a notation reference CIB never resolves may name no element only under the relation that proves it safe", async () => {
  // CIB ignores a Plane or Participant naming no Process (`BpmnParse.java:4547-4552`, `:587-600`) and never reads an
  // edge's `sourceElement`/`targetElement` or a label's `labelStyle` (CIB-EXT-0064's probes).
  const dangling = [
    notation("Missing_Process", "C", ""),
    notation("P", "Missing_Process", ""),
    notation("P", "C", edgeOf("f", ` sourceElement="Missing_Shape" targetElement="Missing_Shape"`)),
    notation("P", "C", shapeOf("S")),
  ];
  for (const xml of dangling) {
    await refused(xml, "source.reference", "Missing_");
    const proved = await read(xml, [...exceptions, unread]);
    assert.equal(proved.kind, "read", JSON.stringify(proved));
    assert.deepEqual((proved as unknown as { program: { deploymentFacts: unknown } }).program.deploymentFacts, [],
      "a Plane whose reference names no element still carries one");
  }
});

test("the references CIB checks stay refused under the notation relation: a shape's or edge's element, and an empty plane", async () => {
  // A shape or edge naming no element fails CIB's deployment (`BpmnParse.java:4601`, `:4644`), as the probe of a shape
  // confirms; an empty Plane reference fails it too (`:4548`).
  const relations = [...exceptions, unread];
  for (const xml of [notation("P", "C", shapeOf("Missing_Element")), notation("P", "C", edgeOf("Missing_Flow", ""))]) {
    const result = await read(xml, relations);
    assert.ok(result.kind === "refused" && result.code === "source.reference", JSON.stringify(result));
  }
  const empty = await read(notation("P", "", ""), relations);
  assert.ok(empty.kind === "refused" && empty.element === "Pl", JSON.stringify(empty));
});

test("a prefix bound to another namespace names an import, which the target excludes", async () => {
  await refused(await witness("message-ref-foreign-prefix"), "source.reference", "other:");
});

test("an unbound prefix, or one bound only below the Definitions, is refused", async () => {
  // CIB reads prefix bindings from the root Definitions only (pinned `BpmnParse:388-397`).
  await refused(model(catching(`<bpmn:messageEventDefinition messageRef="nope:Msg"/>`), message), "source.reference", "nope:");
  await refused(model(catching(`<bpmn:messageEventDefinition messageRef="inner:Msg"/>`), message, "",
    `xmlns:inner="${target}"`), "source.reference", "inner:");
});

test("a prefixed error or escalation reference is refused, because CIB reads it as raw text", async () => {
  // Pinned `BpmnParse:1217-1218` looks an errorRef up by its literal text and otherwise uses it as the error code.
  const roots = `<bpmn:error id="Err" errorCode="E1"/><bpmn:escalation id="Esc" escalationCode="X1"/>`;
  await refused(model(`<bpmn:endEvent id="E"><bpmn:errorEventDefinition errorRef="tns:Err"/></bpmn:endEvent>`, roots),
    "source.reference", "tns:Err");
  await refused(model(`<bpmn:endEvent id="E"><bpmn:escalationEventDefinition escalationRef="tns:Esc"/></bpmn:endEvent>`, roots),
    "source.reference", "tns:Esc");
  await admitted(model(`<bpmn:endEvent id="E"><bpmn:errorEventDefinition errorRef="Err"/></bpmn:endEvent>`, roots));
});

test("a referenced event definition is read after the Event's own and named in its definitionRefs, in every position", async () => {
  // Pinned `BpmnParse` reads no `eventDefinitionRef` (CIB-LIM-0008); admission refuses it (`event.definitionRef`).
  const roots = `<bpmn:timerEventDefinition id="Td"><bpmn:timeDuration>PT1S</bpmn:timeDuration></bpmn:timerEventDefinition>` +
    `<bpmn:terminateEventDefinition id="Tt"/>`;
  const ref = (id: string): string => `<bpmn:eventDefinitionRef>${id}</bpmn:eventDefinitionRef>`;
  const caught = payloadOf(await programOf(model(`<bpmn:intermediateCatchEvent id="C">${ref("Td")}</bpmn:intermediateCatchEvent>`, roots)), "C");
  const subscription = ((caught.role as Json).catch as Json).subscription as Json;
  assert.deepEqual([Object.keys(subscription.trigger as Json), subscription.definitionRefs, caught.definitionRefs], [["timer"], ["Td"], []]);
  const started = payloadOf(await programOf(model(`<bpmn:startEvent id="S">${ref("Td")}</bpmn:startEvent>`, roots)), "S");
  assert.deepEqual((started.subscription as Json).definitionRefs, ["Td"]);
  const ended = payloadOf(await programOf(model(`<bpmn:endEvent id="E">${ref("Tt")}</bpmn:endEvent>`, roots)), "E");
  const inline = payloadOf(await programOf(model(`<bpmn:endEvent id="E"><bpmn:terminateEventDefinition/></bpmn:endEvent>`, roots)), "E");
  assert.deepEqual([ended.role, ended.definitionRefs, inline.definitionRefs], [inline.role, ["Tt"], []]);
  const plain = payloadOf(await programOf(model(`<bpmn:startEvent id="S"/>`, roots)), "S");
  assert.equal(plain.subscription, null);
});

test("a parallelMultiple mark on an Event without a definition is carried on an absent trigger", async () => {
  // A None start keeps no subscription unless the mark needs one; admission refuses the mark there
  // (`event.parallelMultiple.withoutDefinition`).
  const started = payloadOf(await programOf(model(`<bpmn:startEvent id="S" parallelMultiple="true"/>`)), "S");
  assert.deepEqual([(started.subscription as Json).trigger, (started.subscription as Json).parallelMultiple],
    [{ unlisted: { form: "absent" } }, true]);
  const caught = payloadOf(await programOf(model(`<bpmn:intermediateCatchEvent id="C" parallelMultiple="true"/>`)), "C");
  const subscription = ((caught.role as Json).catch as Json).subscription as Json;
  assert.deepEqual([subscription.trigger, subscription.parallelMultiple], [{ unlisted: { form: "absent" } }, true]);
});

type Json = Record<string, unknown>;

async function programOf(xml: string): Promise<Json> {
  const result = await read(xml);
  assert.ok(result.kind === "read", JSON.stringify(result));
  return result.program as Json;
}

/** The payload of the program's element `id`. */
function payloadOf(program: Json, id: string): Json {
  const found = (program.elements as Json[]).map((element) => Object.values(element)[0] as Json)
    .find((body) => (body.header as Json).id === id);
  assert.ok(found !== undefined, `no element ${id}`);
  return found.payload as Json;
}

test("source facts pinned CIB erases are read into their IL fields, for admission to refuse", async () => {
  // Receive `instantiate` (§10.3.3, Table 10.10), Multiple and Parallel Multiple Events (§10.5.1), an instantiating or
  // Parallel Event-Based Gateway (§10.6.6) and `isExecutable` (Table 10.1) each carry BPMN meaning pinned CIB erases
  // (CIB-LIM-0008; `BpmnParse:560-574` deploys no process whose `isExecutable` is absent or false).
  const receive = async (attribute: string): Promise<unknown> =>
    ((payloadOf(await programOf(model(`<bpmn:receiveTask id="R" ${attribute}/>`)), "R").work as Json).receive as Json).payload;
  assert.equal(((await receive(`instantiate="true"`)) as Json).instantiate, true);
  assert.equal(((await receive("")) as Json).instantiate, false);

  const timer = `<bpmn:timerEventDefinition><bpmn:timeDuration>PT1S</bpmn:timeDuration></bpmn:timerEventDefinition>`;
  const catchOf = async (attributes: string, definitions: string): Promise<Json> =>
    ((payloadOf(await programOf(model(`<bpmn:intermediateCatchEvent id="C" ${attributes}>${definitions}</bpmn:intermediateCatchEvent>`,
      message)), "C").role as Json).catch as Json).subscription as Json;
  const several = await catchOf("", `<bpmn:messageEventDefinition messageRef="Msg"/>${timer}`);
  assert.ok("message" in (several.trigger as Json));
  assert.deepEqual((several.alternatives as Json[]).map((trigger) => Object.keys(trigger)), [["timer"]]);
  assert.equal(several.parallelMultiple, false);
  assert.equal((await catchOf(`parallelMultiple="true"`, `<bpmn:messageEventDefinition messageRef="Msg"/>`)).parallelMultiple, true);

  const roots = `<bpmn:error id="Err" errorCode="E1"/><bpmn:escalation id="Esc" escalationCode="X1"/>`;
  const end = payloadOf(await programOf(model(`<bpmn:endEvent id="E"><bpmn:errorEventDefinition errorRef="Err"/>` +
    `<bpmn:escalationEventDefinition escalationRef="Esc"/></bpmn:endEvent>`, roots)), "E");
  assert.ok("error" in (((end.role as Json).throw as Json).record as Json));
  assert.deepEqual((end.alternativeThrows as Json[]).map((record) => Object.keys(record)), [["escalation"]]);

  const gateway = async (attributes: string): Promise<unknown> =>
    payloadOf(await programOf(model(`<bpmn:eventBasedGateway id="G" ${attributes}/>`)), "G").kind;
  assert.deepEqual(await gateway(""), { eventBased: { instantiation: "none" } });
  assert.deepEqual(await gateway(`instantiate="true"`), { eventBased: { instantiation: "exclusive" } });
  assert.deepEqual(await gateway(`instantiate="true" eventGatewayType="Parallel"`), { eventBased: { instantiation: "parallel" } });
  assert.deepEqual(await gateway(`eventGatewayType="Parallel"`), { eventBased: { instantiation: "parallel" } });
  assert.deepEqual(await gateway(`eventGatewayType="Exclusive"`), { eventBased: { instantiation: "none" } });

  assert.equal((await programOf(model(`<bpmn:task id="T"/>`))).executable, true);
  assert.equal((await programOf(model(`<bpmn:task id="T"/>`).replace(`isExecutable="true"`, `isExecutable="false"`))).executable, false);
  assert.equal((await programOf(model(`<bpmn:task id="T"/>`).replace(` isExecutable="true"`, ""))).executable, false);
  const called = await programOf(model(`<bpmn:callActivity id="A" calledElement="Q"/>`,
    `<bpmn:process id="Q"><bpmn:task id="QT"/></bpmn:process>`));
  assert.deepEqual((called.processes as Json[]).map((process) => process.executable), [false]);
});

test("a Receive Task carries its Data Outputs, its count of OutputSets and its Message's ItemDefinition", async () => {
  // BPMN 2.0.2 §10.4.1, "Receive Task Mapping"; admission bounds them (`work.receive.dataOutputs`, `.dataOutputItem`).
  const roots = `<bpmn:itemDefinition id="Item_Reply" isCollection="true"/><bpmn:message id="Msg" name="reply" itemRef="Item_Reply"/>`;
  const io = `<bpmn:ioSpecification><bpmn:dataOutput id="Out" name="reply" itemSubjectRef="Item_Reply" isCollection="true"/><bpmn:dataOutput id="Bare"/><bpmn:inputSet/>
    <bpmn:outputSet><bpmn:dataOutputRefs>Out</bpmn:dataOutputRefs></bpmn:outputSet><bpmn:outputSet/></bpmn:ioSpecification>`;
  const receive = async (task: string): Promise<Json> =>
    ((payloadOf(await programOf(model(task, roots)), "R").work as Json).receive as Json).payload as Json;
  const declared = await receive(`<bpmn:receiveTask id="R" messageRef="Msg">${io}</bpmn:receiveTask>`);
  assert.deepEqual([declared.dataOutputs, declared.outputSets, (declared.message as Json).itemRef],
    [[{ id: "Out", name: "reply", itemRef: { id: "Item_Reply", isCollection: true }, collection: true, unboundReference: false, unassociated: false, dataStore: null },
      { id: "Bare", name: null, itemRef: null, collection: false, unboundReference: false, unassociated: false, dataStore: null }], 2, { id: "Item_Reply", isCollection: true }]);
  const bare = await receive(`<bpmn:receiveTask id="R"/>`);
  assert.deepEqual([bare.dataOutputs, bare.outputSets, (bare.message as Json).itemRef], [[], 0, null]);
});

test("a source the BPMN 2.0.2 XSD rejects is refused before it is read", async () => {
  const operation = `<bpmn:interface id="If" name="If"><bpmn:operation id="Op" name="Op"><bpmn:inMessageRef>Msg</bpmn:inMessageRef></bpmn:operation></bpmn:interface>`;
  // `tMessageEventDefinition` declares operationRef a child element (Semantic.xsd), which `bpmn-moddle` also reads as
  // an attribute.
  await refused(model(catching(`<bpmn:messageEventDefinition messageRef="Msg" operationRef="Op"/>`), message + operation),
    "source.schema", "operationRef");
  await admitted(model(catching(`<bpmn:messageEventDefinition messageRef="Msg"><bpmn:operationRef>Op</bpmn:operationRef></bpmn:messageEventDefinition>`),
    message + operation));
  // `tProcess` orders flow elements before artifacts.
  const annotation = `<bpmn:textAnnotation id="Note"><bpmn:text>note</bpmn:text></bpmn:textAnnotation>`;
  await refused(model(`${annotation}<bpmn:task id="T"/>`), "source.schema", "task");
  await admitted(model(`<bpmn:task id="T"/>${annotation}`));
});

test("a compensation handler inside a handler Sub-Process is read once, after the handler that holds it", async () => {
  const compensated = (subject: string, handler: string): string =>
    `<bpmn:userTask id="${subject}"/><bpmn:boundaryEvent id="B${subject}" attachedToRef="${subject}"><bpmn:compensateEventDefinition id="D${subject}"/></bpmn:boundaryEvent>${handler}`;
  const linked = (subject: string, handler: string): string =>
    `<bpmn:association id="A${subject}" associationDirection="One" sourceRef="B${subject}" targetRef="${handler}"/>`;
  // `Inner` sorts before `Outer`, so its handler's turn comes before that of the Sub-Process holding it.
  const inner = compensated("Inner", '<bpmn:userTask id="UndoInner" isForCompensation="true"/>');
  const undoOuter = `<bpmn:subProcess id="UndoOuter" isForCompensation="true"><bpmn:startEvent id="US"/>${inner}<bpmn:sequenceFlow id="U1" sourceRef="US" targetRef="Inner"/>${linked("Inner", "UndoInner")}</bpmn:subProcess>`;
  const result = await read(model(`<bpmn:startEvent id="S"/>${compensated("Outer", undoOuter)}<bpmn:sequenceFlow id="F1" sourceRef="S" targetRef="Outer"/>${linked("Outer", "UndoOuter")}`));
  assert.ok(result.kind !== "refused", JSON.stringify(result));
  type Read = { header: { id: string }; payload: { envelope?: { boundaries?: { id: string }[] } } };
  const elements = (result.program as unknown as { elements: Record<string, Read>[] }).elements.flatMap((element) => Object.values(element));
  assert.deepEqual(elements.map((element) => element.header.id), ["S", "Outer", "UndoOuter", "US", "Inner", "UndoInner"]);
  assert.deepEqual(elements.flatMap((element) => element.payload.envelope?.boundaries ?? []).map((boundary) => boundary.id), ["BOuter", "BInner"]);
});

test("a Compensation Event Sub-Process that a boundary beside it also names is read once", async () => {
  // `Holder` contains it, so it handles `Holder`; `Beside`'s boundary names it too, which admission refuses by its place.
  const handler = '<bpmn:subProcess id="Undo" triggeredByEvent="true"><bpmn:startEvent id="US"><bpmn:compensateEventDefinition id="UndoD"/></bpmn:startEvent></bpmn:subProcess>';
  const beside = '<bpmn:userTask id="Beside"/><bpmn:boundaryEvent id="BesideB" attachedToRef="Beside"><bpmn:compensateEventDefinition id="BesideD"/></bpmn:boundaryEvent>';
  const link = '<bpmn:association id="BesideA" associationDirection="One" sourceRef="BesideB" targetRef="Undo"/>';
  const result = await read(model(`<bpmn:startEvent id="S"/><bpmn:subProcess id="Holder"><bpmn:startEvent id="HS"/>${beside}${handler}<bpmn:sequenceFlow id="F2" sourceRef="HS" targetRef="Beside"/>${link}</bpmn:subProcess><bpmn:sequenceFlow id="F1" sourceRef="S" targetRef="Holder"/>`));
  assert.ok(result.kind !== "refused", JSON.stringify(result));
  type Read = { header: { id: string }; payload: { children?: string[]; envelope?: { boundaries?: { id: string }[]; compensationHandlers?: string[] } } };
  const elements = (result.program as unknown as { elements: Record<string, Read>[] }).elements.flatMap((element) => Object.values(element));
  assert.deepEqual(elements.map((element) => element.header.id).sort(), ["Beside", "HS", "Holder", "S", "US", "Undo"]);
  const handled = elements.filter((element) => element.payload.envelope?.compensationHandlers?.includes("Undo")).map((element) => element.header.id).sort();
  assert.deepEqual(handled, ["Beside", "Holder"]);
  assert.deepEqual(elements.find((element) => element.header.id === "Holder")?.payload.children, ["HS", "Beside", "Undo"]);
  assert.deepEqual(elements.flatMap((element) => element.payload.envelope?.boundaries ?? []).map((boundary) => boundary.id), ["BesideB"]);
});
