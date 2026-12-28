/**
 * One refusal test per `ReadRefusalCode`: the smallest BPMN source the reader cannot read faithfully, refused with that
 * code, and, where one exists, the corrected source beside it, which the reader reads. The reader refuses only parse,
 * preservation and unknown or unrepresentable source; semantic refusals belong to kernel admission.
 */
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { test } from "node:test";

import { kernelProfileOptions, readKernelProgram } from "@bpmn-lean/bpmn-source";
import type { KernelRead, KernelSource } from "@bpmn-lean/bpmn-source";

type Bytes = string | Uint8Array;
/** `relations` are the selected profile's, none unless given. */
type Case = Readonly<{ xml: Bytes; source?: Partial<KernelSource>; relations?: readonly string[] }>;
type Row = Readonly<{
  code: string;
  description: string;
  /** Text the refusal's evidence names, which tells apart the several sites of one code. */
  evidence?: string;
  refused: Case;
  /** The same source with the defect corrected. */
  control?: Case;
}>;

const camunda = "http://camunda.org/schema/1.0/bpmn";
const xsi = "http://www.w3.org/2001/XMLSchema-instance";

function model(body: string, roots = ""): string {
  return `<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="${camunda}" xmlns:xsi="${xsi}" id="D" targetNamespace="urn:t">
${roots}<bpmn:process id="P" isExecutable="true">${body}</bpmn:process></bpmn:definitions>`;
}

/** The relation reading the Activiti namespace as Camunda's. */
const activitiAlias = "CIB-EXT-0051";
/** `model` with the Activiti extension namespace bound to `activiti`. */
const activitiModel = (body: string): string =>
  model(body).replace("<bpmn:definitions ", `<bpmn:definitions xmlns:activiti="http://activiti.org/bpmn" `);

const bytesOf = (xml: Bytes): Uint8Array => (typeof xml === "string" ? new TextEncoder().encode(xml) : xml);
const sha256 = (bytes: Uint8Array): string => createHash("sha256").update(bytes).digest("hex");

function read({ xml, source = {}, relations = [] }: Case): Promise<KernelRead> {
  return readKernelProgram({
    bytes: bytesOf(xml),
    overlay: null,
    profile: "refusal-profile",
    limits: { maxBytes: 1 << 20, parserDeadlineMs: 2_000 },
    ...source,
  }, kernelProfileOptions(relations));
}

const timer = (duration = "PT1S"): string =>
  `<bpmn:timerEventDefinition><bpmn:timeDuration xsi:type="bpmn:tFormalExpression">${duration}</bpmn:timeDuration></bpmn:timerEventDefinition>`;

const flow = (id: string, source: string, target: string): string =>
  `<bpmn:sequenceFlow id="${id}" sourceRef="${source}" targetRef="${target}"/>`;
/** A Call Activity of a carried process, with `extensions` as its extension elements. */
const calling = (extensions: string): string =>
  model(`<bpmn:callActivity id="C" calledElement="Q"><bpmn:extensionElements>${extensions}</bpmn:extensionElements></bpmn:callActivity>`)
    .replace("</bpmn:process>", `</bpmn:process><bpmn:process id="Q" isExecutable="true"><bpmn:task id="QT"/></bpmn:process>`);
/** A User Task whose `camunda:inputOutput` holds `parameters`. */
const parameterOn = (parameters: string): string =>
  model(`<bpmn:userTask id="U"><bpmn:extensionElements><camunda:inputOutput>${parameters}</camunda:inputOutput></bpmn:extensionElements></bpmn:userTask>`);
const looped = (attributes: string, behaviors = ""): string =>
  `<bpmn:task id="T"><bpmn:multiInstanceLoopCharacteristics ${attributes}><bpmn:loopCardinality xsi:type="bpmn:tFormalExpression">2</bpmn:loopCardinality>${behaviors}</bpmn:multiInstanceLoopCharacteristics></bpmn:task>`;
/** A `complexBehaviorDefinition` whose ImplicitThrowEvent holds `definitions`. */
const complexBehavior = (definitions: string): string =>
  `<bpmn:complexBehaviorDefinition id="CB"><bpmn:condition xsi:type="bpmn:tFormalExpression">\${true}</bpmn:condition><bpmn:event id="CE">${definitions}</bpmn:event></bpmn:complexBehaviorDefinition>`;
const forked = (attributes: string): string =>
  `<bpmn:parallelGateway id="G" ${attributes}/><bpmn:endEvent id="E1"/><bpmn:endEvent id="E2"/>${flow("F1", "G", "E1")}${flow("F2", "G", "E2")}`;
/** `forked`'s gateway marked Mixed, which `incoming` Tasks enter. */
const mixed = (incoming: number): string => forked(`gatewayDirection="Mixed"`) + Array.from({ length: incoming }, (_, index) =>
  `<bpmn:task id="A${String(index)}"/>${flow(`I${String(index)}`, `A${String(index)}`, "G")}`).join("");
/** A Task whose `ioSpecification` holds `sets` and no Data Input. */
const specified = (sets: string): string =>
  `<bpmn:task id="T"><bpmn:ioSpecification id="IO">${sets}<bpmn:outputSet id="OS"/></bpmn:ioSpecification></bpmn:task>`;
/** A Task with one Data Input `I`, its InputSet `inputSet`, and `associations`, beside a Data Object `DO`. */
const withData = (associations: string, inputSet = `<bpmn:inputSet id="IS"><bpmn:dataInputRefs>I</bpmn:dataInputRefs></bpmn:inputSet>`): string =>
  `<bpmn:dataObject id="DO"/><bpmn:task id="T"><bpmn:ioSpecification id="IO"><bpmn:dataInput id="I"/>${inputSet}<bpmn:outputSet id="OS"/></bpmn:ioSpecification>${associations}</bpmn:task>`;
const fill = `<bpmn:dataInputAssociation id="A"><bpmn:sourceRef>DO</bpmn:sourceRef><bpmn:targetRef>I</bpmn:targetRef></bpmn:dataInputAssociation>`;

const task = model(`<bpmn:task id="T"/>`);
const overlayWith = (fields: string): string => `{"kind":"bpmnSourceOverlay",${fields}"effectBindings":[],"inertAttributes":[]}`;
const overlayJson = overlayWith(`"id":"overlay","semanticProfile":"refusal-profile",`);
const overlayOf = (text: string, digest: string = sha256(bytesOf(text))): Partial<KernelSource> =>
  ({ overlay: { id: "overlay", sha256: digest, bytes: bytesOf(text) } });
const withOverlay = (text: string, digest?: string): Case => ({ xml: task, source: overlayOf(text, digest) });
/** An overlay of the selected id and profile holding `bindings` and `attributes`, with `extra` fields before them. */
const overlayHolding = (bindings: unknown[], attributes: unknown[] = [], extra = ""): Case => withOverlay(
  `{"kind":"bpmnSourceOverlay","id":"overlay","semanticProfile":"refusal-profile",${extra}"effectBindings":${JSON.stringify(bindings)},` +
  `"inertAttributes":${JSON.stringify(attributes)}}`);
const binding = (delegateExpression: string, implementation: string | null = null, operation = "get") =>
  ({ source: { implementation, delegateExpression }, descriptor: { protocol: "http", operation } });
const inert = (elementType: string, localName: string) =>
  ({ elementType, expandedName: { namespaceUri: "urn:example", localName } });
/** `count` distinct bindings in canonical order. */
const bindings = (count: number): unknown[] =>
  Array.from({ length: count }, (_, index) => binding(`\${d${String(index).padStart(3, "0")}}`));
/** A selected overlay whose artifact carries `id` and names the selection by the same `id`. */
const overlayIdentifiedAs = (id: string): KernelSource["overlay"] => {
  const bytes = bytesOf(overlayWith(`"id":${JSON.stringify(id)},"semanticProfile":"refusal-profile",`));
  return { id, sha256: sha256(bytes), bytes };
};

const boundaryOn = (cancelActivity: string): string =>
  model(`<bpmn:task id="T"/><bpmn:boundaryEvent id="B" attachedToRef="T" cancelActivity="${cancelActivity}">${timer()}</bpmn:boundaryEvent>`);

const foreignAttribute = (attribute: string): string => `<?xml version="1.0"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:x="urn:x" id="D" targetNamespace="urn:t"><bpmn:process id="P" isExecutable="true"><bpmn:task id="T" ${attribute}/></bpmn:process></bpmn:definitions>`;

const operation = `<bpmn:message id="M"/><bpmn:interface id="If" name="If"><bpmn:operation id="O" name="O"><bpmn:inMessageRef>M</bpmn:inMessageRef></bpmn:operation></bpmn:interface>`;
const timerDuration = `<bpmn:timeDuration xsi:type="bpmn:tFormalExpression">PT1S</bpmn:timeDuration>`;
const catching = (definition: string, roots = ""): string => model(`<bpmn:intermediateCatchEvent id="C">${definition}</bpmn:intermediateCatchEvent>`, roots);
const inputAssociation = (association: string, data = ""): string =>
  model(`<bpmn:property id="Prop"/><bpmn:dataObject id="Obj"/>${data}<bpmn:userTask id="U"><bpmn:ioSpecification><bpmn:dataInput id="I"/><bpmn:inputSet><bpmn:dataInputRefs>I</bpmn:dataInputRefs></bpmn:inputSet><bpmn:outputSet/></bpmn:ioSpecification>${association}</bpmn:userTask>`);

export const rows: readonly Row[] = [
  // Preservation of the source bytes.
  {
    code: "source.tooLarge",
    description: "a source over the byte limit",
    refused: { xml: task, source: { limits: { maxBytes: 10, parserDeadlineMs: 2_000 } } },
    control: { xml: task },
  },
  {
    code: "source.identityMismatch",
    description: "a source whose digest is not the one captured",
    refused: { xml: task, source: { expectedSha256: "0".repeat(64) } },
    control: { xml: task, source: { expectedSha256: sha256(bytesOf(task)) } },
  },
  {
    code: "source.encoding",
    description: "a source declaring an encoding other than UTF-8",
    evidence: "ISO-8859-1",
    refused: { xml: task.replace("UTF-8", "ISO-8859-1") },
    control: { xml: task },
  },
  {
    code: "source.encoding",
    description: "a source whose bytes are not valid UTF-8",
    evidence: "not valid UTF-8",
    refused: { xml: Uint8Array.from([...bytesOf("<bpmn:definitions>"), 0xff, 0xfe]) },
    control: { xml: task },
  },
  {
    code: "source.doctype",
    description: "a source with a DOCTYPE",
    refused: { xml: task.replace("?>", "?><!DOCTYPE bpmn>") },
    control: { xml: task },
  },
  {
    // The Definitions, the Process, the task, its extension elements, the block, the parameter and the 194 Lists.
    code: "source.depth",
    description: "a source nesting one element deeper than 200",
    evidence: "more than 200 levels",
    refused: { xml: parameterOn(`<camunda:inputParameter name="i">${"<camunda:list>".repeat(195)}${"</camunda:list>".repeat(195)}</camunda:inputParameter>`) },
    control: { xml: parameterOn(`<camunda:inputParameter name="i">${"<camunda:list>".repeat(194)}${"</camunda:list>".repeat(194)}</camunda:inputParameter>`) },
  },
  {
    // The importer and the reader both recurse; 5,000 levels are more than either's stack holds.
    code: "source.depth",
    description: "a source nesting 5,000 elements",
    refused: { xml: parameterOn(`<camunda:inputParameter name="i">${"<camunda:list>".repeat(5000)}${"</camunda:list>".repeat(5000)}</camunda:inputParameter>`) },
  },
  {
    // The importer skips such a declaration and reads on, so what stands behind it must not go uncounted.
    code: "parser.failure",
    description: "a source with a declaration whose quote never closes, before 1,200 levels",
    evidence: "never closes",
    refused: { xml: parameterOn(`<!x '><camunda:inputParameter name="i">${"<camunda:list>".repeat(1200)}${"</camunda:list>".repeat(1200)}</camunda:inputParameter>`) },
  },
  {
    code: "source.overlay",
    description: "an overlay whose digest is not the declared one",
    evidence: "digest mismatch",
    refused: withOverlay(overlayJson, "0".repeat(64)),
    control: withOverlay(overlayJson),
  },
  {
    code: "source.overlay",
    description: "an overlay that is not strict JSON",
    evidence: "not strict UTF-8 JSON",
    refused: withOverlay("{not json"),
    control: withOverlay(overlayJson),
  },
  {
    code: "source.overlay",
    description: "an overlay that is not a source overlay",
    evidence: "overlay contract",
    refused: withOverlay(`{"kind":"other","effectBindings":[],"inertAttributes":[]}`),
    control: withOverlay(overlayJson),
  },
  {
    code: "source.overlay",
    description: "an overlay with a property the overlay schema does not declare",
    evidence: "overlay contract",
    refused: overlayHolding([], [], `"note":"x",`),
    control: overlayHolding([]),
  },
  {
    code: "source.overlay",
    description: "an overlay binding with a property the overlay schema does not declare",
    evidence: "overlay contract",
    refused: overlayHolding([{ ...binding("${a}"), note: "x" }]),
    control: overlayHolding([binding("${a}")]),
  },
  {
    code: "source.overlay",
    description: "an overlay with more than 64 effect bindings",
    evidence: "overlay contract",
    refused: overlayHolding(bindings(65)),
    control: overlayHolding(bindings(64)),
  },
  {
    code: "source.overlay",
    description: "an overlay with an empty scalar string",
    evidence: "overlay contract",
    refused: overlayHolding([], [inert("", "attr")]),
    control: overlayHolding([], [inert("bpmn:Task", "attr")]),
  },
  {
    code: "source.overlay",
    description: "an overlay scalar string of more than 1,024 Unicode scalar values",
    evidence: "overlay contract",
    refused: overlayHolding([], [inert("t".repeat(1025), "attr")]),
    control: overlayHolding([], [inert("\u{1F600}".repeat(1024), "attr")]),
  },
  {
    code: "source.overlay",
    description: "an overlay binding one source twice",
    evidence: "duplicate",
    refused: overlayHolding([binding("${a}", null, "get"), binding("${a}", null, "post")]),
    control: overlayHolding([binding("${a}", null, "get"), binding("${b}", null, "post")]),
  },
  {
    code: "source.overlay",
    description: "an overlay listing one inert expanded name twice for one element type",
    evidence: "duplicate",
    refused: overlayHolding([], [inert("bpmn:Task", "attr"), inert("bpmn:Task", "attr")]),
    control: overlayHolding([], [inert("bpmn:Task", "attr"), inert("bpmn:UserTask", "attr")]),
  },
  {
    code: "source.overlay",
    description: "an overlay whose bindings are out of canonical order, a null implementation first",
    evidence: "canonical order",
    refused: overlayHolding([binding("${a}", "impl"), binding("${a}")]),
    control: overlayHolding([binding("${a}"), binding("${a}", "impl")]),
  },
  {
    code: "source.overlay",
    description: "an overlay whose inert attributes are out of Unicode-scalar order, which UTF-16 order would accept",
    evidence: "canonical order",
    refused: overlayHolding([], [inert("\u{1F600}", "attr"), inert("\uFF61", "attr")]),
    control: overlayHolding([], [inert("\uFF61", "attr"), inert("\u{1F600}", "attr")]),
  },
  {
    code: "source.overlay",
    description: "an overlay of more than 65,536 bytes",
    evidence: "exceeds 65536",
    refused: overlayHolding([], [], `"pad":"${"x".repeat(65_536)}",`),
    control: overlayHolding([]),
  },
  {
    code: "source.overlay",
    description: "an overlay authored for another semantic profile",
    evidence: "semanticProfile",
    refused: withOverlay(overlayWith(`"id":"overlay","semanticProfile":"other-profile",`)),
    control: withOverlay(overlayJson),
  },
  {
    code: "source.overlay",
    description: "an overlay that names no semantic profile",
    evidence: "semanticProfile",
    refused: withOverlay(overlayWith(`"id":"overlay",`)),
    control: withOverlay(overlayJson),
  },
  {
    code: "source.overlay",
    description: "an overlay without an id",
    evidence: "overlay id",
    refused: withOverlay(overlayWith(`"semanticProfile":"refusal-profile",`)),
    control: withOverlay(overlayJson),
  },
  {
    code: "source.overlay",
    description: "an overlay whose id is longer than 256 Unicode scalar values",
    evidence: "overlay id",
    refused: { xml: task, source: { overlay: overlayIdentifiedAs("🚀".repeat(257)) } },
    control: { xml: task, source: { overlay: overlayIdentifiedAs("🚀".repeat(256)) } },
  },
  {
    code: "source.overlay",
    description: "an overlay whose id is not the selected overlay's",
    evidence: "overlay id",
    refused: withOverlay(overlayWith(`"id":"another-overlay","semanticProfile":"refusal-profile",`)),
    control: withOverlay(overlayJson),
  },
  {
    code: "source.ambiguousBoolean",
    description: "a boolean attribute written as 1, which moddle would read as false",
    refused: { xml: boundaryOn("1") },
    control: { xml: boundaryOn("false") },
  },
  {
    code: "source.containmentCardinality",
    description: "a Timer with two durations, of which moddle keeps one",
    refused: { xml: catching(timer().replace("</bpmn:timerEventDefinition>",
      `<bpmn:timeDuration xsi:type="bpmn:tFormalExpression">PT2S</bpmn:timeDuration></bpmn:timerEventDefinition>`)) },
    control: { xml: catching(timer()) },
  },
  // Parsing.
  {
    code: "parser.failure",
    description: "a source that is not well-formed XML",
    refused: { xml: `<?xml version="1.0"?><bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL"` },
    control: { xml: task },
  },
  {
    code: "parser.warning",
    description: "an element moddle does not know",
    refused: { xml: model(`<bpmn:unknownThing id="T"/>`) },
    control: { xml: task },
  },
  {
    code: "parser.warning",
    description: "a duplicate identifier, which moddle reports before the reader scans identifiers",
    evidence: "duplicate ID",
    refused: { xml: model(`<bpmn:task id="T"/><bpmn:task id="T"/>`) },
    control: { xml: model(`<bpmn:task id="T"/><bpmn:task id="U"/>`) },
  },
  // Structure of the source.
  {
    code: "source.noProcess",
    description: "Definitions without a Process",
    refused: { xml: `<?xml version="1.0"?><bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" id="D" targetNamespace="urn:t"/>` },
    control: { xml: task },
  },
  {
    code: "source.missingId",
    description: "a flow element without an identifier",
    refused: { xml: model(`<bpmn:task/>`) },
    control: { xml: task },
  },
  {
    code: "source.reference",
    description: "a message reference that resolves to a Signal",
    refused: { xml: model(`<bpmn:startEvent id="S"><bpmn:messageEventDefinition messageRef="Sg"/></bpmn:startEvent>`, `<bpmn:signal id="Sg"/>`) },
    control: { xml: model(`<bpmn:startEvent id="S"><bpmn:messageEventDefinition messageRef="Sg"/></bpmn:startEvent>`, `<bpmn:message id="Sg"/>`) },
  },
  {
    code: "source.schema",
    description: "an operationRef written as an attribute, which the BPMN 2.0.2 XSD declares a child element",
    evidence: "operationRef",
    refused: { xml: catching(`<bpmn:messageEventDefinition messageRef="M" operationRef="O"/>`, operation) },
    control: { xml: catching(`<bpmn:messageEventDefinition messageRef="M"><bpmn:operationRef>O</bpmn:operationRef></bpmn:messageEventDefinition>`, operation) },
  },
  {
    code: "source.schema",
    description: "a Conditional definition without the condition the BPMN 2.0.2 XSD requires",
    evidence: "required child",
    refused: { xml: catching(`<bpmn:conditionalEventDefinition/>`) },
    control: {
      xml: catching(`<bpmn:conditionalEventDefinition><bpmn:condition xsi:type="bpmn:tFormalExpression">true</bpmn:condition></bpmn:conditionalEventDefinition>`),
    },
  },
  // Unknown or unrepresentable source.
  {
    code: "reader.unknownElement",
    description: "a flow element of a type with no IL shape",
    refused: { xml: model(`<bpmn:complexGateway id="G"/>`) },
    control: { xml: model(`<bpmn:exclusiveGateway id="G"/>`) },
  },
  {
    code: "reader.unknownAttributeValue",
    description: "a decision result mapping the reader does not know",
    refused: { xml: model(`<bpmn:businessRuleTask id="R" camunda:decisionRef="d" camunda:mapDecisionResult="other"/>`) },
    control: { xml: model(`<bpmn:businessRuleTask id="R" camunda:decisionRef="d" camunda:mapDecisionResult="singleEntry"/>`) },
  },
  {
    // Defect (A1 census, found 2026-12-07): the copy read as one of the variable named `undefined`.
    code: "reader.unknownAttributeValue",
    description: "a camunda:in copy with neither source nor sourceExpression",
    evidence: "without a source",
    refused: { xml: calling(`<camunda:in target="t"/>`) },
    control: { xml: calling(`<camunda:in source="s" target="t"/>`) },
  },
  {
    code: "reader.unknownAttributeValue",
    description: "a camunda:out copy with neither source nor sourceExpression",
    evidence: "without a source",
    refused: { xml: calling(`<camunda:out target="t"/>`) },
    control: { xml: calling(`<camunda:out sourceExpression="\${s}" target="t"/>`) },
  },
  {
    // Defect (A1 census, found 2026-12-07): the parameter read as one targeting the variable named `undefined`.
    code: "reader.unknownAttributeValue",
    description: "a camunda:inputParameter without a name",
    evidence: "without a name",
    refused: { xml: parameterOn(`<camunda:inputParameter>1</camunda:inputParameter>`) },
    control: { xml: parameterOn(`<camunda:inputParameter name="a">1</camunda:inputParameter>`) },
  },
  {
    // `BpmnParseUtil.java:121`, `:140` read an empty name as none.
    code: "reader.unknownAttributeValue",
    description: "a camunda:outputParameter with an empty name",
    evidence: "without a name",
    refused: { xml: parameterOn(`<camunda:outputParameter name="">1</camunda:outputParameter>`) },
    control: { xml: parameterOn(`<camunda:outputParameter name="a">1</camunda:outputParameter>`) },
  },
  {
    code: "reader.unknownExtension",
    description: "an extension element outside the BPMN and CIB namespaces",
    refused: { xml: model(`<bpmn:task id="T"><bpmn:extensionElements><x:foo xmlns:x="urn:x"/></bpmn:extensionElements></bpmn:task>`) },
    control: { xml: task },
  },
  {
    code: "source.schema",
    description: "a Data Association without the target the BPMN 2.0.2 XSD requires",
    evidence: "required child",
    refused: { xml: inputAssociation(`<bpmn:dataInputAssociation><bpmn:sourceRef>Prop</bpmn:sourceRef></bpmn:dataInputAssociation>`) },
    control: {
      xml: inputAssociation(`<bpmn:dataInputAssociation><bpmn:sourceRef>Prop</bpmn:sourceRef><bpmn:targetRef>I</bpmn:targetRef></bpmn:dataInputAssociation>`),
    },
  },
  {
    code: "reader.unknownProperty",
    description: "a Task starting only after two tokens arrive, a start quantity the IL cannot carry",
    evidence: "startQuantity",
    refused: { xml: model(`<bpmn:task id="T" startQuantity="2"/>`) },
    control: { xml: model(`<bpmn:task id="T" startQuantity="1"/>`) },
  },
  {
    // CIB reads a potential owner's assignment as candidates and a human performer's as the assignee
    // (`BpmnParse.java:2890-2938`); the IL has no field for either (CIB-LIM-0101).
    code: "reader.unknownProperty",
    description: "a User Task with a potential owner, a resource role the IL cannot carry",
    evidence: "resources",
    refused: { xml: model(`<bpmn:userTask id="T"><bpmn:potentialOwner id="O"/></bpmn:userTask>`) },
    control: { xml: model(`<bpmn:userTask id="T"/>`) },
  },
  {
    code: "reader.unknownProperty",
    description: "a User Task with a human performer whose assignment CIB reads as the task's assignee",
    evidence: "resources",
    refused: { xml: model(`<bpmn:userTask id="T"><bpmn:humanPerformer id="H"><bpmn:resourceAssignmentExpression id="A">
      <bpmn:formalExpression>ann</bpmn:formalExpression></bpmn:resourceAssignmentExpression></bpmn:humanPerformer></bpmn:userTask>`) },
    control: { xml: model(`<bpmn:userTask id="T" camunda:assignee="ann"/>`) },
  },
  {
    // The bare Property Camunda Modeler's input arrow needs is refused without CIB-LIM-0202; `kernel-reader-drawn-data.test.ts`
    // holds the relation's reading and the forms it refuses as well.
    code: "reader.unknownProperty",
    description: "a User Task's Property, which only a profile relation lets the reader carry",
    evidence: "UserTask.properties",
    refused: { xml: model(`<bpmn:userTask id="T"><bpmn:property id="TP" name="__targetRef_placeholder"/></bpmn:userTask>`) },
    control: { xml: model(`<bpmn:userTask id="T"/>`) },
  },
  {
    // BPMN 2.0.2 Table 10.55; a limited Data Store without a capacity states no bound and is inert (CIB-AGR-0041).
    code: "reader.unknownProperty",
    description: "a Data Store with a capacity, a bound the IL cannot carry",
    evidence: "DataStore.capacity",
    refused: { xml: model(`<bpmn:task id="T"/>`, `<bpmn:dataStore id="DS" capacity="3" isUnlimited="false"/>`) },
    control: { xml: model(`<bpmn:task id="T"/>`, `<bpmn:dataStore id="DS" isUnlimited="false"/>`) },
  },
  {
    code: "reader.unknownProperty",
    description: "a complex behavior's thrown Event with a definition, which no IL field carries",
    evidence: "ImplicitThrowEvent.eventDefinitions",
    refused: { xml: model(looped(`behavior="Complex"`, complexBehavior(`<bpmn:signalEventDefinition id="SD"/>`))) },
    control: { xml: model(looped(`behavior="Complex"`, complexBehavior(""))) },
  },
  {
    code: "source.flowIncidence",
    description: "an outgoing list naming a Sequence Flow that leaves another node",
    refused: { xml: model(`<bpmn:startEvent id="S"><bpmn:outgoing>F2</bpmn:outgoing></bpmn:startEvent><bpmn:endEvent id="E"/><bpmn:endEvent id="E2"/>${flow("F", "S", "E")}<bpmn:startEvent id="S2"/>${flow("F2", "S2", "E2")}`) },
    control: { xml: model(`<bpmn:startEvent id="S"><bpmn:outgoing>F</bpmn:outgoing></bpmn:startEvent><bpmn:endEvent id="E"/><bpmn:endEvent id="E2"/>${flow("F", "S", "E")}<bpmn:startEvent id="S2"/>${flow("F2", "S2", "E2")}`) },
  },
  {
    code: "source.gatewayDirection",
    description: "a Converging gateway with two outgoing Sequence Flows",
    refused: { xml: model(forked(`gatewayDirection="Converging"`)) },
    control: { xml: model(forked(`gatewayDirection="Diverging"`)) },
  },
  {
    // BPMN 2.0.2 §10.6.1 (`BPMN-2.0.2.md:8729`); pinned CIB never reads the direction (CIB-LIM-0069).
    code: "source.gatewayDirection",
    description: "a Mixed gateway with one incoming Sequence Flow",
    refused: { xml: model(mixed(1)) },
    control: { xml: model(mixed(2)) },
  },
  {
    code: "source.gatewayDirection",
    description: "a Mixed gateway with no incoming Sequence Flow",
    refused: { xml: model(forked(`gatewayDirection="Mixed"`)) },
    control: { xml: model(forked(`gatewayDirection="Unspecified"`)) },
  },
  {
    code: "source.dataSets",
    description: "an ioSpecification with two InputSets, alternatives the IL cannot select between",
    refused: { xml: model(specified(`<bpmn:inputSet id="IS"/><bpmn:inputSet id="IS2"/>`)) },
    control: { xml: model(specified(`<bpmn:inputSet id="IS"/>`)) },
  },
  {
    code: "source.dataSets",
    description: "an InputSet that leaves out a Data Input of its ioSpecification",
    refused: { xml: model(withData(fill, `<bpmn:inputSet id="IS"/>`)) },
    control: { xml: model(withData(fill)) },
  },
  {
    code: "source.dataSets",
    description: "an optional Data Input",
    refused: { xml: model(withData(fill, `<bpmn:inputSet id="IS"><bpmn:dataInputRefs>I</bpmn:dataInputRefs><bpmn:optionalInputRefs>I</bpmn:optionalInputRefs></bpmn:inputSet>`)) },
    control: { xml: model(withData(fill)) },
  },
  {
    // `kernel-reader-association-ends.test.ts` holds every own end the reader accepts and refuses.
    code: "source.dataAssociationEnd",
    description: "a Data Input Association into an item that is not its Activity's own",
    evidence: "dataInputAssociation.targetRef O2 is no item its element fills",
    refused: { xml: model(`${withData(fill.replace("<bpmn:targetRef>I<", "<bpmn:targetRef>O2<"))}<bpmn:dataObject id="O2"/>`) },
    control: { xml: model(`${withData(fill)}<bpmn:dataObject id="O2"/>`) },
  },
  {
    // An Operation beside another Message is retained for the profile's inert table (CIB-LIM-0100); a definition without
    // an identifier cannot be named by admission's refusal.
    code: "reader.unknownProperty",
    description: "an Operation whose input is not its catch's Message, on a definition without an identifier",
    evidence: "MessageEventDefinition.operationRef",
    refused: { xml: catching(`<bpmn:messageEventDefinition messageRef="N"><bpmn:operationRef>O</bpmn:operationRef></bpmn:messageEventDefinition>`,
      `${operation}<bpmn:message id="N"/>`) },
    control: { xml: catching(`<bpmn:messageEventDefinition messageRef="M"><bpmn:operationRef>O</bpmn:operationRef></bpmn:messageEventDefinition>`,
      `${operation}<bpmn:message id="N"/>`) },
  },
  {
    // A retained reference is checked as a read one is: Table 8.66 types an Operation's errors as Errors (CIB-LIM-0120).
    code: "source.reference",
    description: "an Operation's error naming a Message",
    evidence: "bpmn:Operation.errorRef names no bpmn:Error",
    refused: { xml: model("", operation.replace("</bpmn:inMessageRef>", "</bpmn:inMessageRef><bpmn:errorRef>M</bpmn:errorRef>")) },
    control: { xml: model("", operation.replace("</bpmn:inMessageRef>", "</bpmn:inMessageRef><bpmn:errorRef>Err</bpmn:errorRef>") +
      `<bpmn:error id="Err" errorCode="e"/>`) },
  },
  {
    code: "source.emptyInputOutput",
    description: "an empty camunda:inputOutput, which CIB makes a variable scope and the IL cannot mark",
    refused: { xml: parameterOn("") },
    control: { xml: parameterOn(`<camunda:inputParameter name="a">b</camunda:inputParameter>`) },
  },
  {
    // Whether an empty code is a code or none BPMN 2.0.2 leaves open (Tables 8.41, 8.42); CIB-INT-0097 reads it.
    code: "source.emptyCode",
    description: "an empty Error code an Error End names, under a profile not reading empty codes",
    evidence: "bpmn:Error.errorCode",
    refused: { xml: model(`<bpmn:endEvent id="E"><bpmn:errorEventDefinition errorRef="Err"/></bpmn:endEvent>`, `<bpmn:error id="Err" errorCode=""/>`) },
    control: { xml: model(`<bpmn:endEvent id="E"><bpmn:errorEventDefinition errorRef="Err"/></bpmn:endEvent>`, `<bpmn:error id="Err" errorCode="e"/>`) },
  },
  {
    code: "source.emptyCode",
    description: "an empty Escalation code a catch names, under a profile not reading empty codes",
    evidence: "bpmn:Escalation.escalationCode",
    refused: { xml: catching(`<bpmn:escalationEventDefinition escalationRef="Esc"/>`, `<bpmn:escalation id="Esc" escalationCode=""/>`) },
    control: { xml: catching(`<bpmn:escalationEventDefinition escalationRef="Esc"/>`, `<bpmn:escalation id="Esc"/>`) },
  },
  {
    code: "source.extensionAlias",
    description: "an assignee in both the Camunda and the Activiti namespace, of which CIB reads only the Camunda one",
    refused: { xml: activitiModel(`<bpmn:userTask id="T" camunda:assignee="ann" activiti:assignee="bob"/>`), relations: [activitiAlias] },
    control: { xml: activitiModel(`<bpmn:userTask id="T" activiti:assignee="bob"/>`), relations: [activitiAlias] },
  },
];

const camundaUri = "http://camunda.org/schema/1.0/bpmn";
const activitiUri = "http://activiti.org/bpmn";
const bpmnUri = "http://www.omg.org/spec/BPMN/20100524/MODEL";
const retainedRows: ReadonlyArray<Readonly<{ description: string; source: Case; retained: ReadonlyArray<unknown> }>> = [
  {
    description: "an attribute outside the BPMN and CIB namespaces",
    source: { xml: foreignAttribute(`x:a="1"`) },
    retained: [{ name: { namespace: "urn:x", localName: "a" }, elementType: "bpmn:Task", element: "T", form: "attribute" }],
  },
  {
    description: "a CIB attribute the IL has no field for",
    source: { xml: model(`<bpmn:userTask id="T" camunda:formHandlerClass="x.Y"/>`) },
    retained: [{ name: { namespace: camundaUri, localName: "formHandlerClass" }, elementType: "bpmn:UserTask", element: "T", form: "attribute" }],
  },
  {
    description: "a process's CIB history configuration",
    source: { xml: model("").replace('<bpmn:process id="P"', '<bpmn:process id="P" camunda:historyTimeToLive="180"') },
    retained: [{ name: { namespace: camundaUri, localName: "historyTimeToLive" }, elementType: "bpmn:Process", element: "P", form: "attribute" }],
  },
  {
    description: "an Activiti attribute under a profile not selecting CIB-EXT-0051, where the namespace is foreign",
    source: { xml: activitiModel(`<bpmn:userTask id="T" activiti:assignee="bob"/>`) },
    retained: [{ name: { namespace: activitiUri, localName: "assignee" }, elementType: "bpmn:UserTask", element: "T", form: "attribute" }],
  },
  {
    description: "an Activiti attribute the IL has no field for, read under its Camunda name where the profile selects CIB-EXT-0051",
    source: { xml: activitiModel(`<bpmn:userTask id="T" activiti:formHandlerClass="x.Y"/>`), relations: [activitiAlias] },
    retained: [{ name: { namespace: camundaUri, localName: "formHandlerClass" }, elementType: "bpmn:UserTask", element: "T", form: "attribute" }],
  },
  {
    // BPMN 2.0.2 Table 10.13; carried for the profile's inert table as AD6 carries a standard property CIB ignores
    // (CIB-LIM-0097); the declared default `##unspecified` carries no information and is not retained.
    description: "a User Task's implementation technology, a standard property the IL has no field for",
    source: { xml: model(`<bpmn:userTask id="T" implementation="##WebService"/><bpmn:userTask id="U" implementation="##unspecified"/>`) },
    retained: [{ name: { namespace: bpmnUri, localName: "implementation" }, elementType: "bpmn:UserTask", element: "T", form: "attribute" }],
  },
  {
    // BPMN 2.0.2 Table 8.66: an Operation consumes its input Message; another Message beside it, its output included,
    // has no reviewed reading (CIB-LIM-0100).
    description: "an Operation whose input is not the Message its catch, Receive Task, Send Task or throw names",
    source: { xml: model(`<bpmn:intermediateCatchEvent id="C"><bpmn:messageEventDefinition id="CD" messageRef="N"><bpmn:operationRef>O</bpmn:operationRef></bpmn:messageEventDefinition></bpmn:intermediateCatchEvent>
      <bpmn:receiveTask id="R" messageRef="N" operationRef="O"/><bpmn:sendTask id="S" messageRef="N" operationRef="O"/>
      <bpmn:intermediateThrowEvent id="T"><bpmn:messageEventDefinition id="TD" messageRef="N"><bpmn:operationRef>O</bpmn:operationRef></bpmn:messageEventDefinition></bpmn:intermediateThrowEvent>`,
    `${operation.replace("</bpmn:inMessageRef>", "</bpmn:inMessageRef><bpmn:outMessageRef>N</bpmn:outMessageRef>")}<bpmn:message id="N"/>`) },
    retained: [
      { name: { namespace: bpmnUri, localName: "operationRef" }, elementType: "bpmn:MessageEventDefinition", element: "CD", form: "attribute" },
      { name: { namespace: bpmnUri, localName: "operationRef" }, elementType: "bpmn:ReceiveTask", element: "R", form: "attribute" },
      { name: { namespace: bpmnUri, localName: "operationRef" }, elementType: "bpmn:SendTask", element: "S", form: "attribute" },
      { name: { namespace: bpmnUri, localName: "operationRef" }, elementType: "bpmn:MessageEventDefinition", element: "TD", form: "attribute" },
    ],
  },
  {
    description: "nothing of an Operation whose input is the Message its catch, Receive Task, Send Task or throw names",
    source: { xml: model(`<bpmn:intermediateCatchEvent id="C"><bpmn:messageEventDefinition id="CD" messageRef="M"><bpmn:operationRef>O</bpmn:operationRef></bpmn:messageEventDefinition></bpmn:intermediateCatchEvent>
      <bpmn:receiveTask id="R" messageRef="M" operationRef="O"/><bpmn:sendTask id="S" messageRef="M" operationRef="O"/><bpmn:receiveTask id="A" operationRef="O"/>
      <bpmn:intermediateThrowEvent id="T"><bpmn:messageEventDefinition id="TD" messageRef="M"><bpmn:operationRef>O</bpmn:operationRef></bpmn:messageEventDefinition></bpmn:intermediateThrowEvent>`,
    operation) },
    retained: [],
  },
  {
    // CIB runs the decision and reads no BPMN `implementation` (CIB-LIM-0097); Table 10.11 names the technology there.
    description: "a decision task's implementation technology, which its decision reference leaves unread",
    source: { xml: model(`<bpmn:businessRuleTask id="T" implementation="urn:x" camunda:decisionRef="d"/>`) },
    retained: [{ name: { namespace: bpmnUri, localName: "implementation" }, elementType: "bpmn:BusinessRuleTask", element: "T", form: "attribute" }],
  },
  {
    // The technology is half of the binding source a lookup compares (`boundBy`), so a key that no binding matched read
    // it; the Operation no binding source names.
    description: "a task's Operation beside the CIB implementation that keys it, and none of its technology",
    source: { xml: model(`<bpmn:serviceTask id="T" implementation="urn:x" operationRef="O" camunda:class="x.Y"/>
      <bpmn:sendTask id="S" implementation="urn:x" camunda:delegateExpression="\${d}"/>
      <bpmn:businessRuleTask id="R" implementation="urn:x" camunda:class="x.Y"/>`, operation) },
    retained: [
      { name: { namespace: bpmnUri, localName: "operationRef" }, elementType: "bpmn:ServiceTask", element: "T", form: "attribute" },
    ],
  },
  {
    description: "a Service Task's Operation beside the binding that selects its effect, which matches on the technology alone",
    source: { xml: model(`<bpmn:serviceTask id="T" implementation="urn:bpmn-lean:effect:compensation-single-effect-v1" operationRef="O"/>`, operation) },
    retained: [{ name: { namespace: bpmnUri, localName: "operationRef" }, elementType: "bpmn:ServiceTask", element: "T", form: "attribute" }],
  },
  {
    // The control: without a CIB implementation the technology is the effect's protocol and the Operation its operation.
    description: "nothing of a Service Task whose BPMN implementation and Operation select its effect",
    source: { xml: model(`<bpmn:serviceTask id="T" implementation="urn:x" operationRef="O"/>`, operation) },
    retained: [],
  },
  {
    // BPMN 2.0.2 Table 8.66: the Errors an Operation may return, which the IL has no field for (CIB-LIM-0120).
    description: "an Operation's declaration of the Errors it may return",
    source: { xml: model("", operation.replace("</bpmn:inMessageRef>", "</bpmn:inMessageRef><bpmn:errorRef>Err</bpmn:errorRef>") +
      `<bpmn:error id="Err" errorCode="e"/>`) },
    retained: [{ name: { namespace: bpmnUri, localName: "errorRef" }, elementType: "bpmn:Operation", element: "O", form: "attribute" }],
  },
  {
    description: "an Activiti extension element under a profile not selecting CIB-EXT-0051, retained whole",
    source: { xml: activitiModel(`<bpmn:userTask id="T"><bpmn:extensionElements><activiti:formData><activiti:formField id="route" type="string"/></activiti:formData></bpmn:extensionElements></bpmn:userTask>`) },
    retained: [{ name: { namespace: activitiUri, localName: "formData" }, elementType: "bpmn:UserTask", element: "T", form: "element" }],
  },
];

for (const row of retainedRows) {
  test(`${row.description} is retained for admission, never dropped`, async () => {
    const result = await read(row.source);
    assert.ok(result.kind === "read", JSON.stringify(result));
    assert.deepEqual((result.program as { retainedExtensions: unknown }).retainedExtensions, row.retained);
  });
}

test("an Activiti extension element the profile reads under CIB-EXT-0051 is consumed, not retained", async () => {
  const result = await read({
    xml: activitiModel(`<bpmn:userTask id="T"><bpmn:extensionElements><activiti:formData><activiti:formField id="route" type="string"/></activiti:formData></bpmn:extensionElements></bpmn:userTask>`),
    relations: [activitiAlias],
  });
  assert.ok(result.kind === "read", JSON.stringify(result));
  assert.deepEqual((result.program as { retainedExtensions: unknown }).retainedExtensions, []);
});

test("an overlay declares a foreign attribute inert only on the element type it names", async () => {
  const xml = model(`<bpmn:task id="T" x:attr="1" xmlns:x="urn:example"/>`);
  const holding = (elementType: string): Case => ({ ...overlayHolding([], [inert(elementType, "attr")]), xml });
  const retained = async (source: Case): Promise<unknown> => {
    const result = await read(source);
    assert.ok(result.kind === "read", JSON.stringify(result));
    return (result.program as unknown as { retainedExtensions: ReadonlyArray<{ elementType: string }> }).retainedExtensions
      .map((entry) => entry.elementType);
  };
  assert.deepEqual(await retained(holding("bpmn:Task")), []);
  assert.deepEqual(await retained(holding("bpmn:UserTask")), ["bpmn:Task"]);
});

test("an overlay inert attribute in a namespace the profile classifies is refused as source.overlay", async () => {
  for (const namespaceUri of ["http://www.omg.org/spec/BPMN/20100524/MODEL", "http://camunda.org/schema/1.0/bpmn", "http://activiti.org/bpmn"]) {
    const result = await read(overlayHolding([], [{ elementType: "bpmn:Process", expandedName: { namespaceUri, localName: "historyTimeToLive" } }]));
    assert.deepEqual(result.kind === "refused" && result.code, "source.overlay", namespaceUri);
  }
});

test("a foreign attribute on an element without an identifier, which no admission refusal could name, is refused as reader.unknownAttribute", async () => {
  const timer = (attribute: string): Case =>
    ({ xml: catching(`<bpmn:timerEventDefinition xmlns:x="urn:x"${attribute}>${timerDuration}</bpmn:timerEventDefinition>`) });
  const result = await read(timer(` x:a="1"`));
  assert.deepEqual(result.kind === "refused" && [result.code, result.evidence], ["reader.unknownAttribute", "x:a"]);
  assert.equal((await read(timer(""))).kind, "read");
});

test("an extension on an element without an identifier, which no admission refusal could name, stays a reader refusal", async () => {
  const result = await read({ xml: catching(`<bpmn:timerEventDefinition camunda:jobPriority="5">${timerDuration}</bpmn:timerEventDefinition>`) });
  assert.deepEqual(result.kind === "refused" && [result.code, result.evidence], ["reader.unknownExtension", "camunda:jobPriority"]);
});

for (const row of rows) {
  test(`${row.description} is refused as ${row.code}`, async () => {
    const result = await read(row.refused);
    assert.ok(result.kind === "refused", JSON.stringify(result));
    assert.equal(result.code, row.code, result.evidence);
    if (row.evidence !== undefined) assert.ok(result.evidence.includes(row.evidence), result.evidence);
    if (row.control !== undefined) {
      const control = await read(row.control);
      assert.equal(control.kind, "read", `the control source is read: ${JSON.stringify(control)}`);
    }
  });
}

test("an external Service Task's topic is its handler key, and one without a topic reads as no operation", async () => {
  // `topic` selects nothing in CIB (`BpmnParse#isServiceTaskLike`, :4763-4771); it is the external implementation's
  // parameter (`:2558`), which OD1 makes the handler key; CIB refuses deploying an external task without one (`:2471-2473`).
  const task = (topic: string): string => model(`<bpmn:startEvent id="S"/><bpmn:serviceTask id="T" camunda:type="external"${topic}/>` +
    `<bpmn:endEvent id="E"/>${flow("f1", "S", "T")}${flow("f2", "T", "E")}`);
  const without = await read({ xml: task("") });
  const with_ = await read({ xml: task(` camunda:topic="t"`) });
  assert.equal(without.kind, "read", JSON.stringify(without));
  assert.equal(with_.kind, "read", JSON.stringify(with_));
  const operation = (read: KernelRead): unknown => read.kind === "read" &&
    ((read.program as unknown as { elements: ReadonlyArray<{ activity?: { header: { id: string }; payload: { work: { service: { payload: { operation: string } } } } } }> })
      .elements.find((entry) => entry.activity?.header.id === "T")?.activity?.payload.work.service.payload.operation);
  assert.deepEqual([operation(without), operation(with_)], ["", "t"]);
  const mail = await read({ xml: task(` camunda:topic="t"`).replace(`camunda:type="external"`, `camunda:type="mail"`) });
  assert.deepEqual(mail.kind === "read" && (mail.program as { retainedExtensions: unknown }).retainedExtensions, [{
    name: { namespace: "http://camunda.org/schema/1.0/bpmn", localName: "topic" }, elementType: "bpmn:ServiceTask", element: "T",
    form: "attribute",
  }]);
});

test("a text that looks like a comment hides no element from the count of single children, and costs no more than its length", async () => {
  const quoting = (text: string, body: string): string => model(`<bpmn:documentation><![CDATA[${text}]]></bpmn:documentation>${body}`);
  const doubled = timer().replace("</bpmn:timerEventDefinition>",
    `<bpmn:timeDuration xsi:type="bpmn:tFormalExpression">PT2S</bpmn:timeDuration></bpmn:timerEventDefinition>`);
  const waiting = (definition: string): string => `<bpmn:startEvent id="S"/><bpmn:intermediateCatchEvent id="C">${definition}</bpmn:intermediateCatchEvent><!-- a real one -->`;
  assert.equal((await read({ xml: quoting("<!-- ", waiting(timer())) })).kind, "read");
  const refused = await read({ xml: quoting("<!-- ", waiting(doubled)) });
  assert.equal(refused.kind === "refused" && refused.code, "source.containmentCardinality");
  const before = process.cpuUsage();
  assert.equal((await read({ xml: quoting("<!--".repeat(40_000), waiting(timer())) })).kind, "read");
  // 160 KB took 2.6 s when each of them looked for its end (2026-12-28); the walk over the tags takes a few milliseconds.
  assert.ok(process.cpuUsage(before).user < 1_000_000);
});
