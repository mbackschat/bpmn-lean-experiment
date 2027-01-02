import { asElement, asElementArray, localNameOf, readNamespaceUriForPrefix } from "../moddle-graph.js";
import type { ElementRecord } from "../moddle-graph.js";
import { bpmnNamespace, camundaNamespace, compareIds } from "./wire.js";
import type { DeploymentForm, KernelJson } from "./wire.js";

/** Stable refusal codes of the reader: parse, preservation and unknown or unrepresentable source shapes only. */
export enum ReadRefusalCode {
  SourceTooLarge = "source.tooLarge",
  SourceIdentityMismatch = "source.identityMismatch",
  SourceEncoding = "source.encoding",
  SourceDoctype = "source.doctype",
  SourceOverlay = "source.overlay",
  SourceAmbiguousBoolean = "source.ambiguousBoolean",
  SourceContainmentCardinality = "source.containmentCardinality",
  /** Elements nested deeper than `sourceDepthLimit` (`depth.ts`). */
  SourceDepth = "source.depth",
  /** A JUEL text nested deeper than its parser reads (`juel.ts`). */
  SourceExpressionDepth = "source.expressionDepth",
  SourceNoProcess = "source.noProcess",
  SourceMissingId = "source.missingId",
  SourceReference = "source.reference",
  SourceSchema = "source.schema",
  SourceLoopBodyWhitespace = "source.loopBodyWhitespace",
  /** A flow node's `incoming` or `outgoing` list that disagrees with the Sequence Flows' ends (`containment.ts`). */
  SourceFlowIncidence = "source.flowIncidence",
  /** One extension name carried in both the Camunda and the Activiti namespace (CIB-EXT-0051). */
  SourceExtensionAlias = "source.extensionAlias",
  /** A gateway direction its own Sequence Flows contradict (`containment.ts`). */
  SourceGatewayDirection = "source.gatewayDirection",
  /** An InputSet or OutputSet structure other than one set holding every required Data Input or Output. */
  SourceDataSets = "source.dataSets",
  /** A Data Association that connects no item of its own Activity or Event with one of a Scope around it (`association-ends.ts`). */
  SourceDataAssociationEnd = "source.dataAssociationEnd",
  /** An Error's or Escalation's empty code an Event names, under a profile not selecting `EmptyCodeReading` (`events.ts`). */
  SourceEmptyCode = "source.emptyCode",
  /** A `camunda:inputOutput` without a parameter, whose presence alone CIB reads and the IL has no field for (`data.ts`). */
  SourceEmptyInputOutput = "source.emptyInputOutput",
  /** A default output of a decision table, which DMN gives a meaning and CIB none (`decision.ts`). */
  SourceDefaultOutputEntry = "source.defaultOutputEntry",
  /** Two DMN files with one `definitions` id, each with more than one decision (`decision.ts`). */
  SourceDuplicateDefinitionsId = "source.duplicateDefinitionsId",
  ParserFailure = "parser.failure",
  ParserWarning = "parser.warning",
  UnknownElement = "reader.unknownElement",
  UnknownAttribute = "reader.unknownAttribute",
  UnknownAttributeValue = "reader.unknownAttributeValue",
  UnknownExtension = "reader.unknownExtension",
  /** A standard property present on an element whose classification refuses it (`classification.ts`, AD6). */
  UnknownProperty = "reader.unknownProperty",
  DecisionSchema = "decision.schema",
}

export class ReadRefusal extends Error {
  constructor(
    readonly code: ReadRefusalCode,
    readonly element: string | null,
    readonly evidence: string,
  ) {
    super(`${code}: ${evidence}`);
  }
}

/**
 * `text` as a refusal quotes it, at most `length` letters: a longer one keeps its beginning and its end, by which its author
 * finds it. A file names things as long as it likes, and one refusal may name the same thing for each of its rules.
 */
export function shortened(text: string, length = 80): string {
  if (text.length <= length) return text;
  const end = Math.floor((length - 3) * 0.35);
  // A cut inside a surrogate pair would leave half a letter.
  return `${text.slice(0, length - 3 - end)}...${text.slice(-end)}`.toWellFormed();
}

/**
 * Something an accepted source holds that the program does not carry and its author must be told. `element` is the id of
 * the BPMN element concerned and `detail` the id of what the notice is about: for an ignored data arrow the item at its far
 * end, the source of one into the element and the target of one out of it, since BPMN lets the association itself have no
 * id (`drawn-data.ts`), for a decision's unchecked lists of allowed values the first input or output with one, and for a
 * loop's output collection that no repetition fills that list, at the loop and at each step that names it
 * (`output-collection.ts`). For a retry cycle that counts for nothing, at a Manual Task or where its Activity or loop is not
 * asynchronous, `detail` is the cycle's text; at a Sub-Process or Call Activity, whose work is that of the steps inside, the
 * code is one of its own (`build.ts`), and another where the cycle counts for its own job but not for that work. For the Process
 * that the version is named after, if its days of history cannot be read (`history-time-to-live.ts`), `detail` is the value between quotation
 * marks, since it can be empty, and after its attribute's name where the profile does not read that name. A further notice has in
 * `detail` what other Processes of the file say of their days, which count nowhere, if it is not the same number.
 * A notice refuses nothing.
 */
export type ReaderNotice = Readonly<{
  code: "reader.dataArrowIgnored" | "reader.inputArrowIgnored" | "reader.outputArrowIgnored" | "reader.valueListIgnored"
    | "reader.outputCollectionIgnored" | "reader.ignoredCollectionNamed" | "reader.retryCycleIgnored"
    | "reader.retryCycleNotAsynchronous" | "reader.retryCycleNotInside" | "reader.retryCycleOwnJobOnly" | "reader.historyDaysNotUnderstood"
    | "reader.historyDaysNameNotRead" | "reader.historyDaysOfOtherProcess";
  element: string;
  detail: string;
}>;

/** One closed view of a BPMN flow element's `$type`, so that dispatch is an exhaustive switch. */
export enum FlowElementKind {
  StartEvent = "startEvent",
  EndEvent = "endEvent",
  IntermediateCatchEvent = "intermediateCatchEvent",
  IntermediateThrowEvent = "intermediateThrowEvent",
  BoundaryEvent = "boundaryEvent",
  Task = "task",
  ManualTask = "manualTask",
  UserTask = "userTask",
  ServiceTask = "serviceTask",
  SendTask = "sendTask",
  ReceiveTask = "receiveTask",
  ScriptTask = "scriptTask",
  BusinessRuleTask = "businessRuleTask",
  CallActivity = "callActivity",
  SubProcess = "subProcess",
  Transaction = "transaction",
  ExclusiveGateway = "exclusiveGateway",
  InclusiveGateway = "inclusiveGateway",
  ParallelGateway = "parallelGateway",
  EventBasedGateway = "eventBasedGateway",
  SequenceFlow = "sequenceFlow",
  DataDeclaration = "dataDeclaration",
}

const flowElementKinds: ReadonlyMap<string, FlowElementKind> = new Map([
  ["bpmn:StartEvent", FlowElementKind.StartEvent],
  ["bpmn:EndEvent", FlowElementKind.EndEvent],
  ["bpmn:IntermediateCatchEvent", FlowElementKind.IntermediateCatchEvent],
  ["bpmn:IntermediateThrowEvent", FlowElementKind.IntermediateThrowEvent],
  ["bpmn:BoundaryEvent", FlowElementKind.BoundaryEvent],
  ["bpmn:Task", FlowElementKind.Task],
  ["bpmn:ManualTask", FlowElementKind.ManualTask],
  ["bpmn:UserTask", FlowElementKind.UserTask],
  ["bpmn:ServiceTask", FlowElementKind.ServiceTask],
  ["bpmn:SendTask", FlowElementKind.SendTask],
  ["bpmn:ReceiveTask", FlowElementKind.ReceiveTask],
  ["bpmn:ScriptTask", FlowElementKind.ScriptTask],
  ["bpmn:BusinessRuleTask", FlowElementKind.BusinessRuleTask],
  ["bpmn:CallActivity", FlowElementKind.CallActivity],
  ["bpmn:SubProcess", FlowElementKind.SubProcess],
  ["bpmn:Transaction", FlowElementKind.Transaction],
  ["bpmn:ExclusiveGateway", FlowElementKind.ExclusiveGateway],
  ["bpmn:InclusiveGateway", FlowElementKind.InclusiveGateway],
  ["bpmn:ParallelGateway", FlowElementKind.ParallelGateway],
  ["bpmn:EventBasedGateway", FlowElementKind.EventBasedGateway],
  ["bpmn:SequenceFlow", FlowElementKind.SequenceFlow],
  ["bpmn:DataObject", FlowElementKind.DataDeclaration],
  ["bpmn:DataObjectReference", FlowElementKind.DataDeclaration],
  ["bpmn:DataStoreReference", FlowElementKind.DataDeclaration],
]);

/** Root elements with no executable content of their own: they are read through references or stay in exact bytes. */
const inertRootTypes: ReadonlySet<string> = new Set([
  "bpmn:ItemDefinition",
  "bpmn:Message",
  "bpmn:Interface",
  "bpmn:Error",
  "bpmn:Escalation",
  "bpmn:Signal",
  "bpmn:CorrelationProperty",
  "bpmn:Collaboration",
  "bpmn:DataStore",
  "bpmn:Resource",
  "bpmn:Category",
  "bpmn:EndPoint",
  "bpmn:PartnerEntity",
  "bpmn:PartnerRole",
]);

export const flowElementKind = (element: ElementRecord): FlowElementKind => {
  const kind = flowElementKinds.get(String(element.$type));
  if (kind === undefined) {
    throw new ReadRefusal(ReadRefusalCode.UnknownElement, optionalId(element), `flow element ${String(element.$type)}`);
  }
  return kind;
};

export const optionalId = (element: ElementRecord): string | null =>
  typeof element.id === "string" && element.id.length > 0 ? element.id : null;

export function requireId(element: ElementRecord): string {
  const id = optionalId(element);
  if (id === null) {
    throw new ReadRefusal(ReadRefusalCode.SourceMissingId, null, `${String(element.$type)} without id`);
  }
  return id;
}

export const text = (element: ElementRecord, key: string): string | null =>
  typeof element[key] === "string" ? element[key] : null;

export const list = (element: ElementRecord, key: string): ReadonlyArray<ElementRecord> =>
  asElementArray(element[key]) ?? [];

/**
 * The item names a process or Sub-Process declares for each of its occurrences (BPMN 2.0.2 §10.4.1): its Properties
 * and the Data Objects among its own flow elements. A Data Object reference declares nothing (`itemName`), a Data Store
 * holds no instance data, and a nested Sub-Process's items are its own.
 */
export function containerItems(container: ElementRecord): string[] {
  const data = list(container, "flowElements").filter((element) => element.$type === "bpmn:DataObject");
  return [...list(container, "properties"), ...data].map(requireId).sort(compareIds);
}

/**
 * The item a reference to an item-aware element names: a Data Object reference names the Data Object it references,
 * which it reuses wherever it stands (BPMN 2.0.2 §10.4.1, Table 10.53 `dataObjectRef`); any other element names
 * itself, and so does a reference without its Data Object, which its process declares as an unbound reference
 * (`ItemDecl.unboundReference`, `processDeclarations`) for admission to refuse.
 */
export function itemName(element: ElementRecord): string {
  if (element.$type !== "bpmn:DataObjectReference") return requireId(element);
  return requireId(reference(element, "dataObjectRef", "bpmn:DataObject") ?? element);
}

/** A Data Object Reference whose `dataObjectRef` names no Data Object (BPMN 2.0.2 Table 12.21 depicts one). */
export const isUnboundReference = (element: ElementRecord): boolean =>
  element.$type === "bpmn:DataObjectReference" && reference(element, "dataObjectRef", "bpmn:DataObject") === null;

/**
 * The Data Store an item-aware element stands for (`ItemDecl.dataStore`), `null` for one that is neither a Data Store
 * nor a Data Store Reference: a Data Store's own identifier, a reference's `dataStoreRef`, which is where data flowing
 * through the reference flows (BPMN 2.0.2 §10.4.2), and no identifier for a reference that names none.
 */
export function dataStoreOf(element: ElementRecord): KernelJson {
  if (element.$type === "bpmn:DataStore") return { store: requireId(element) };
  if (element.$type !== "bpmn:DataStoreReference") return null;
  const store = reference(element, "dataStoreRef", "bpmn:DataStore");
  return { store: store === null ? null : requireId(store) };
}

/** A resolved reference of the expected BPMN type; a reference to another type is malformed source. */
export function reference(owner: ElementRecord, key: string, expectedType: string): ElementRecord | null {
  const target = asElement(owner[key]);
  if (target === undefined) return null;
  if (target.$type !== expectedType) {
    throw new ReadRefusal(
      ReadRefusalCode.SourceReference,
      optionalId(owner),
      `${key} resolves to ${String(target.$type)}, expected ${expectedType}`,
    );
  }
  return target;
}

export type ModelNode = Readonly<{
  element: ElementRecord;
  kind: FlowElementKind;
  /** The id of the enclosing Sub-Process, `null` at process level. */
  parent: string | null;
  /** The enclosing container: a Process or a Sub-Process. */
  container: ElementRecord;
}>;

/** A built element waits for its boundaries; a boundary is placed in its host's envelope. */
export type Built =
  | Readonly<{ kind: "element"; id: string; build: (boundaries: KernelJson[]) => KernelJson }>
  | Readonly<{ kind: "boundary"; attachedTo: string; boundary: KernelJson }>;

export type EffectBinding = Readonly<{
  implementation: string | null;
  delegateExpression: string;
  protocol: string;
  operation: string;
}>;

/** The compensation structure of the model, derived from Associations and compensation Event Sub-Processes. */
export type CompensationSubject = Readonly<{
  subject: string;
  handler: string;
  /** The compensation boundary Event of an Activity subject, `null` for a compensation Event Sub-Process. */
  boundary: string | null;
  /**
   * The container that declares the handler, which lists it as a child: never relocated to its subject's, so admission
   * sees where it sits; for a Compensation Event Sub-Process the subject Sub-Process itself.
   */
  container: ElementRecord;
  /**
   * The container declaring an Activity subject's Association, `{process: {id}}` or `{scope: {id}}`
   * (`CompensationAssociation.declaredIn`); `null` for a Compensation Event Sub-Process, which has none.
   */
  declaredIn: KernelJson;
}>;

export type ReadContext = Readonly<{
  definitions: ElementRecord;
  rootProcess: ElementRecord;
  processes: ReadonlyArray<ElementRecord>;
  nodes: ReadonlyMap<string, ModelNode>;
  flows: ReadonlyArray<ElementRecord>;
  incoming: (id: string) => string[];
  outgoing: (id: string) => string[];
  childrenOf: (container: ElementRecord) => ReadonlyArray<ModelNode>;
  compensation: ReadonlyArray<CompensationSubject>;
  handlers: ReadonlySet<string>;
  bindings: ReadonlyArray<EffectBinding>;
  inertAttributes: ReadonlySet<string>;
  expressionLanguage: string | null;
  attribute: (element: ElementRecord, localName: string) => string | null;
  /** `attribute` without consuming it: a check of a value admission still classifies by the inert table (AD1). */
  peekAttribute: (element: ElementRecord, localName: string) => string | null;
  /** The first attribute of this local name in a namespace that the profile does not read, as it is written, also one that an overlay declares inert. */
  unreadAttribute: (element: ElementRecord, localName: string) => Readonly<{ name: string; value: string }> | null;
  /**
   * The CIB attribute `localName` of an element inside an extension element, which the parser keeps generic, its
   * attributes as plain keys: resolved and aliased as `attribute` resolves one, and never retained, since the extension
   * element that holds it is read or retained whole.
   */
  genericAttribute: (element: ElementRecord, localName: string) => string | null;
  extensions: (element: ElementRecord, localName: string) => ReadonlyArray<ElementRecord>;
  /**
   * Records that a reading carried the standard property `property` of `element`, or ignored it by a relation, which the
   * containment walk then does not retain: a `PropertyClassTag.Retained` row whose property some readings carry and others
   * leave unread; nor refuse, a `PropertyClassTag.Carried` one.
   */
  readStandard: (element: ElementRecord, property: string) => void;
  /** Records a source form CIB refuses deploying (`Program.deploymentFacts`), once per form and element. */
  noteDeploymentFact: (kind: DeploymentForm, element: string | null) => void;
  /** Records a resource name a script site reads, which may name a deployment resource (`readScriptResources`). */
  noteScriptResource: (name: string) => void;
  /** The Data Input Associations of `activity` a reading reads: all but the drawn arrows ignored (`drawn-data.ts`). */
  dataInputAssociations: (activity: ElementRecord) => ReadonlyArray<ElementRecord>;
  /** The Data Output Associations of `activity` a reading reads, as `dataInputAssociations`. */
  dataOutputAssociations: (activity: ElementRecord) => ReadonlyArray<ElementRecord>;
  /** The `bpmn:property` elements of a User Task a reading carries (`drawn-data.ts`), none where the task has a refused one. */
  taskProperties: (task: ElementRecord) => ReadonlyArray<ElementRecord>;
  /** Whether the profile selects `EmptyCodeReading`, which reads an empty Error or Escalation code. */
  readsEmptyCodes: boolean;
}>;

/**
 * CIB reads every Camunda attribute and extension element under this namespace when the Camunda name is absent
 * (`BpmnParse.CAMUNDA_BPMN_EXTENSIONS_NS`, `util/xml/Element.java:77-83,130-136`; CIB-EXT-0051).
 */
const activitiNamespace = "http://activiti.org/bpmn";
/** The relation that reads the Activiti namespace as Camunda's; a profile not selecting it leaves `activiti:` foreign. */
export const ActivitiAlias = "CIB-EXT-0051";
/** The relation that reads an Error's or Escalation's empty code as pinned CIB parses it; without it one is refused. */
export const EmptyCodeReading = "CIB-INT-0097";

/** The namespaces whose attributes and extension elements read as CIB's: Camunda's, and Activiti's under `ActivitiAlias`. */
export function extensionNamespacesOf(relations: readonly string[]): ReadonlySet<string | undefined> {
  return new Set(relations.includes(ActivitiAlias) ? [camundaNamespace, activitiNamespace] : [camundaNamespace]);
}
const xsiNamespace = "http://www.w3.org/2001/XMLSchema-instance";

/** The namespace URI of an extension element's or attribute's prefix, resolved from its own inherited declarations. */
export function namespaceOf(element: ElementRecord, definitions: ElementRecord, prefix: string): string | undefined {
  const namespace = readNamespaceUriForPrefix(element, definitions, prefix);
  return typeof namespace === "string" ? namespace : undefined;
}

/** An XML QName as the kernel IL carries it (`Kernel.QName`). */
export type QualifiedName = { namespace: string | null; localName: string };

/** The Definitions' `targetNamespace`, the namespace of every element they declare. */
export const targetNamespaceOf = (definitions: ElementRecord): string | null =>
  typeof definitions.targetNamespace === "string" ? definitions.targetNamespace : null;

/**
 * The QName an `xsd:QName` attribute value names: a prefix resolves through the element's in-scope declarations, and
 * one without a binding names nothing (`null`); an unprefixed name takes the Definitions' `targetNamespace`, the
 * namespace of the elements the same document declares (PC-SCOPE-03).
 */
export function qualifiedName(element: ElementRecord, definitions: ElementRecord, value: string): QualifiedName | null {
  const separator = value.indexOf(":");
  if (separator < 0) return { namespace: targetNamespaceOf(definitions), localName: value };
  const namespace = namespaceOf(element, definitions, value.slice(0, separator));
  return namespace === undefined ? null : { namespace, localName: value.slice(separator + 1) };
}

/** Whether `name` is the QName of `element`, which these Definitions declare: their `targetNamespace` and its id. */
export const namesElement = (name: QualifiedName | null, definitions: ElementRecord, element: ElementRecord): boolean =>
  name !== null && name.namespace === targetNamespaceOf(definitions) && name.localName === element.id;

const prefixOf = (qualifiedName: string): string =>
  qualifiedName.includes(":") ? qualifiedName.slice(0, qualifiedName.indexOf(":")) : "";

export const extensionLocalName = (element: ElementRecord): string => localNameOf(String(element.$type));

/** The namespace an extension element's prefix is bound to, as `namespaceOf` resolves it. */
export const extensionNamespaceOf = (element: ElementRecord, definitions: ElementRecord): string | undefined =>
  namespaceOf(element, definitions, prefixOf(String(element.$type)));

export function extensionValues(element: ElementRecord): ReadonlyArray<ElementRecord> {
  return list(asElement(element.extensionElements) ?? {}, "values");
}

/**
 * The Camunda values of one name, or the Activiti ones when there are none, as CIB reads them; a name carried in both
 * namespaces is refused, since CIB would drop the Activiti one without a trace.
 */
function aliased<T>(element: ElementRecord, localName: string, camunda: ReadonlyArray<T>, activiti: ReadonlyArray<T>): ReadonlyArray<T> {
  if (camunda.length > 0 && activiti.length > 0) throw new ReadRefusal(ReadRefusalCode.SourceExtensionAlias, optionalId(element), localName);
  return camunda.length > 0 ? camunda : activiti;
}

/**
 * Tracks which CIB attributes and extension elements of each element the reader consumed; `namespaces` decides whether
 * an Activiti name reads at all (`extensionNamespacesOf`).
 */
export function createExtensionTracker(definitions: ElementRecord, namespaces: ReadonlySet<string | undefined>): Pick<
  ReadContext,
  "attribute" | "peekAttribute" | "unreadAttribute" | "genericAttribute" | "extensions"
> & { consumedBy: (element: ElementRecord) => ReadonlySet<string> } {
  const consumed = new Map<ElementRecord, Set<string>>();
  const peek = (element: ElementRecord, localName: string): string | null => {
    const values = (namespace: string): ReadonlyArray<string> => !namespaces.has(namespace) ? [] : Object.entries(asElement(element.$attrs) ?? {})
      .filter(([qualifiedName, value]) => localNameOf(qualifiedName) === localName && typeof value === "string" &&
        namespaceOf(element, definitions, prefixOf(qualifiedName)) === namespace)
      .map(([, value]) => String(value));
    return aliased(element, localName, values(camundaNamespace), values(activitiNamespace))[0] ?? null;
  };
  const consume = (element: ElementRecord, name: string): void => {
    const names = consumed.get(element) ?? new Set<string>();
    names.add(name);
    consumed.set(element, names);
  };
  return {
    consumedBy: (element) => consumed.get(element) ?? new Set<string>(),
    attribute: (element, localName) => {
      const value = peek(element, localName);
      if (value !== null) consume(element, localName);
      return value;
    },
    peekAttribute: peek,
    unreadAttribute: (element, localName) => {
      const unread = Object.entries(asElement(element.$attrs) ?? {}).find(([name, value]) => {
        const namespace = namespaceOf(element, definitions, prefixOf(name));
        return localNameOf(name) === localName && typeof value === "string" && namespace !== undefined && !namespaces.has(namespace);
      });
      return unread === undefined ? null : { name: unread[0], value: String(unread[1]) };
    },
    genericAttribute: (element, localName) => {
      const values = (namespace: string): ReadonlyArray<string> => !namespaces.has(namespace) ? [] : Object.entries(element)
        .filter(([qualifiedName, value]) => qualifiedName.includes(":") && localNameOf(qualifiedName) === localName &&
          typeof value === "string" && namespaceOf(element, definitions, prefixOf(qualifiedName)) === namespace)
        .map(([, value]) => String(value));
      return aliased(element, localName, values(camundaNamespace), values(activitiNamespace))[0] ?? null;
    },
    extensions: (element, localName) => {
      const values = (namespace: string): ReadonlyArray<ElementRecord> => !namespaces.has(namespace) ? [] : extensionValues(element).filter((value) =>
        extensionLocalName(value) === localName && namespaceOf(value, definitions, prefixOf(String(value.$type))) === namespace);
      const matches = aliased(element, localName, values(camundaNamespace), values(activitiNamespace));
      if (matches.length > 0) consume(element, localName);
      return matches;
    },
  };
}

/** An extension the reader retained for admission's inert table (AD1), as the IL's `RetainedExtension` carries it. */
export type RetainedExtensionJson = Readonly<{
  name: Readonly<{ namespace: string; localName: string }>;
  elementType: string;
  element: string;
  form: "attribute" | "element";
}>;

/**
 * The foreign material of one element the IL does not carry, retained for admission to classify by the profile's inert
 * table (AD1, `extension.retained`): an unconsumed CIB attribute or extension element, an Activiti one read under its
 * Camunda name where the profile reads the alias, and an attribute or extension element of any other namespace. An
 * element is retained whole, its children with it. An attribute the source overlay declares inert for the element's
 * type is dropped (`source.ts` `readOverlay`). An element without an identifier cannot be named by an admission
 * refusal, so its foreign material keeps the reader's refusal (`reader.unknownAttribute`, `reader.unknownExtension`), as
 * does an unknown attribute without a namespace or in BPMN's, which is no extension.
 */
export function retainedExtensionsOf(
  element: ElementRecord,
  definitions: ElementRecord,
  consumed: ReadonlySet<string>,
  inertAttributes: ReadonlySet<string>,
  namespaces: ReadonlySet<string | undefined>,
): RetainedExtensionJson[] {
  const id = optionalId(element);
  const elementType = String(element.$type);
  const retained: RetainedExtensionJson[] = [];
  const retain = (code: ReadRefusalCode, evidence: string, entry: Omit<RetainedExtensionJson, "elementType" | "element">): void => {
    if (id === null) throw new ReadRefusal(code, id, evidence);
    retained.push({ ...entry, elementType, element: id });
  };
  for (const qualifiedName of Object.keys(asElement(element.$attrs) ?? {})) {
    if (qualifiedName === "xmlns" || qualifiedName.startsWith("xmlns:")) continue;
    const namespace = namespaceOf(element, definitions, prefixOf(qualifiedName));
    const localName = localNameOf(qualifiedName);
    const read = namespace === activitiNamespace && namespaces.has(namespace) ? camundaNamespace : namespace;
    if (namespace === xsiNamespace || inertAttributes.has(`${elementType}#${read}#${localName}`)) continue;
    if (namespaces.has(namespace) && consumed.has(localName)) continue;
    if (read === undefined || read === bpmnNamespace) throw new ReadRefusal(ReadRefusalCode.UnknownAttribute, id, qualifiedName);
    const code = namespaces.has(namespace) ? ReadRefusalCode.UnknownExtension : ReadRefusalCode.UnknownAttribute;
    retain(code, namespaces.has(namespace) ? `camunda:${localName}` : qualifiedName,
      { name: { namespace: read, localName }, form: "attribute" });
  }
  for (const value of extensionValues(element)) {
    const type = String(value.$type);
    if (type === "bpmnLean:TaskDefinition") continue;
    const namespace = namespaceOf(value, definitions, prefixOf(type));
    const localName = extensionLocalName(value);
    if (namespaces.has(namespace) && consumed.has(localName)) continue;
    const read = namespace === activitiNamespace && namespaces.has(namespace) ? camundaNamespace : namespace;
    if (read === undefined || read === bpmnNamespace) throw new ReadRefusal(ReadRefusalCode.UnknownExtension, id, type);
    retain(ReadRefusalCode.UnknownExtension, namespaces.has(namespace) ? `camunda:${localName}` : type,
      { name: { namespace: read, localName }, form: "element" });
  }
  return retained;
}

export function requireInertRoot(element: ElementRecord): void {
  if (!inertRootTypes.has(String(element.$type))) {
    throw new ReadRefusal(ReadRefusalCode.UnknownElement, optionalId(element), `root element ${String(element.$type)}`);
  }
}

export const byId = (left: ModelNode, right: ModelNode): number =>
  compareIds(requireId(left.element), requireId(right.element));
