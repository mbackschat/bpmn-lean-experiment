/**
 * The kernel IL's wire form, Lean's derived JSON encoding of `Kernel/IL/Types.lean`: a structure is an object with
 * every field, a nullary constructor a string, any other constructor `{"<name>": {<arguments>}}`. The reader builds
 * this form directly so `@bpmn-lean/bpmn-source` needs no dependency on the kernel package.
 */
import type { BpmnElementType } from "./element-types.js";

export type KernelJson = null | boolean | number | string | KernelJson[] | { [key: string]: KernelJson };

/** Exhaustiveness witness for every `switch` over a reader enum; no such switch has a `default:` arm. */
export function assertNever(value: never): never {
  throw new TypeError(`unhandled reader variant ${JSON.stringify(value)}`);
}

/** The ASCII digit test of the FEEL and JUEL lexers; `undefined`, a position past the end of the text, is no digit. */
export const isDigit = (char: string | undefined): boolean => char !== undefined && char >= "0" && char <= "9";

export const ctor = (name: string, args: Record<string, KernelJson>): KernelJson => ({ [name]: args });

export const literalSource = (value: string): KernelJson => ctor("literal", { value });
export const expressionSource = (body: KernelJson): KernelJson => ctor("expression", { body });
export const variable = (name: string): KernelJson => ctor("variable", { name });
export const stringLiteral = (value: string): KernelJson => ctor("literal", { value: { kind: "string", value } });
export const foreign = (language: string, source: string): KernelJson => ctor("foreign", { language, source });
/** The syntax that wrote a mapping, which settles what an unset source means (`Kernel.MappingDialect`). */
export enum MappingSyntax {
  DataAssociation = "dataAssociation",
  IoParameter = "ioParameter",
  CallVariable = "callVariable",
}

/**
 * A source form CIB refuses deploying that the IL carries nothing else of (`Kernel.DeploymentFactKind`), recorded under
 * every profile; admission decides by the profile's `deploymentErrors`.
 */
export enum DeploymentForm {
  SignalNameRepeated = "signalNameRepeated",
  SignalWithoutId = "signalWithoutId",
  SignalWithoutName = "signalWithoutName",
  ErrorWithoutId = "errorWithoutId",
  EscalationWithoutId = "escalationWithoutId",
  MessageNameUnparsed = "messageNameUnparsed",
  SignalNameUnparsed = "signalNameUnparsed",
  CollaborationRepeated = "collaborationRepeated",
  PlaneWithoutElement = "planeWithoutElement",
  ShapeWithoutElement = "shapeWithoutElement",
  EdgeWithoutElement = "edgeWithoutElement",
  InputOutputRepeated = "inputOutputRepeated",
  EventSubProcessInputOutput = "eventSubProcessInputOutput",
  FormDataRepeated = "formDataRepeated",
  ValidatorWithoutConfig = "validatorWithoutConfig",
  ConstraintUnregistered = "constraintUnregistered",
  LabelUnparsed = "labelUnparsed",
  DefaultValueUnparsed = "defaultValueUnparsed",
  DatePatternRejected = "datePatternRejected",
  HistoryTimeToLiveInvalid = "historyTimeToLiveInvalid",
}

/** One `Kernel.DeploymentFact`: the form and the source identifier of the element it is about, `null` without one. */
export type DeploymentFactJson = Readonly<{ kind: DeploymentForm; element: string | null }>;

/** An expression the kernel reads no text of (`Kernel.UnreadExpression`), which admission refuses. */
export const unread = (form: KernelJson): KernelJson => ctor("unread", { form });
/** A mapping whose source is the expression `body` (`Kernel.MappingSource.expression`). */
export const mapping = (target: string, body: KernelJson, dialect: MappingSyntax, sources: readonly string[] = [],
  scopeLocal = false): KernelJson => ({ target, source: ctor("expression", { body }), dialect, sources: [...sources], scopeLocal });
/** A `camunda:inputParameter` or `outputParameter` whose value is built from the node table `nodes`, root last. */
export const structuredMapping = (target: string, nodes: KernelJson[]): KernelJson =>
  ({ target, source: ctor("structured", { nodes }), dialect: MappingSyntax.IoParameter, sources: [], scopeLocal: false });
export const subscription = (trigger: KernelJson, outputs: KernelJson[] = [], alternatives: KernelJson[] = [],
  parallelMultiple = false, definitionRefs: readonly string[] = []): KernelJson =>
  ({ trigger, outputs, alternatives, parallelMultiple, definitionRefs: [...definitionRefs] });

/** Lean's `String` order, by Unicode scalar value; the IL's id-keyed lists keep it, as the kernel's publication does. */
export function compareIds(left: string, right: string): number {
  const a = [...left].map((char) => char.codePointAt(0) ?? 0);
  const b = [...right].map((char) => char.codePointAt(0) ?? 0);
  for (let index = 0; index < Math.min(a.length, b.length); index += 1) {
    const difference = (a[index] ?? 0) - (b[index] ?? 0);
    if (difference !== 0) return difference;
  }
  return a.length - b.length;
}

/**
 * The kernel IL's `ProfileOptions` in its wire form: every field, each enum value its Lean constructor name. The
 * kernel's behaviour branches on these fields; `relations` is provenance only.
 */
export type KernelProfileOptions = Readonly<{
  relations: string[];
  evaluator: "simpleBoolean" | "juel";
  submission: "outputSet" | "installsVariables";
  scopeChainSubmissionBytes: number | null;
  bounds: KernelBounds;
  undeclaredWrite: "refused" | "atInstanceRoot";
  errorPathOutputs: "none" | "mapped";
  raisedCallOutputs: "none" | "atCalledRoot";
  technicalFailure: "hostFailure" | "incident";
  incidentProcessCancellation: boolean;
  continuationFailure: "rolledBack" | "incident";
  conditionOrder: "afterOutputs" | "beforeOutputs";
  messageCorrelation: "modeledKey" | "apiCriteria";
  deliveryVariables: "mappedOnly" | "installs";
  multiInstanceFinalBody: "conditionEveryCompletion" | "modeSpecific";
  multiInstanceOutputs: "aggregates" | "none";
  compensationOrder: "dependency" | "allAtOnce";
  compensationHandlerFailure: "failsInstance" | "propagatesFromHandler" | Readonly<{ selected: Readonly<{ code: string }> }>;
  implicitCompensation: "refused" | "everySubProcess";
  errorExitCompensation: "drops" | "compensatesContained";
  multiInstanceCompensation: "perSubProcessInstance" | "perInstance";
  cancelledInstanceCompensation: "notCompensable" | "compensable";
  transactionMethods: "compensateOnly" | "compatibilityAsCompensate";
  compensationReferenceScope: "visible" | "eventSubProcessParent";
  abnormalScopeEnd: "withoutOutflow" | "completesNormally";
  interruptedScopeEnd: "terminated" | "completed";
  unhandledError: "failsInstance" | "endsThrowingPath";
  rootOutputsRerun: "none" | "rollsBack";
  errorCatchVariables: "refused" | "eventScope";
  callBindingTime: "programAssembly" | "invocation";
  timerZone: string | null;
  multiInstanceBinding: "dataAssociations" | "loopReferences";
  localValues: "outputSet" | "activityLocals";
  outputContext: "submission" | "activityScope";
  multiInstanceCounters: "none" | "cibLocals";
  multiInstanceInputFailure: "hold" | "rollback";
  multiInstanceCount: "integer" | "javaInt";
  multiInstanceCollection: "entrySnapshot" | "sequentialReread";
  businessRuleTask: "refused" | "decisionTable";
  scriptTask: "refused" | "javascript";
  configuredTask: "externalWork" | "refused";
  inclusiveJoinReach: "withBoundaries" | "outgoingOnly";
  branchSchedule: "orderInvariant" | "declarationDepthFirst";
  conditionalRetrigger: "edge" | "eachWrite";
  overtakenFiring: "refused" | "dropped";
  malformedTimer: "refused" | "rollsBackArming";
  messageNames: "description" | "addresses";
  scopeStart: "implicit" | "required";
  signalNames: "identifier" | "addresses";
  signalPayload: "none" | "variables";
  signalDelivery: "broadcastOnly" | "occurrenceTargeted";
  conditionalStart: "refused" | "submittedContext";
  calledElementResolution: "qualifiedName" | "cibKey";
  messageThrowForms: "refused" | "cibForms";
  deploymentErrors: "bpmnValidity" | "cibDeployment";
  handlerEscalation: "passesHandler" | "reentersHandler";
  taskDescription: "informational" | "published";
  soleConditionalOutflow: "refused" | "evaluated";
  eventOutflow: "required" | "endsPath";
  levelEnd: "required" | "implicit";
  linkCatchInflow: "refused" | "passesOn";
  gatewayFlows: "mergeOrSplit" | "passThrough";
  implementationKeys: "refused" | "opaque";
  calledBusinessKey: "refused" | "evaluated";
  startForm: "refused" | "initialMetadata";
  initiator: "refused" | "installsActor";
  structuredParameters: "refused" | "built";
  taskOperations: "refused" | "taskService";
  defaultRetryCycle: string | null;
  defaultJobRetries: number;
  inertExtensions: { name: { namespace: string | null; localName: string }; form: "attribute" | "element"; readOn: string[] }[];
}>;

/** The kernel IL's `Bounds` in its wire form. */
export type KernelBounds = Readonly<{
  containerLevels: number;
  containerMembers: number;
  valueNodes: number;
  canonicalBytes: number;
  textBytes: number;
  keyBytes: number;
  instanceIdentityBytes: number;
  scriptAnswers: number;
  listenerAnswers: number;
  scriptOperations: number;
  closureSteps: number;
  closureWork: number;
}>;

/**
 * The value bounds and the closure budget every profile carries: the kernel's `Bounds` defaults, which this package may not import, so the
 * bound-agreement guard (`scripts/kernel-guards-bounds.ts`) fails when the two disagree. One portable value's
 * canonical bytes also bound a scope-chain submission (`NSD-TASK-01`).
 */
const valueBounds: KernelBounds = {
  containerLevels: 4, containerMembers: 32, valueNodes: 256, canonicalBytes: 16384, textBytes: 1024, keyBytes: 1024,
  instanceIdentityBytes: 1024, scriptAnswers: 64, listenerAnswers: 64, scriptOperations: 64, closureSteps: 100000, closureWork: 10000000,
};

/** The BPMN 2.0.2 model namespace (`Semantic.xsd`'s target namespace). */
export const bpmnNamespace = "http://www.omg.org/spec/BPMN/20100524/MODEL";
/** CIB's extension namespace (`BpmnParse.CAMUNDA_BPMN_EXTENSIONS_NS`). */
export const camundaNamespace = "http://camunda.org/schema/1.0/bpmn";
/** The Camunda Modeler's namespace, which CIB never reads (`util/xml/Element.java:130-136`). */
export const modelerNamespace = "http://camunda.org/schema/modeler/1.0";

type InertExtensionJson = KernelProfileOptions["inertExtensions"][number];
/** The entry of an item inert on every element type but those CIB reads it on (`readOn`). */
const inertEntry = (form: InertExtensionJson["form"], namespace: string, localName: string, readOn: readonly BpmnElementType[]): InertExtensionJson =>
  ({ name: { namespace, localName }, form, readOn: [...readOn] });

/**
 * The flow nodes CIB parses into an activity (`BpmnParse#parseActivity`, `BpmnParse.java:1374-1417`, the start and boundary
 * Events by their own parsers): each reads its `jobPriority` (`createActivityOnScope`, `:1915`) and its asynchronous
 * continuation (`parseAsynchronousContinuation`, `:2435-2443`, through `:2412-2427` or `:3281`). CIB ignores an Ad-Hoc
 * Sub-Process and a Complex Gateway with a warning (`:1416-1417`), reading neither.
 */
const parsedFlowNodes: readonly BpmnElementType[] = [
  "bpmn:StartEvent", "bpmn:IntermediateCatchEvent", "bpmn:IntermediateThrowEvent", "bpmn:BoundaryEvent", "bpmn:EndEvent",
  "bpmn:ExclusiveGateway", "bpmn:InclusiveGateway", "bpmn:ParallelGateway", "bpmn:EventBasedGateway", "bpmn:Task",
  "bpmn:ManualTask", "bpmn:UserTask", "bpmn:ScriptTask", "bpmn:ServiceTask", "bpmn:SendTask", "bpmn:ReceiveTask",
  "bpmn:BusinessRuleTask", "bpmn:SubProcess", "bpmn:Transaction", "bpmn:CallActivity",
];

/**
 * The elements `parseServiceTaskLike` reads an implementation from (`:2264-2275`): a Service Task (`:2240`), a Business
 * Rule Task (`:2331`, without `decisionRef`), a Send Task (`:2508-2514`) and the Message Event Definition of a Message
 * intermediate throw or end Event (`:1630-1653`, `:3137-3184`). The table reads the element type alone, so a Business Rule
 * Task with `decisionRef`, a Send Task without an implementation and a catch's Message Event Definition stay read too.
 */
const implementationElements: readonly BpmnElementType[] = [
  "bpmn:ServiceTask", "bpmn:BusinessRuleTask", "bpmn:SendTask", "bpmn:MessageEventDefinition",
];

/**
 * The `bpmn:property` CIB reads (`parseProperties`, `:4195-4283`), only a User Task's (`:2801`); the table reads the element
 * type alone, so every Property stays read.
 */
const propertyElement: readonly BpmnElementType[] = ["bpmn:Property"];

/**
 * CIB's read map of the Camunda attributes (CIB-AGR-0038): every attribute name of the Camunda extension schema and every
 * other name `BpmnParse` reads from a BPMN element, with the element types it reads it on, at pinned `834a9874`. The
 * attribute is inert on every other element type. CIB reads an attribute only in the Camunda namespace or its Activiti
 * alternative (`util/xml/Element.java:130-136`). The register's table cites each read site; `historyTimeToLive`,
 * `isStartableInTasklist` and the Modeler's names are their own entries'.
 */
const camundaReadMap: ReadonlyArray<readonly [localName: string, readOn: readonly BpmnElementType[]]> = [
  ["assignee", ["bpmn:UserTask"]],
  ["async", [...parsedFlowNodes, "bpmn:MultiInstanceLoopCharacteristics", "bpmn:SignalEventDefinition"]],
  ["asyncAfter", [...parsedFlowNodes, "bpmn:MultiInstanceLoopCharacteristics"]],
  ["asyncBefore", [...parsedFlowNodes, "bpmn:MultiInstanceLoopCharacteristics"]],
  ["calledElementBinding", ["bpmn:CallActivity"]],
  ["calledElementTenantId", ["bpmn:CallActivity"]],
  ["calledElementVersion", ["bpmn:CallActivity"]],
  ["calledElementVersionTag", ["bpmn:CallActivity"]],
  ["candidateGroups", ["bpmn:UserTask"]],
  ["candidateStarterGroups", ["bpmn:Process"]],
  ["candidateStarterUsers", ["bpmn:Process"]],
  ["candidateUsers", ["bpmn:UserTask"]],
  ["caseBinding", ["bpmn:CallActivity"]],
  ["caseRef", ["bpmn:CallActivity"]],
  ["caseTenantId", ["bpmn:CallActivity"]],
  ["caseVersion", ["bpmn:CallActivity"]],
  ["class", implementationElements],
  ["collection", ["bpmn:MultiInstanceLoopCharacteristics"]],
  ["decisionRef", ["bpmn:BusinessRuleTask"]],
  ["decisionRefBinding", ["bpmn:BusinessRuleTask"]],
  ["decisionRefTenantId", ["bpmn:BusinessRuleTask"]],
  ["decisionRefVersion", ["bpmn:BusinessRuleTask"]],
  ["decisionRefVersionTag", ["bpmn:BusinessRuleTask"]],
  ["delegateExpression", implementationElements],
  ["dst", propertyElement],
  ["dstExpr", propertyElement],
  ["dueDate", ["bpmn:UserTask"]],
  ["elementVariable", ["bpmn:MultiInstanceLoopCharacteristics"]],
  ["errorCodeVariable", ["bpmn:ErrorEventDefinition"]],
  ["errorMessage", ["bpmn:Error"]],
  ["errorMessageVariable", ["bpmn:ErrorEventDefinition"]],
  ["escalationCodeVariable", ["bpmn:EscalationEventDefinition"]],
  ["exclusive", [...parsedFlowNodes, "bpmn:MultiInstanceLoopCharacteristics", "bpmn:TimerEventDefinition"]],
  ["expression", implementationElements],
  ["followUpDate", ["bpmn:UserTask"]],
  ["formHandlerClass", ["bpmn:StartEvent", "bpmn:UserTask"]],
  ["formKey", ["bpmn:StartEvent", "bpmn:UserTask"]],
  ["formRef", ["bpmn:StartEvent", "bpmn:UserTask"]],
  ["formRefBinding", ["bpmn:StartEvent", "bpmn:UserTask"]],
  ["formRefVersion", ["bpmn:StartEvent", "bpmn:UserTask"]],
  ["initiator", ["bpmn:StartEvent"]],
  ["jobPriority", [...parsedFlowNodes, "bpmn:Process"]],
  ["link", propertyElement],
  ["linkExpr", propertyElement],
  ["mapDecisionResult", ["bpmn:BusinessRuleTask"]],
  ["priority", ["bpmn:UserTask"]],
  ["resource", ["bpmn:ScriptTask", "bpmn:Expression", "bpmn:FormalExpression"]],
  ["resultVariable", [...implementationElements, "bpmn:ScriptTask"]],
  ["resultVariableName", [...implementationElements, "bpmn:ScriptTask"]],
  ["src", propertyElement],
  ["srcExpr", propertyElement],
  ["taskPriority", [...implementationElements, "bpmn:Process"]],
  ["topic", implementationElements],
  ["type", [...implementationElements, ...propertyElement]],
  ["variableEvents", ["bpmn:ConditionalEventDefinition"]],
  ["variableMappingClass", ["bpmn:CallActivity"]],
  ["variableMappingDelegateExpression", ["bpmn:CallActivity"]],
  ["variableName", ["bpmn:ConditionalEventDefinition"]],
  ["versionTag", ["bpmn:Process"]],
  // The schema gives these only Camunda extension elements, where CIB reads them without a namespace
  // (`BpmnParseUtil.java:119-248`, `BpmnParse.java`); it reads none from a BPMN element.
  ...["businessKey", "config", "datePattern", "default", "defaultValue", "event", "id", "key", "label", "local", "name",
    "readable", "required", "source", "sourceExpression", "stringValue", "target", "value", "variable", "variables",
    "writeable"].map((localName) => [localName, []] as const),
];

/**
 * AD1's inert table of the selected relations, one register entry per item: each names the items, by expanded name and
 * form, CIB gives no effect at the observation boundary on every element type outside their `readOn`.
 */
function inertExtensions(selects: (id: string) => boolean): InertExtensionJson[] {
  return [
    // CIB reads it on the Process for history alone, and nowhere else.
    ...(selects("CIB-AGR-0034") ? [inertEntry("attribute", camundaNamespace, "historyTimeToLive", [])] : []),
    // CIB reads it on the Process for the repository's start list alone, and nowhere else.
    ...(selects("CIB-AGR-0035") ? [inertEntry("attribute", camundaNamespace, "isStartableInTasklist", [])] : []),
    ...(selects("CIB-AGR-0036") ? [inertEntry("attribute", modelerNamespace, "executionPlatform", []),
      inertEntry("attribute", modelerNamespace, "executionPlatformVersion", [])] : []),
    // CIB reads it only as an external task's handler input, from these types (`:2553-2561`, `:1648-1652`, `:3178-3182`);
    // the reader carries it there as a typed field, so it stays retained, and refused, only on a Business Rule Task with
    // `decisionRef` or a throw of no Message, which CIB ignores too but the element type cannot tell apart.
    ...(selects("CIB-AGR-0037") ? [inertEntry("element", camundaNamespace, "properties",
      ["bpmn:ServiceTask", "bpmn:SendTask", "bpmn:BusinessRuleTask", "bpmn:IntermediateThrowEvent", "bpmn:EndEvent"])] : []),
    ...(selects("CIB-AGR-0038") ? camundaReadMap.map(([localName, readOn]) => inertEntry("attribute", camundaNamespace, localName, readOn)) : []),
    // The standard properties the reader carries for this table (`PropertyClassTag.Retained`): a User Task's
    // `implementation`, a task's `implementation` and `operationRef` no reading carried, and an Operation beside another
    // Message (CIB-LIM-0100), which pinned CIB reads on no element (no read of either in `engine/src/main/java`).
    ...(selects("CIB-LIM-0097") ? [inertEntry("attribute", bpmnNamespace, "implementation", []),
      inertEntry("attribute", bpmnNamespace, "operationRef", [])] : []),
    // The Errors an Operation may return, which pinned CIB reads nowhere: it parses no Interface (`BpmnParse.java:364-377`).
    ...(selects("CIB-LIM-0120") ? [inertEntry("attribute", bpmnNamespace, "errorRef", [])] : []),
  ];
}

/**
 * The kernel options a profile selects, derived from its CIB relation identifiers
 * ([register](../../../../docs/CIB-BPMN-RELATION-REGISTER.md)), never from its identity. A field takes its
 * non-default value exactly when the profile selects a relation `Kernel/IL/Types.lean` names for that value; every
 * other field keeps the standards reading.
 */
export function kernelProfileOptions(relations: readonly string[]): KernelProfileOptions {
  const selects = (...ids: string[]): boolean => ids.some((id) => relations.includes(id));
  return {
    relations: [...relations],
    evaluator: selects("CIB-CFG-0011") ? "juel" : "simpleBoolean",
    submission: selects("CIB-EXT-0005", "CIB-EXT-0010") ? "installsVariables" : "outputSet",
    scopeChainSubmissionBytes: selects("CIB-EXT-0020") ? valueBounds.canonicalBytes : null,
    bounds: { ...valueBounds },
    undeclaredWrite: selects("CIB-EXT-0005", "CIB-EXT-0007", "CIB-EXT-0009", "CIB-EXT-0020") ? "atInstanceRoot" : "refused",
    errorPathOutputs: selects("CIB-EXT-0004", "CIB-EXT-0009", "CIB-EXT-0016") ? "mapped" : "none",
    raisedCallOutputs: selects("CIB-EXT-0034") ? "atCalledRoot" : "none",
    technicalFailure: selects("CIB-EXT-0013", "CIB-OP-0008", "CIB-CFG-0008") ? "incident" : "hostFailure",
    incidentProcessCancellation: selects("CIB-OP-0009"),
    continuationFailure: selects("CIB-EXT-0026") ? "incident" : "rolledBack",
    conditionOrder: selects("CIB-INT-0011") ? "beforeOutputs" : "afterOutputs",
    messageCorrelation: selects("CIB-EXT-0025") ? "apiCriteria" : "modeledKey",
    deliveryVariables: selects("CIB-EXT-0025") ? "installs" : "mappedOnly",
    multiInstanceFinalBody: selects("CIB-INT-0009") ? "modeSpecific" : "conditionEveryCompletion",
    multiInstanceOutputs: selects("CIB-LIM-0001") ? "none" : "aggregates",
    compensationOrder: "dependency",
    compensationHandlerFailure: selects("CIB-INT-0038") ? "propagatesFromHandler" : "failsInstance",
    implicitCompensation: selects("CIB-INT-0036") ? "everySubProcess" : "refused",
    errorExitCompensation: "drops",
    multiInstanceCompensation: "perSubProcessInstance",
    cancelledInstanceCompensation: selects("CIB-INT-0048") ? "compensable" : "notCompensable",
    transactionMethods: selects("CIB-INT-0039") ? "compatibilityAsCompensate" : "compensateOnly",
    compensationReferenceScope: selects("CIB-EXT-0047") ? "eventSubProcessParent" : "visible",
    abnormalScopeEnd: selects("CIB-INT-0007") ? "completesNormally" : "withoutOutflow",
    interruptedScopeEnd: selects("CIB-INT-0007") ? "completed" : "terminated",
    unhandledError: selects("CIB-INT-0013") ? "endsThrowingPath" : "failsInstance",
    rootOutputsRerun: selects("CIB-LIM-0006") ? "rollsBack" : "none",
    errorCatchVariables: selects("CIB-EXT-0028") ? "eventScope" : "refused",
    callBindingTime: "programAssembly",
    timerZone: null,
    multiInstanceBinding: selects("CIB-INT-0014") ? "loopReferences" : "dataAssociations",
    localValues: selects("CIB-EXT-0015") ? "activityLocals" : "outputSet",
    outputContext: selects("CIB-EXT-0031") ? "activityScope" : "submission",
    multiInstanceCounters: selects("CIB-INT-0018") ? "cibLocals" : "none",
    multiInstanceInputFailure: selects("CIB-INT-0019") ? "rollback" : "hold",
    multiInstanceCount: selects("CIB-EXT-0033") ? "javaInt" : "integer",
    multiInstanceCollection: selects("CIB-INT-0043") ? "sequentialReread" : "entrySnapshot",
    businessRuleTask: selects("CIB-EXT-0032") ? "decisionTable" : "refused",
    scriptTask: selects("CIB-EXT-0048") ? "javascript" : "refused",
    configuredTask: selects("CIB-LIM-0011") ? "refused" : "externalWork",
    inclusiveJoinReach: selects("CIB-INT-0020") ? "outgoingOnly" : "withBoundaries",
    branchSchedule: selects("CIB-OP-0016") ? "declarationDepthFirst" : "orderInvariant",
    conditionalRetrigger: selects("CIB-EXT-0035") ? "eachWrite" : "edge",
    overtakenFiring: selects("CIB-OP-0016") ? "refused" : "dropped",
    malformedTimer: selects("CIB-EXT-0036") ? "rollsBackArming" : "refused",
    messageNames: selects("CIB-LIM-0022") ? "addresses" : "description",
    scopeStart: selects("CIB-LIM-0024") ? "required" : "implicit",
    signalNames: selects("CIB-INT-0028") ? "addresses" : "identifier",
    signalPayload: selects("CIB-EXT-0040", "CIB-EXT-0043") ? "variables" : "none",
    signalDelivery: selects("CIB-EXT-0042") ? "occurrenceTargeted" : "broadcastOnly",
    conditionalStart: selects("CIB-EXT-0044") ? "submittedContext" : "refused",
    calledElementResolution: selects("CIB-EXT-0045") ? "cibKey" : "qualifiedName",
    messageThrowForms: selects("CIB-EXT-0039", "CIB-INT-0027") ? "cibForms" : "refused",
    deploymentErrors: selects("CIB-LIM-0075") ? "cibDeployment" : "bpmnValidity",
    // CIB-INT-0022 owns this reading under every profile; CIB's re-entry (CIB-DEV-0015) is refused at admission.
    handlerEscalation: "passesHandler",
    implementationKeys: selects("CIB-EXT-0061") ? "opaque" : "refused",
    calledBusinessKey: selects("CIB-EXT-0059") ? "evaluated" : "refused",
    startForm: selects("CIB-EXT-0060") ? "initialMetadata" : "refused",
    initiator: selects("CIB-EXT-0062") ? "installsActor" : "refused",
    structuredParameters: selects("CIB-EXT-0063") ? "built" : "refused",
    taskOperations: selects("CIB-EXT-0065") ? "taskService" : "refused",
    taskDescription: selects("CIB-EXT-0050") ? "published" : "informational",
    soleConditionalOutflow: selects("CIB-EXT-0053") ? "evaluated" : "refused",
    eventOutflow: selects("CIB-EXT-0054") ? "endsPath" : "required",
    levelEnd: selects("CIB-EXT-0055") ? "implicit" : "required",
    linkCatchInflow: selects("CIB-EXT-0056") ? "passesOn" : "refused",
    gatewayFlows: selects("CIB-EXT-0057") ? "passThrough" : "mergeOrSplit",
    // No relation selects the engine-wide default cycle yet: the job model's stage does (AD8), and until then its
    // alternative is refused at admission.
    defaultRetryCycle: null,
    // CIB-CFG-0022: CIB's `DEFAULT_RETRIES`; without it a job runs once, since BPMN 2.0.2 defines no retry.
    defaultJobRetries: selects("CIB-CFG-0022") ? 3 : 1,
    inertExtensions: inertExtensions(selects),
  };
}

/** The standards reading: no relation selected. */
export const defaultKernelProfileOptions: KernelProfileOptions = kernelProfileOptions([]);
