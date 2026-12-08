/**
 * The kernel IL's wire form, Lean's derived JSON encoding of `Kernel/IL/Types.lean`: a structure is an object with
 * every field, a nullary constructor a string, any other constructor `{"<name>": {<arguments>}}`. The reader builds
 * this form directly so `@bpmn-lean/bpmn-source` needs no dependency on the kernel package.
 */
import { bpmnElementTypes } from "./element-types.js";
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
  transactionMethods: "compensateOnly" | "compatibilityAsCompensate";
  compensationReferenceScope: "visible" | "eventSubProcessParent";
  abnormalScopeEnd: "withoutOutflow" | "completesNormally";
  unhandledError: "failsInstance" | "endsThrowingPath";
  errorCatchVariables: "refused" | "eventScope";
  callBindingTime: "programAssembly" | "invocation";
  timerZone: string | null;
  multiInstanceBinding: "dataAssociations" | "loopReferences";
  effectResultValues: "outputSet" | "activityLocals";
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
  startOutflow: "required" | "endsPath";
  levelEnd: "required" | "implicit";
  linkCatchInflow: "refused" | "passesOn";
  gatewayFlows: "mergeOrSplit" | "passThrough";
  implementationKeys: "refused" | "opaque";
  calledBusinessKey: "refused" | "evaluated";
  startForm: "refused" | "initialMetadata";
  initiator: "refused" | "installsActor";
  structuredParameters: "refused" | "built";
  defaultRetryCycle: string | null;
  inertExtensions: { name: { namespace: string | null; localName: string }; form: "attribute" | "element"; readOn: string[] }[];
}>;

/** The kernel IL's `Bounds` in its wire form. */
export type KernelBounds = Readonly<{
  containerLevels: number;
  containerMembers: number;
  valueNodes: number;
  canonicalBytes: number;
  textBytes: number;
  instanceIdentityBytes: number;
}>;

/**
 * The value bounds every profile carries: the kernel's `Bounds` defaults, which this package may not import, so the
 * bound-agreement guard (`scripts/kernel-guards-bounds.ts`) fails when the two disagree. One portable value's
 * canonical bytes also bound a scope-chain submission (`NSD-TASK-01`).
 */
const valueBounds: KernelBounds = {
  containerLevels: 4, containerMembers: 32, valueNodes: 256, canonicalBytes: 16384, textBytes: 1024, instanceIdentityBytes: 1024,
};

/** CIB's extension namespace (`BpmnParse.CAMUNDA_BPMN_EXTENSIONS_NS`). */
export const camundaNamespace = "http://camunda.org/schema/1.0/bpmn";
/** The Camunda Modeler's namespace, which CIB never reads (`util/xml/Element.java:130-136`). */
const modelerNamespace = "http://camunda.org/schema/modeler/1.0";

type InertExtensionJson = KernelProfileOptions["inertExtensions"][number];
/** The entry of an item inert on exactly the element types `inertOn`: its `readOn` is every other BPMN element type. */
const inertEntry = (form: InertExtensionJson["form"], inertOn: readonly BpmnElementType[], namespace: string, localName: string): InertExtensionJson =>
  ({ name: { namespace, localName }, form, readOn: bpmnElementTypes.filter((type) => !inertOn.includes(type)) });

/**
 * The element types whose `camunda:properties` CIB never reads (CIB-AGR-0037): it reads them only for an external task,
 * from a Service, Send or Business Rule Task or a Message throw's Event (`BpmnParse.java:2264-2283`, `:2553-2561`), and
 * this table cannot tell an external binding apart, so those five types stay refused.
 */
const propertiesInertTypes: readonly BpmnElementType[] = [
  "bpmn:Process", "bpmn:SubProcess", "bpmn:Transaction", "bpmn:CallActivity", "bpmn:Task", "bpmn:UserTask",
  "bpmn:ManualTask", "bpmn:ScriptTask", "bpmn:ReceiveTask", "bpmn:StartEvent", "bpmn:IntermediateCatchEvent",
  "bpmn:BoundaryEvent", "bpmn:ExclusiveGateway", "bpmn:ParallelGateway", "bpmn:InclusiveGateway",
  "bpmn:EventBasedGateway", "bpmn:SequenceFlow",
];

/**
 * The element types the table lists a misplaced Camunda attribute on (CIB-AGR-0034, CIB-AGR-0038): the Definitions, the
 * Process and every flow node and Sequence Flow the reader admits (`flowElementKinds`, `model.ts`, but its data
 * declarations). Each listed type is one entry per name in every program, so every other element type keeps
 * `extension.retained` until a model needs it.
 */
const attributeHosts: readonly BpmnElementType[] = [
  "bpmn:Definitions", "bpmn:Process", "bpmn:SubProcess", "bpmn:Transaction", "bpmn:CallActivity", "bpmn:Task",
  "bpmn:UserTask", "bpmn:ManualTask", "bpmn:ScriptTask", "bpmn:ReceiveTask", "bpmn:ServiceTask", "bpmn:SendTask",
  "bpmn:BusinessRuleTask", "bpmn:StartEvent", "bpmn:IntermediateCatchEvent", "bpmn:IntermediateThrowEvent",
  "bpmn:BoundaryEvent", "bpmn:EndEvent", "bpmn:ExclusiveGateway", "bpmn:ParallelGateway", "bpmn:InclusiveGateway",
  "bpmn:EventBasedGateway", "bpmn:SequenceFlow",
];

/**
 * The element types whose own attributes `parseServiceTaskLike` reads (`BpmnParse.java:2264-2275`, from `:2240`, `:2331`
 * and `:2514`). The table cannot tell a Business Rule Task's DMN binding or a Send Task without an implementation apart,
 * so all three stay read. A Message throw's implementation is its Event Definition's (`:1648`, `:3178`), a type the
 * table never lists, so the throw Event's own attributes are unread.
 */
const serviceTaskLike: readonly BpmnElementType[] = ["bpmn:ServiceTask", "bpmn:SendTask", "bpmn:BusinessRuleTask"];

/**
 * Each attribute of CIB's Java and external task implementation with the `attributeHosts` CIB reads it on
 * (CIB-AGR-0038): the selection `isServiceTaskLike` and `parseServiceTaskLike` read (`:4763-4770`, `:2271-2274`), an
 * external task's `topic` and `taskPriority` (`:2558-2559`), the Process's default `taskPriority` (`:632`), and the
 * result variable and its legacy name, which a Script Task reads too (`parseResultVariable`, `:2202`, `:2221-2228`).
 */
const implementationReaders: ReadonlyArray<readonly [localName: string, readers: readonly BpmnElementType[]]> = [
  ["class", serviceTaskLike], ["delegateExpression", serviceTaskLike], ["expression", serviceTaskLike],
  ["type", serviceTaskLike], ["topic", serviceTaskLike], ["taskPriority", [...serviceTaskLike, "bpmn:Process"]],
  ["resultVariable", [...serviceTaskLike, "bpmn:ScriptTask"]], ["resultVariableName", [...serviceTaskLike, "bpmn:ScriptTask"]],
];

/**
 * AD1's inert table of the selected relations, one register entry per item: each lists the expanded names and forms
 * CIB gives no effect at the observation boundary, and the element types it is not inert on.
 */
function inertExtensions(selects: (id: string) => boolean): InertExtensionJson[] {
  return [
    ...(selects("CIB-AGR-0034") ? [inertEntry("attribute", attributeHosts, camundaNamespace, "historyTimeToLive")] : []),
    ...(selects("CIB-AGR-0035") ? [inertEntry("attribute", ["bpmn:Process"], camundaNamespace, "isStartableInTasklist")] : []),
    ...(selects("CIB-AGR-0036") ? [inertEntry("attribute", ["bpmn:Definitions"], modelerNamespace, "executionPlatform"),
      inertEntry("attribute", ["bpmn:Definitions"], modelerNamespace, "executionPlatformVersion")] : []),
    ...(selects("CIB-AGR-0037") ? [inertEntry("element", propertiesInertTypes, camundaNamespace, "properties")] : []),
    ...(selects("CIB-AGR-0038") ? implementationReaders.map(([localName, readers]) =>
      inertEntry("attribute", attributeHosts.filter((type) => !readers.includes(type)), camundaNamespace, localName)) : []),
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
    transactionMethods: selects("CIB-INT-0039") ? "compatibilityAsCompensate" : "compensateOnly",
    compensationReferenceScope: selects("CIB-EXT-0047") ? "eventSubProcessParent" : "visible",
    abnormalScopeEnd: selects("CIB-INT-0007") ? "completesNormally" : "withoutOutflow",
    unhandledError: selects("CIB-INT-0013") ? "endsThrowingPath" : "failsInstance",
    errorCatchVariables: selects("CIB-EXT-0028") ? "eventScope" : "refused",
    callBindingTime: "programAssembly",
    timerZone: null,
    multiInstanceBinding: selects("CIB-INT-0014") ? "loopReferences" : "dataAssociations",
    effectResultValues: selects("CIB-EXT-0015") ? "activityLocals" : "outputSet",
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
    // No relation selects these yet: A4 the handler escalation reading and the job model's stage the engine-wide default
    // cycle (AD8); each alternative is refused at admission until then.
    handlerEscalation: "passesHandler",
    implementationKeys: selects("CIB-EXT-0061") ? "opaque" : "refused",
    calledBusinessKey: selects("CIB-EXT-0059") ? "evaluated" : "refused",
    startForm: selects("CIB-EXT-0060") ? "initialMetadata" : "refused",
    initiator: selects("CIB-EXT-0062") ? "installsActor" : "refused",
    structuredParameters: selects("CIB-EXT-0063") ? "built" : "refused",
    taskDescription: selects("CIB-EXT-0050") ? "published" : "informational",
    soleConditionalOutflow: selects("CIB-EXT-0053") ? "evaluated" : "refused",
    startOutflow: selects("CIB-EXT-0054") ? "endsPath" : "required",
    levelEnd: selects("CIB-EXT-0055") ? "implicit" : "required",
    linkCatchInflow: selects("CIB-EXT-0056") ? "passesOn" : "refused",
    gatewayFlows: selects("CIB-EXT-0057") ? "passThrough" : "mergeOrSplit",
    defaultRetryCycle: null,
    inertExtensions: inertExtensions(selects),
  };
}

/** The standards reading: no relation selected. */
export const defaultKernelProfileOptions: KernelProfileOptions = kernelProfileOptions([]);
