/**
 * Kernel codecs, transcribed from `Kernel/IL/Codec.lean` and the Lean derived JSON instances it relies on.
 *
 * The kernel IL's wire form is Lean's derived JSON encoding: a structure is an object, a nullary constructor a
 * string, any other constructor `{"<name>": {<arguments>}}`. Identifiers are plain strings, and a `Value` uses the
 * scenario contract's `variableValue` form. Decoding never throws: it returns a refusal string.
 *
 * The decoders reproduce Lean's acceptance, not only its encoding (toolchain v4.34.1,
 * `Lean/Elab/Deriving/FromToJson.lean` and `Lean/Data/Json/FromToJson/Basic.lean`): a structure field reads
 * through `getObjValD`, so an absent field decodes as `null` and a non-object decodes every field from `null`;
 * a constructor argument reads through `getObjVal?`, so it must be present even when it is an `Option`; a
 * constructor tag is a string or the only key of an object, and a nullary constructor ignores its payload.
 * A parsed number cannot distinguish `1` from `1.0`, a limit of JavaScript's. An integer outside the safe range is
 * refused here, and by Lean's bounded `FromJson Nat` and `FromJson Int` (`Kernel/IL/Codec/Value.lean`), which outrank
 * the arbitrary-precision ones, so both kernels decode the same wire.
 */
import {
  AbnormalScopeEnd,
  AssociationContainerTag,
  CallBindingTag,
  CallBindingTime,
  CalledElementResolution,
  CollectionRead,
  CompensationHandlerFailureTag,
  CompensationOrder,
  CompensationReferenceScope,
  ConditionOrder,
  ConditionalStart,
  ContinuationFailure,
  CycleDialect,
  DeploymentFactKind,
  ImplementationFamily,
  JobDefinitionKind,
  JobSubject,
  type JobDefinitionKey,
  type JobPriorityOverride,
  type Priorities,
  ExtensionForm,
  DecisionResultMapping,
  DeliveryVariables,
  ElementTag,
  ErrorCatchVariables,
  ErrorExitCompensation,
  ErrorPathOutputs,
  Evaluator,
  EventGatewayInstantiation,
  EventRoleTag,
  ExpressionTag,
  GatewayKindTag,
  ImplicitCompensation,
  InstanceCountTag,
  MappingDialect,
  MessageCorrelation,
  ParameterNodeTag,
  MappingSourceTag,
  VariableCopyTag,
  MultiInstanceBinding,
  MultiInstanceCompensation,
  CancelledInstanceCompensation,
  MultiInstanceCount,
  BusinessRuleTask,
  TaskDescription,
  SoleConditionalOutflow,
  EventOutflow,
  LevelEnd,
  LinkCatchInflow,
  GatewayFlows,
  ImplementationKeys,
  CalledBusinessKey,
  StartForm,
  Initiator,
  StructuredParameters,
  TaskOperations,
  ScriptTask,
  ConfiguredTask,
  InclusiveJoinReach,
  BranchSchedule,
  ConditionalRetrigger,
  OvertakenFiring,
  MalformedTimer,
  MessageNames,
  MessageThrowForms,
  DeploymentErrors,
  HandlerEscalation,
  ScopeStart,
  SignalDelivery,
  SignalNames,
  SignalPayload,
  MultiInstanceCounters,
  MultiInstanceInputFailure,
  MultiInstanceFinalBody,
  MultiInstanceBehavior,
  MultiInstanceMode,
  MultiInstanceOutputs,
  Placement,
  RaisedCallOutputs,
  LocalValues,
  OutputContext,
  ScopeKindTag,
  SimpleBooleanTag,
  SubmissionRule,
  TechnicalFailure,
  ThrowTag,
  TimerScheduleTag,
  TransactionMethodTag,
  TransactionMethods,
  TriggerTag,
  UndeclaredWrite,
  InterruptedScopeEnd,
  UnhandledError,
  RootOutputsRerun,
  UnlistedThrow,
  UnlistedTrigger,
  UnreadExpressionTag,
  ValueSourceTag,
  WorkTag,
  assertNever,
  compareStrings,
  type Boundary,
  type EventEnvelope,
  type CallBinding,
  type AssociationContainer,
  type CompensationAssociation,
  type ComplexBehavior,
  type CompensationHandlerFailure,
  type CorrelationCriterion,
  type DefinitionRef,
  type EffectBinding,
  type Connector,
  type ExtensionProperty,
  type FieldInjection,
  type Element,
  type Envelope,
  type EventRole,
  type ExecutionListener,
  type ListenerHandler,
  type ListenerImplementation,
  type TaskListener,
  type TaskProperty,
  ListenerImplementationTag,
  type Expression,
  type Flow,
  type GatewayKind,
  type Header,
  type InstanceCount,
  type FormMetadata,
  type FormRef,
  type Mapping,
  type MessageThrow,
  type MessageTrigger,
  type ParameterEntry,
  type ParameterNode,
  type ParameterScript,
  type MappingSource,
  type VariableCopy,
  type DataStoreRef,
  type ItemDecl,
  type ItemRef,
  type MultiInstance,
  type Bounds,
  type ProfileOptions,
  type Program,
  type QName,
  type ScopeKind,
  type SimpleBoolean,
  type StandardLoop,
  type Subscription,
  type Throw,
  type TimerSchedule,
  type TimerTrigger,
  type TransactionMethod,
  type Trigger,
  type ResourceExpression,
  type ScriptSource,
  ScriptSourceTag,
  type UnreadExpression,
  type ValueSource,
  type Work,
} from "./types.js";
import {
  JuelBinary, JuelCallTag, JuelDateMethod, JuelMethod, JuelNodeTag, JuelUnary, type JuelBinaryNode, type JuelCall, type JuelCallNode,
  type JuelChoiceNode, type JuelComputedCallNode, type JuelFunctionNode, type JuelNode,
} from "./types/juel.js";
import type { Binding } from "../state.js";
import { decisionResource } from "./codec/decision.js";
import {
  accept, bool, entriesFromJson, entryToJson, inductive, int, isObject, leaf, list, mapDecoded, members, nat, objVal, objValD,
  option, pair, refuseDecoding, string, struct, valueCodec, type Codec, type Decoded, type EntryJson, type JsonValue, ShapeTag, type Shape,
} from "./codec/value.js";
export { accept, type EntryJson, isObject, mapDecoded, nat, objVal, objValD, refuseDecoding, string, valueCodec, ShapeTag, type Decoded, type JsonValue, type Shape };

// The kernel IL, in `Kernel.IL.Types` declaration order.

const simpleBoolean = inductive<SimpleBoolean>("SimpleBoolean", {
  [SimpleBooleanTag.Literal]: { value: bool },
  [SimpleBooleanTag.IsPresent]: { name: string },
  [SimpleBooleanTag.IsNull]: { name: string },
  [SimpleBooleanTag.StringEquals]: { name: string, value: string },
});

const juelMethod = members("JuelMethod", JuelMethod);
const juelDateMethod = members("JuelDateMethod", JuelDateMethod);

/**
 * `Kernel.Codec`'s hand-written `JuelCall` instances: a call target travels as the Java method name the reader read,
 * looked up among the listed methods and those of a `dateTime()` chain, whose wire names are the Java names; any other name
 * stays `other`.
 */
const juelCall: Codec<JuelCall> = {
  decode: (json) => {
    const listed = juelMethod.decode(json);
    if (listed.ok) return accept({ tag: JuelCallTag.Listed, method: listed.value });
    const date = juelDateMethod.decode(json);
    if (date.ok) return accept({ tag: JuelCallTag.Date, method: date.value });
    const name = string.decode(json);
    return name.ok ? accept({ tag: JuelCallTag.Other, name: name.value }) : refuseDecoding(`JuelCall: ${name.refusal}`);
  },
  encode: (call) => {
    switch (call.tag) {
      case JuelCallTag.Listed:
      case JuelCallTag.Date:
        return call.method;
      case JuelCallTag.Other:
        return call.name;
    }
    return assertNever(call);
  },
  shape: leaf("x"),
};

const juelNode = inductive<JuelNode>("JuelNode", {
  [JuelNodeTag.Text]: { value: string },
  [JuelNodeTag.Composite]: { parts: list(nat) },
  [JuelNodeTag.Null]: {},
  [JuelNodeTag.Bool]: { value: bool },
  [JuelNodeTag.Integer]: { digits: string },
  [JuelNodeTag.Float]: { lexeme: string },
  [JuelNodeTag.StringLiteral]: { value: string },
  [JuelNodeTag.Identifier]: { name: string },
  [JuelNodeTag.Function]: {
    payload: struct<JuelFunctionNode>("JuelFunctionNode", { qualifier: option(string), name: string, args: list(nat) }),
  },
  [JuelNodeTag.Dot]: { base: nat, property: string },
  [JuelNodeTag.Bracket]: { base: nat, property: nat },
  [JuelNodeTag.Call]: { payload: struct<JuelCallNode>("JuelCallNode", { receiver: nat, target: juelCall, args: list(nat) }) },
  [JuelNodeTag.ComputedCall]: {
    payload: struct<JuelComputedCallNode>("JuelComputedCallNode", { receiver: nat, name: nat, args: list(nat) }),
  },
  [JuelNodeTag.Unary]: { op: members("JuelUnary", JuelUnary), operand: nat },
  [JuelNodeTag.Binary]: {
    payload: struct<JuelBinaryNode>("JuelBinaryNode", { op: members("JuelBinary", JuelBinary), left: nat, right: nat }),
  },
  [JuelNodeTag.Choice]: {
    payload: struct<JuelChoiceNode>("JuelChoiceNode", { condition: nat, whenTrue: nat, whenFalse: nat }),
  },
});

const unreadExpression = inductive<UnreadExpression>("UnreadExpression", {
  [UnreadExpressionTag.Informal]: { body: string },
  [UnreadExpressionTag.Resource]: {
    payload: struct<ResourceExpression>("ResourceExpression", { language: option(string), resource: string, body: string }),
  },
  [UnreadExpressionTag.Unsourced]: {},
});

const scriptSource = inductive<ScriptSource>("ScriptSource", {
  [ScriptSourceTag.Inline]: { text: string },
  [ScriptSourceTag.Resource]: { name: string },
});

const expression = inductive<Expression>("Expression", {
  [ExpressionTag.Literal]: { value: valueCodec },
  [ExpressionTag.SimpleBoolean]: { body: simpleBoolean },
  [ExpressionTag.Variable]: { name: string },
  [ExpressionTag.Juel]: { nodes: list(juelNode) },
  [ExpressionTag.Foreign]: { language: string, source: string },
  [ExpressionTag.Unread]: { form: unreadExpression },
  [ExpressionTag.Script]: { format: string, source: scriptSource },
});

const valueSource = inductive<ValueSource>("ValueSource", {
  [ValueSourceTag.Literal]: { value: string },
  [ValueSourceTag.Expression]: { body: expression },
});

const parameterScript = struct<ParameterScript>("ParameterScript", { format: string, source: option(string), resource: option(string) });

const parameterNode = inductive<ParameterNode>("ParameterNode", {
  [ParameterNodeTag.Value]: { body: expression },
  [ParameterNodeTag.List]: { items: list(nat) },
  [ParameterNodeTag.Map]: {
    entries: list(struct<ParameterEntry>("ParameterEntry", { key: string, keyValue: expression, value: nat })),
  },
  [ParameterNodeTag.Script]: { payload: parameterScript },
  [ParameterNodeTag.Several]: { values: list(nat) },
});

const mappingSource = inductive<MappingSource>("MappingSource", {
  [MappingSourceTag.Expression]: { body: expression },
  [MappingSourceTag.Structured]: { nodes: list(parameterNode) },
});

const mapping = struct<Mapping>("Mapping", {
  target: string,
  source: mappingSource,
  dialect: members("MappingDialect", MappingDialect),
  sources: list(string),
  scopeLocal: bool,
});

const variableCopy = inductive<VariableCopy>("VariableCopy", {
  [VariableCopyTag.Copy]: { mapping },
  [VariableCopyTag.AllVariables]: { scopeLocal: bool },
});

const timerSchedule = inductive<TimerSchedule>("TimerSchedule", {
  [TimerScheduleTag.Duration]: { value: valueSource },
  [TimerScheduleTag.Date]: { value: valueSource },
  [TimerScheduleTag.Cycle]: { value: valueSource, dialect: members("CycleDialect", CycleDialect) },
});

const correlationCriterion = struct<CorrelationCriterion>("CorrelationCriterion", {
  key: string, keyProperties: list(string), property: string, value: expression,
});

const itemRef = struct<ItemRef>("ItemRef", { id: string, isCollection: bool });

const messageTrigger = struct<MessageTrigger>("MessageTrigger", {
  messageRef: option(string),
  name: option(valueSource),
  correlation: list(correlationCriterion),
  interfaceRef: option(string),
  operationRef: option(string),
  itemRef: option(itemRef),
});

const dataStoreRef = struct<DataStoreRef>("DataStoreRef", { store: option(string) });

const itemDecl = struct<ItemDecl>("ItemDecl", {
  id: string, name: option(string), itemRef: option(itemRef), collection: option(bool), unboundReference: bool, unassociated: bool,
  dataStore: option(dataStoreRef),
});

const qName = struct<QName>("QName", { namespace: option(string), localName: string });

const timerTrigger = struct<TimerTrigger>("TimerTrigger", { schedule: timerSchedule, exclusive: option(bool) });

const trigger = inductive<Trigger>("Trigger", {
  [TriggerTag.Timer]: { payload: timerTrigger },
  [TriggerTag.Message]: { payload: messageTrigger },
  [TriggerTag.Signal]: { payload: struct("SignalTrigger", { signalRef: option(qName), name: option(valueSource) }) },
  [TriggerTag.Condition]: {
    payload: struct("ConditionTrigger", { condition: expression, variableName: option(string), variableEvents: list(string) }),
  },
  [TriggerTag.Error]: {
    payload: struct("ErrorTrigger", { code: option(string), codeVariable: option(string), messageVariable: option(string) }),
  },
  [TriggerTag.Escalation]: { payload: struct("EscalationTrigger", { code: option(string), codeVariable: option(string) }) },
  [TriggerTag.Compensation]: {},
  [TriggerTag.Cancel]: {},
  [TriggerTag.Unlisted]: { form: members("UnlistedTrigger", UnlistedTrigger) },
});

const subscription = struct<Subscription>("Subscription", {
  trigger,
  outputs: list(mapping),
  alternatives: list(trigger),
  parallelMultiple: bool,
  definitionRefs: list(string),
  dataOutputs: list(itemDecl),
});

const priorities = struct<Priorities>("Priorities", { job: option(valueSource), task: option(valueSource) });

const jobDefinitionKey = struct<JobDefinitionKey>("JobDefinitionKey", {
  element: string, subject: members("JobSubject", JobSubject), kind: members("JobDefinitionKind", JobDefinitionKind),
});

const fieldInjection = struct<FieldInjection>("FieldInjection", { name: string, stringValue: option(string), expression: option(string) });

const listenerImplementation = inductive<ListenerImplementation>("ListenerImplementation", {
  [ListenerImplementationTag.Handler]: {
    payload: struct<ListenerHandler>("ListenerHandler", {
      family: members("ImplementationFamily", ImplementationFamily),
      text: string,
      delegateRoot: option(string),
      fields: list(fieldInjection),
    }),
  },
  [ListenerImplementationTag.Script]: { payload: parameterScript },
});

const executionListener = struct<ExecutionListener>("ExecutionListener", {
  event: option(string),
  implementation: option(listenerImplementation),
});

const eventEnvelope = struct<EventEnvelope>("EventEnvelope", {
  asyncBefore: bool,
  asyncAfter: bool,
  exclusive: option(bool),
  retryCycles: list(valueSource),
  inputs: list(mapping),
  outputs: list(mapping),
  priorities,
  listeners: list(executionListener),
});

const boundary = struct<Boundary>("Boundary", {
  id: string,
  sourceId: string,
  subscription,
  interrupting: bool,
  outgoing: list(string),
  envelope: eventEnvelope,
});

const effectBinding = struct<EffectBinding>("EffectBinding", { protocol: string, operation: string });
const extensionProperty = struct<ExtensionProperty>("ExtensionProperty", { name: option(string), value: option(string) });
const connector = struct<Connector>("Connector", { id: string, inputs: list(mapping), outputs: list(mapping) });

const throwRecord = inductive<Throw>("Throw", {
  [ThrowTag.None]: {},
  [ThrowTag.Message]: {
    payload: struct<MessageThrow>("MessageThrow", {
      binding: option(effectBinding),
      messageRef: option(string),
      operationRef: option(string),
      keyed: bool,
      delegateRoot: option(string),
      fields: list(fieldInjection),
      payload: list(mapping),
      implementation: option(string),
      resultVariable: option(string),
      properties: list(extensionProperty),
      connector: option(connector),
    }),
  },
  [ThrowTag.Signal]: {
    payload: struct("SignalThrow", {
      signalRef: option(qName),
      name: option(valueSource),
      payload: list(variableCopy),
      businessKey: option(expression),
      asynchronous: bool,
    }),
  },
  [ThrowTag.Error]: { payload: struct("ErrorThrow", { code: option(string), message: option(valueSource) }) },
  [ThrowTag.Escalation]: { payload: struct("EscalationThrow", { code: option(string) }) },
  [ThrowTag.Compensation]: { payload: struct("CompensationThrow", { activity: option(string), waitForCompletion: bool }) },
  [ThrowTag.Cancel]: {},
  [ThrowTag.Terminate]: {},
  [ThrowTag.Unlisted]: { form: members("UnlistedThrow", UnlistedThrow) },
});

const callBinding = inductive<CallBinding>("CallBinding", {
  [CallBindingTag.Latest]: {},
  [CallBindingTag.Deployment]: {},
  [CallBindingTag.Version]: { value: valueSource },
  [CallBindingTag.VersionTag]: { value: valueSource },
});

const formRef = struct<FormRef>("FormRef", { key: string, binding: option(string), version: option(string) });
const formMetadata = struct<FormMetadata>("FormMetadata", { key: option(valueSource), fields: list(pair(string, string)), ref: option(formRef) });

const declaredImplementation = struct("DeclaredImplementation", {
  family: members("ImplementationFamily", ImplementationFamily),
  text: string,
  topic: option(valueSource),
  errorDefinitions: list(struct("ExternalErrorDefinition", {
    errorRef: option(string), code: option(string), expression: option(expression), codeVariable: option(string), messageVariable: option(string),
  })),
});

const work = inductive<Work>("Work", {
  [WorkTag.None]: {},
  [WorkTag.Manual]: {},
  [WorkTag.User]: {
    payload: struct("UserWork", {
      name: option(valueSource),
      assignee: option(valueSource),
      candidateUsers: list(valueSource),
      candidateGroups: list(valueSource),
      form: formMetadata,
      dueDate: option(valueSource),
      followUpDate: option(valueSource),
      priority: option(valueSource),
      description: option(valueSource),
      taskListeners: list(struct<TaskListener>("TaskListener", {
        event: option(string), id: option(string), implementation: option(listenerImplementation), timer: option(timerTrigger),
      })),
      properties: list(struct<TaskProperty>("TaskProperty", { id: string, name: option(string), write: option(mapping) })),
    }),
  },
  [WorkTag.Receive]: {
    payload: struct("ReceiveWork", { message: messageTrigger, instantiate: bool, dataOutputs: list(itemDecl), outputSets: nat }),
  },
  [WorkTag.Service]: {
    payload: struct("ServiceWork", {
      protocol: string,
      operation: string,
      keyed: bool,
      declared: option(declaredImplementation),
      delegateRoot: option(string),
      resultVariable: option(string),
      fields: list(fieldInjection),
      taskDefinition: bool,
      properties: list(extensionProperty),
      connector: option(connector),
    }),
  },
  [WorkTag.Send]: {
    payload: struct("SendWork", {
      binding: effectBinding,
      declared: option(declaredImplementation),
      delegateRoot: option(string),
      resultVariable: option(string),
      fields: list(fieldInjection),
      recipient: option(valueSource),
      correlation: list(correlationCriterion),
      messageRef: option(string),
      operationRef: option(string),
      properties: list(extensionProperty),
      connector: option(connector),
    }),
  },
  [WorkTag.Script]: {
    payload: struct("ScriptWork", { format: option(string), source: option(string), resultVariable: option(string), resource: option(string) }),
  },
  [WorkTag.Rule]: {
    payload: struct("RuleWork", {
      decision: valueSource,
      resultVariable: option(string),
      binding: callBinding,
      resultMapping: members("DecisionResultMapping", DecisionResultMapping),
      tenant: option(valueSource),
    }),
  },
  [WorkTag.Call]: {
    payload: struct("CallWork", {
      calledElement: valueSource,
      calledQName: option(qName),
      binding: callBinding,
      tenant: option(valueSource),
      businessKeys: list(expression),
      inputs: list(variableCopy),
      outputs: list(variableCopy),
    }),
  },
});

const multiInstance = struct<MultiInstance>("MultiInstance", {
  mode: members("MultiInstanceMode", MultiInstanceMode),
  count: inductive<InstanceCount>("InstanceCount", {
    [InstanceCountTag.Collection]: { items: expression },
    [InstanceCountTag.Cardinality]: { count: expression },
    [InstanceCountTag.CountAndCollection]: { count: expression, items: expression },
    [InstanceCountTag.Absent]: {},
  }),
  elementVariable: option(string),
  completionCondition: option(expression),
  inputDataItem: option(string),
  outputDataItem: option(string),
  outputCollection: option(string),
  asyncBefore: bool,
  asyncAfter: bool,
  exclusive: option(bool),
  retryCycles: list(valueSource),
  loopDataInputRef: option(string),
  inputDataItemName: option(string),
  associations: list(mapping),
  behavior: members("MultiInstanceBehavior", MultiInstanceBehavior),
  oneBehaviorEventRef: option(string),
  noneBehaviorEventRef: option(string),
  complexBehaviors: list(struct<ComplexBehavior>("ComplexBehavior", { condition: expression, throwsEvent: bool })),
});

const standardLoop = struct<StandardLoop>("StandardLoop", {
  loopCondition: option(expression),
  testBefore: bool,
  loopMaximum: option(int),
});

const envelope = struct<Envelope>("Envelope", {
  incoming: list(string),
  outgoing: list(string),
  inputs: list(mapping),
  outputs: list(mapping),
  boundaries: list(boundary),
  multiInstance: option(multiInstance),
  compensationHandlers: list(string),
  compensationAssociations: list(struct<CompensationAssociation>("CompensationAssociation", {
    handler: string,
    declaredIn: inductive<AssociationContainer>("AssociationContainer", {
      [AssociationContainerTag.Process]: { id: string },
      [AssociationContainerTag.Scope]: { id: string },
    }),
  })),
  forCompensation: bool,
  defaultFlow: option(string),
  asyncBefore: bool,
  asyncAfter: bool,
  exclusive: option(bool),
  retryCycles: list(valueSource),
  standardLoop: option(standardLoop),
  priorities,
  listeners: list(executionListener),
});

const transactionMethod = inductive<TransactionMethod>("TransactionMethod", {
  [TransactionMethodTag.Compensate]: {},
  [TransactionMethodTag.Store]: {},
  [TransactionMethodTag.Image]: {},
  [TransactionMethodTag.Other]: { uri: string },
});

const scopeKind = inductive<ScopeKind>("ScopeKind", {
  [ScopeKindTag.Embedded]: {},
  [ScopeKindTag.Transaction]: { payload: struct("TransactionScope", { method: transactionMethod }) },
  [ScopeKindTag.EventSubProcess]: { start: subscription, interrupting: bool },
});

const eventRole = inductive<EventRole>("EventRole", {
  [EventRoleTag.Catch]: { subscription },
  [EventRoleTag.Throw]: { record: throwRecord },
  [EventRoleTag.LinkCatch]: { name: string },
  [EventRoleTag.LinkThrow]: { name: string },
});

const gatewayKind = inductive<GatewayKind>("GatewayKind", {
  [GatewayKindTag.Exclusive]: { candidates: list(string), default: option(string) },
  [GatewayKindTag.Parallel]: {},
  [GatewayKindTag.Inclusive]: { candidates: list(string), default: option(string) },
  [GatewayKindTag.EventBased]: { instantiation: members("EventGatewayInstantiation", EventGatewayInstantiation) },
});

const definitionRef = struct<DefinitionRef>("DefinitionRef", {
  key: string,
  namespace: option(string),
  version: option(nat),
  versionTag: option(string),
  deployment: option(nat),
  tenant: option(string),
  sourceSha256: option(string),
});

const header = struct<Header>("Header", {
  id: string,
  origin: struct("ElementOrigin", { definition: option(definitionRef), sourceId: string }),
  sourceType: string,
  parent: option(string),
});

const element = inductive<Element>("Element", {
  [ElementTag.Activity]: { header, payload: struct("ActivityPayload", { work, envelope }) },
  [ElementTag.Scope]: {
    header,
    payload: struct("ScopePayload", {
      kind: scopeKind, children: list(string), localVariables: list(string), items: list(string), envelope,
    }),
  },
  [ElementTag.Event]: {
    header,
    payload: struct("EventPayload", {
      role: eventRole,
      placement: members("Placement", Placement),
      incoming: list(string),
      outgoing: list(string),
      alternativeThrows: list(throwRecord),
      definitionRefs: list(string),
      envelope: eventEnvelope,
    }),
  },
  [ElementTag.Gateway]: {
    header,
    payload: struct("GatewayPayload", { kind: gatewayKind, incoming: list(string), outgoing: list(string), envelope: eventEnvelope }),
  },
  [ElementTag.Start]: {
    header,
    payload: struct("StartPayload", {
      subscription: option(subscription),
      outgoing: list(string),
      initiator: option(string),
      form: formMetadata,
      envelope: eventEnvelope,
    }),
  },
});

const flow = struct<Flow>("Flow", {
  id: string, source: string, target: string, condition: option(expression), immediate: bool, listeners: list(executionListener),
});

const compensationHandlerFailure = inductive<CompensationHandlerFailure>("CompensationHandlerFailure", {
  [CompensationHandlerFailureTag.FailsInstance]: {},
  [CompensationHandlerFailureTag.Selected]: { code: string },
  [CompensationHandlerFailureTag.PropagatesFromHandler]: {},
});

const profileOptions = struct<ProfileOptions>("ProfileOptions", {
  relations: list(string),
  evaluator: members("Evaluator", Evaluator),
  submission: members("SubmissionRule", SubmissionRule),
  scopeChainSubmissionBytes: option(nat),
  bounds: struct<Bounds>("Bounds", {
    containerLevels: nat, containerMembers: nat, valueNodes: nat, canonicalBytes: nat, textBytes: nat, keyBytes: nat,
    instanceIdentityBytes: nat, scriptAnswers: nat, listenerAnswers: nat, scriptOperations: nat, closureSteps: nat, closureWork: nat,
  }),
  undeclaredWrite: members("UndeclaredWrite", UndeclaredWrite),
  errorPathOutputs: members("ErrorPathOutputs", ErrorPathOutputs),
  raisedCallOutputs: members("RaisedCallOutputs", RaisedCallOutputs),
  technicalFailure: members("TechnicalFailure", TechnicalFailure),
  incidentProcessCancellation: bool,
  continuationFailure: members("ContinuationFailure", ContinuationFailure),
  conditionOrder: members("ConditionOrder", ConditionOrder),
  messageCorrelation: members("MessageCorrelation", MessageCorrelation),
  deliveryVariables: members("DeliveryVariables", DeliveryVariables),
  multiInstanceFinalBody: members("MultiInstanceFinalBody", MultiInstanceFinalBody),
  multiInstanceOutputs: members("MultiInstanceOutputs", MultiInstanceOutputs),
  compensationOrder: members("CompensationOrder", CompensationOrder),
  compensationHandlerFailure,
  implicitCompensation: members("ImplicitCompensation", ImplicitCompensation),
  errorExitCompensation: members("ErrorExitCompensation", ErrorExitCompensation),
  multiInstanceCompensation: members("MultiInstanceCompensation", MultiInstanceCompensation),
  cancelledInstanceCompensation: members("CancelledInstanceCompensation", CancelledInstanceCompensation),
  transactionMethods: members("TransactionMethods", TransactionMethods),
  compensationReferenceScope: members("CompensationReferenceScope", CompensationReferenceScope),
  abnormalScopeEnd: members("AbnormalScopeEnd", AbnormalScopeEnd),
  interruptedScopeEnd: members("InterruptedScopeEnd", InterruptedScopeEnd),
  unhandledError: members("UnhandledError", UnhandledError),
  rootOutputsRerun: members("RootOutputsRerun", RootOutputsRerun),
  errorCatchVariables: members("ErrorCatchVariables", ErrorCatchVariables),
  callBindingTime: members("CallBindingTime", CallBindingTime),
  timerZone: option(string),
  multiInstanceBinding: members("MultiInstanceBinding", MultiInstanceBinding),
  localValues: members("LocalValues", LocalValues),
  outputContext: members("OutputContext", OutputContext),
  multiInstanceCounters: members("MultiInstanceCounters", MultiInstanceCounters),
  multiInstanceInputFailure: members("MultiInstanceInputFailure", MultiInstanceInputFailure),
  multiInstanceCount: members("MultiInstanceCount", MultiInstanceCount),
  multiInstanceCollection: members("CollectionRead", CollectionRead),
  businessRuleTask: members("BusinessRuleTask", BusinessRuleTask),
  scriptTask: members("ScriptTask", ScriptTask),
  configuredTask: members("ConfiguredTask", ConfiguredTask),
  inclusiveJoinReach: members("InclusiveJoinReach", InclusiveJoinReach),
  branchSchedule: members("BranchSchedule", BranchSchedule),
  conditionalRetrigger: members("ConditionalRetrigger", ConditionalRetrigger),
  overtakenFiring: members("OvertakenFiring", OvertakenFiring),
  malformedTimer: members("MalformedTimer", MalformedTimer),
  messageNames: members("MessageNames", MessageNames),
  scopeStart: members("ScopeStart", ScopeStart),
  signalNames: members("SignalNames", SignalNames),
  signalPayload: members("SignalPayload", SignalPayload),
  signalDelivery: members("SignalDelivery", SignalDelivery),
  conditionalStart: members("ConditionalStart", ConditionalStart),
  calledElementResolution: members("CalledElementResolution", CalledElementResolution),
  messageThrowForms: members("MessageThrowForms", MessageThrowForms),
  deploymentErrors: members("DeploymentErrors", DeploymentErrors),
  handlerEscalation: members("HandlerEscalation", HandlerEscalation),
  taskDescription: members("TaskDescription", TaskDescription),
  soleConditionalOutflow: members("SoleConditionalOutflow", SoleConditionalOutflow),
  eventOutflow: members("EventOutflow", EventOutflow),
  levelEnd: members("LevelEnd", LevelEnd),
  linkCatchInflow: members("LinkCatchInflow", LinkCatchInflow),
  gatewayFlows: members("GatewayFlows", GatewayFlows),
  implementationKeys: members("ImplementationKeys", ImplementationKeys),
  calledBusinessKey: members("CalledBusinessKey", CalledBusinessKey),
  startForm: members("StartForm", StartForm),
  initiator: members("Initiator", Initiator),
  structuredParameters: members("StructuredParameters", StructuredParameters),
  taskOperations: members("TaskOperations", TaskOperations),
  defaultRetryCycle: option(string),
  defaultJobRetries: nat,
  inertExtensions: list(struct("InertExtension", { name: qName, form: members("ExtensionForm", ExtensionForm), readOn: list(string) })),
});

const program = struct<Program>("Program", {
  identity: struct("ProgramIdentity", {
    processId: string, namespace: option(string), sourceSha256: string, profile: string, deployment: option(nat),
    version: option(nat), versionTag: option(string), tenant: option(string),
  }),
  options: profileOptions,
  elements: list(element),
  flows: list(flow),
  variables: list(string),
  processes: list(struct("CalledProcess", {
    definition: definitionRef,
    children: list(string),
    variables: list(string),
    executable: bool,
    declarations: list(itemDecl),
    priorities,
    listeners: list(executionListener),
  })),
  executable: bool,
  decisionResources: list(decisionResource),
  scriptResources: list(struct("ScriptResource", { name: string, sourceSha256: string, text: string })),
  retainedExtensions: list(struct("RetainedExtension", {
    name: qName, elementType: string, element: string, form: members("ExtensionForm", ExtensionForm),
  })),
  declarations: list(itemDecl),
  deploymentFacts: list(struct("DeploymentFact", { kind: members("DeploymentFactKind", DeploymentFactKind), element: option(string) })),
  priorities,
  listeners: list(executionListener),
  jobPriorityOverrides: list(struct<JobPriorityOverride>("JobPriorityOverride", { definition: jobDefinitionKey, priority: string })),
});

/** A kernel IL program, strictly (`Kernel.Codec.programFromJson`). */
export function decodeProgram(json: unknown): Decoded<Program> {
  return strictly(program.decode, program.encode, json);
}

export function encodeProgram(value: Program): JsonValue {
  return program.encode(value);
}

/** A job definition's key, strictly (Lean's derived `FromJson JobDefinitionKey`), as a population command names it. */
export function decodeJobDefinitionKey(json: unknown): Decoded<JobDefinitionKey> {
  return strictly(jobDefinitionKey.decode, jobDefinitionKey.encode, json);
}

/** What an element's codec reads (`codec/value.ts#Shape`). */
export const elementShape: Shape = element.shape;

/** An IL expression, strictly (`Codec.strictly` over Lean's derived `FromJson Expression`). */
export function decodeExpression(json: unknown): Decoded<Expression> {
  return strictly(expression.decode, expression.encode, json);
}

/** Lean's derived `ToJson Expression`, which the definition capabilities publish for a correlation criterion. */
export function encodeExpression(value: Expression): JsonValue {
  return expression.encode(value);
}

// Scenario stimuli and bindings, as `Kernel.Codec` reads and writes them.

/** `[{name, value}]`, the scenario contract's variable bindings. */
export function bindingsFromJson(json: unknown): Decoded<readonly Binding[]> {
  return nestsTooDeep(json) ? refuseDecoding(tooDeep) : entriesFromJson(json);
}

export function bindingsToJson(bindings: readonly Binding[]): readonly EntryJson[] {
  return bindings.map(entryToJson);
}

/*
 * Strict decoding (`Kernel.Codec`): a codec input is accepted only when its text repeats no key and its JSON is exactly
 * the canonical encoding of the value it decodes to; every refusal begins with one of these stable codes.
 */

export enum CodecRefusalCode {
  DuplicateField = "codec.duplicateField",
  UnknownField = "codec.unknownField",
  MissingField = "codec.missingField",
  Malformed = "codec.malformed",
  Depth = "codec.depth",
}

/**
 * The most levels of arrays and objects a decoded document nests (CIB-LIM-0210). The decoders, the canonical encoding
 * and its comparison recurse over a document before any bound of the profile is read, so every strict decoding, and
 * every list of bindings a host hands over by itself, passes `nestsTooDeep` first. A value inside the profile's four
 * containers takes at most 15 levels, and the fixed forms around it fewer than 30.
 */
export const jsonDepthLimit = 200;

const tooDeep = `${CodecRefusalCode.Depth}: more than ${jsonDepthLimit} levels of arrays and objects`;

/** Whether `json` nests deeper than `jsonDepthLimit`, read level by level, so that the reading has no depth of its own. */
export function nestsTooDeep(json: unknown): boolean {
  const containers = (values: readonly unknown[]): object[] =>
    values.filter((value): value is object => typeof value === "object" && value !== null);
  let level = containers([json]);
  for (let depth = 0; level.length > 0; depth += 1) {
    if (depth === jsonDepthLimit) return true;
    level = level.flatMap((container) => containers(Object.values(container)));
  }
  return false;
}

/** Prefix a refusal that carries no code with `codec.malformed`. */
export function coded(refusal: string): string {
  return refusal.startsWith("codec.") ? refusal : `${CodecRefusalCode.Malformed}: ${refusal}`;
}

/** Object members in `text`: each member has the one `:` outside a string. */
function textMembers(text: string): number {
  let count = 0;
  let inString = false;
  let escaped = false;
  for (const char of text) {
    if (inString) {
      if (escaped) escaped = false;
      else if (char === "\\") escaped = true;
      else inString = char !== '"';
    } else if (char === '"') inString = true;
    else if (char === ":") count += 1;
  }
  return count;
}

function jsonMembers(json: unknown): number {
  if (Array.isArray(json)) return json.reduce((count: number, item: unknown) => count + jsonMembers(item), 0);
  if (!isObject(json)) return 0;
  return Object.values(json).reduce((count: number, value) => count + jsonMembers(value), Object.keys(json).length);
}

/** `JSON.parse`, refusing a text whose objects repeat a key: parsing keeps one member per key, so the text then has
 * more members than the parsed JSON. */
export function parseStrict(text: string): Decoded<unknown> {
  let json: unknown;
  try {
    json = JSON.parse(text);
  } catch (error) {
    return refuseDecoding(coded(error instanceof Error ? error.message : String(error)));
  }
  if (nestsTooDeep(json)) return refuseDecoding(tooDeep);
  return textMembers(text) === jsonMembers(json) ? accept(json) : refuseDecoding(`${CodecRefusalCode.DuplicateField}: an object repeats a key`);
}

const sortedKeys = (json: Readonly<Record<string, unknown>>): string[] => Object.keys(json).sort(compareStrings);

/** The first place `input` departs from the key structure of `canonical`, in key order, else `null`. */
export function shapeRefusal(path: string, input: unknown, canonical: unknown): string | null {
  if (isObject(input) && isObject(canonical)) {
    const given = sortedKeys(input);
    const expected = sortedKeys(canonical);
    const unknown = given.find((key) => !Object.hasOwn(canonical, key));
    if (unknown !== undefined) return `${CodecRefusalCode.UnknownField}: ${path}.${unknown}`;
    const missing = expected.find((key) => !Object.hasOwn(input, key));
    if (missing !== undefined) return `${CodecRefusalCode.MissingField}: ${path}.${missing}`;
    for (const key of expected) {
      const refusal = shapeRefusal(`${path}.${key}`, input[key], canonical[key]);
      if (refusal !== null) return refusal;
    }
    return null;
  }
  if (Array.isArray(input) && Array.isArray(canonical)) {
    for (let index = 0; index < Math.min(input.length, canonical.length); index += 1) {
      const refusal = shapeRefusal(`${path}[${index}]`, input[index], canonical[index]);
      if (refusal !== null) return refusal;
    }
    return null;
  }
  return isObject(input) ? `${CodecRefusalCode.Malformed}: ${path} is an object` : null;
}

/** Decode `json` through `decode` and accept it only in the canonical encoding `encode` gives. */
export function strictly<T>(decode: (json: unknown) => Decoded<T>, encode: (value: T) => JsonValue, json: unknown): Decoded<T> {
  if (nestsTooDeep(json)) return refuseDecoding(tooDeep);
  const decoded = decode(json);
  if (!decoded.ok) return refuseDecoding(coded(decoded.refusal));
  const refusal = shapeRefusal("$", json, encode(decoded.value));
  return refusal === null ? decoded : refuseDecoding(refusal);
}
