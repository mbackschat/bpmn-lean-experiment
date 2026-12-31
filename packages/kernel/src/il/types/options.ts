/**
 * Profile options, transcribed from `Kernel/IL/Types/Options.lean`: one enumerated field per decision point the
 * kernel's behaviour branches on, plus the relation identifiers as provenance; every default is the standards reading.
 * The kernel never reads a profile identifier. Part of `il/types.ts`, which re-exports it.
 */
export enum SubmissionRule {
  /** BPMN 2.0.2 §10.4.1. */
  OutputSet = "outputSet",
  /** CIB-EXT-0005, CIB-EXT-0010. */
  InstallsVariables = "installsVariables",
}

export enum UndeclaredWrite {
  /** BPMN 2.0.2 §10.4.1: a target is a declared item. */
  Refused = "refused",
  /**
   * CIB-EXT-0005, CIB-EXT-0007, CIB-EXT-0009, CIB-EXT-0020: each selects a CIB write that creates an undeclared name as
   * a process variable (`AbstractVariableScope.setVariable`).
   */
  AtInstanceRoot = "atInstanceRoot",
}

export enum ErrorPathOutputs {
  /** BPMN 2.0.2 §13.3.2. */
  None = "none",
  /** CIB-EXT-0004, CIB-EXT-0009, CIB-EXT-0016. */
  Mapped = "mapped",
}

/**
 * Whether a Call writes its output mappings when an Error or Escalation raised in its called instance reaches the
 * called root.
 */
export enum RaisedCallOutputs {
  /** BPMN 2.0.2 §10.3.6, §13.3.2: an abnormally ended Call maps no outputs. */
  None = "none",
  /** CIB-EXT-0034: once per crossing of a called root, innermost first, before that root's catcher runs. */
  AtCalledRoot = "atCalledRoot",
}

export enum TechnicalFailure {
  /** No BPMN meaning (§13.3.3 defines only a fault). */
  HostFailure = "hostFailure",
  /** CIB-EXT-0013, CIB-OP-0008, CIB-CFG-0008. */
  Incident = "incident",
}

export enum ContinuationFailure {
  /** CIB-OP-0004. */
  RolledBack = "rolledBack",
  /** Proposed CIB-EXT-0026. */
  Incident = "incident",
}

export enum MessageCorrelation {
  /** BPMN 2.0.2 §8.4.2, CIB-LIM-0002. */
  ModeledKey = "modeledKey",
  /** PC-MESSAGE-08. */
  ApiCriteria = "apiCriteria",
}

export enum DeliveryVariables { MappedOnly = "mappedOnly", Installs = "installs" }

export enum MultiInstanceFinalBody {
  /** BPMN 2.0.2 §13.3.7. */
  ConditionEveryCompletion = "conditionEveryCompletion",
  ModeSpecific = "modeSpecific",
}

export enum MultiInstanceOutputs {
  /** BPMN 2.0.2 §13.3.7. */
  Aggregates = "aggregates",
  /** CIB-LIM-0001. */
  None = "none",
}

export enum CompensationOrder {
  /** BPMN 2.0.2 §13.5.5: a handler whose subject a Sequence Flow leads to completes before its predecessor's starts. */
  Dependency = "dependency",
  /** CIB signals every handler of a trigger at once (`CompensationUtil.java:55-88`). */
  AllAtOnce = "allAtOnce",
}

export enum CompensationHandlerFailureTag {
  /** COMPH-FAIL-01. */
  FailsInstance = "failsInstance",
  Selected = "selected",
  /**
   * An Error or Escalation leaving a handler is searched through the handler's own model scopes: its compensation
   * context stands for the subject's place, and the search goes on from the scope occurrence holding the subject's
   * record outward (CIB-INT-0038); CIB searches the model flow scopes (`ActivityExecutionHierarchyWalker.java:44-73`)
   * while the handler's data reads the throwing execution's chain (`CompensationUtil.java:62-75`). It assumes a
   * completed Sub-Process's records stay in its own scope occurrence until compensation, which no profile that
   * selects it contradicts (`ImplicitCompensation.refused` moves them to the parent).
   */
  PropagatesFromHandler = "propagatesFromHandler",
}

export type CompensationHandlerFailure =
  | { readonly tag: CompensationHandlerFailureTag.FailsInstance }
  | { readonly tag: CompensationHandlerFailureTag.Selected; readonly code: string }
  | { readonly tag: CompensationHandlerFailureTag.PropagatesFromHandler };

/** Whether a completed Sub-Process without a compensation handler keeps its inner records as one group. */
export enum ImplicitCompensation {
  /**
   * BPMN 2.0.2 Tables 10.88 and 10.89: only an Activity with a compensation handler is compensated, so a throw naming
   * such a Sub-Process is refused (`compensation.implicit`).
   */
  Refused = "refused",
  /**
   * CIB retains the inner records of every completed Sub-Process and compensates them as one group
   * (`CompensationUtil.java:100-152`, `CompensationEventHandler.java:61-64`).
   */
  EverySubProcess = "everySubProcess",
}

/** What an Error leaving a Sub-Process does to the compensable work completed inside it. */
export enum ErrorExitCompensation {
  /**
   * BPMN 2.0.2 §10.3.5, outcome 2 (an Error causes no compensation): the records end with the Sub-Process, as in CIB
   * (`SubProcessActivityBehavior.java:61-66` retains only on completion).
   */
  Drops = "drops",
  /** BPMN 2.0.2 §10.7.3, §13.5.5: compensation of all contained Activities runs by default. */
  CompensatesContained = "compensatesContained",
}

/** Which records a completed Multi-Instance Activity with a compensation handler leaves. */
export enum MultiInstanceCompensation {
  /** BPMN 2.0.2 §13.5.5: one per instance of a Multi-Instance Sub-Process, one for a Multi-Instance Task or Call. */
  PerSubProcessInstance = "perSubProcessInstance",
  /** CIB: one per completed instance of any Multi-Instance Activity (`AbstractBpmnActivityBehavior.java:69-74`). */
  PerInstance = "perInstance",
}

/**
 * Whether a Multi-Instance Activity that ended while instances it had begun still ran, cancelling them, can be
 * compensated.
 */
export enum CancelledInstanceCompensation {
  /**
   * BPMN 2.0.2 §13.3.7: "The MI Activity is compensated only if all its instances have completed successfully", its
   * instances being the ones it began (Table 10.30). It retains nothing, nor does anything inside it.
   */
  NotCompensable = "notCompensable",
  /** CIB-INT-0048: CIB compensates what the completed instances retained (`AbstractBpmnActivityBehavior.java:69-74`). */
  Compensable = "compensable",
}

/** Which BPMN `transactionMethod` values a Transaction runs. */
export enum TransactionMethods {
  /** `##Compensate` alone. */
  CompensateOnly = "compensateOnly",
  /**
   * `##Store` and `##Image` run as `##Compensate`, as CIB reads no such attribute (`BpmnParse.java:3902-3915`); a
   * protocol URI stays refused.
   */
  CompatibilityAsCompensate = "compatibilityAsCompensate",
}

/** Where a targeted Compensation throw resolves its `activityRef`. */
export enum CompensationReferenceScope {
  /**
   * BPMN 2.0.2 Tables 10.88 and 10.89: an Activity visible from the throw, at its own level or, from a Compensation
   * Event Sub-Process, at its parent's.
   */
  Visible = "visible",
  /** CIB: a throw in any Event Sub-Process also names an Activity of its parent's level (`BpmnParse.java:1695-1720`). */
  EventSubProcessParent = "eventSubProcessParent",
}

export enum AbnormalScopeEnd {
  /** BPMN 2.0.2 §13.3.4, §13.5.6. */
  WithoutOutflow = "withoutOutflow",
  CompletesNormally = "completesNormally",
}

/** What becomes of a Sub-Process, or of the instance at its root, whose interrupting Event Sub-Process ends. */
export enum InterruptedScopeEnd {
  /** BPMN 2.0.2 §10.5.6, §13.3.2, §13.5.4: it ends terminated or failed. */
  Terminated = "terminated",
  /** CIB completes it as if its own flow had ended. */
  Completed = "completed",
}

/** What an Error that finds no catcher does. */
export enum UnhandledError {
  /** BPMN 2.0.2 Table 10.88 leaves it unspecified, "a common one being termination of the Process instance". */
  FailsInstance = "failsInstance",
  /** CIB-INT-0013, CIB-CFG-0010. */
  EndsThrowingPath = "endsThrowingPath",
}

/**
 * What an instance's end does with the output parameters of the flow node whose leave ended its last path, a node
 * running directly in the instance's root that leaves by no flow.
 */
export enum RootOutputsRerun {
  /** BPMN knows no output parameters: they ran as the node left, and the instance ends. */
  None = "none",
  /**
   * CIB-LIM-0006: CIB runs them a second time as it destroys the process-instance execution, which has no parent
   * scope to write to, and the command rolls back.
   */
  RollsBack = "rollsBack",
}

/** Whether an Error catcher may name variables for the caught code and message. */
export enum ErrorCatchVariables {
  /** BPMN 2.0.2 defines no such variables. */
  Refused = "refused",
  /** CIB-EXT-0028: written from the catcher's event scope, outward. */
  EventScope = "eventScope",
}

/** When a completing occurrence's outgoing conditions are evaluated relative to its own output writes. */
export enum ConditionOrder {
  /** BPMN 2.0.2 §13.3: an Activity's outputs are written before it leaves. */
  AfterOutputs = "afterOutputs",
  /** CIB-INT-0011, `BpmnActivityBehavior#performOutgoingBehavior:81-92`. */
  BeforeOutputs = "beforeOutputs",
}

export enum CallBindingTime { ProgramAssembly = "programAssembly", Invocation = "invocation" }

/** The expression language the kernel evaluates. */
export enum Evaluator {
  /** The standards profile's Simple Boolean ([decision](../../../../../docs/SIMPLE-BOOLEAN-EXPRESSION-DECISION.md)). */
  SimpleBoolean = "simpleBoolean",
  /**
   * CIB-CFG-0011: the Core JUEL level of the pinned CIB Seven 2.2.0 environment
   * ([expression semantics](../../../../../docs/kernel/semantics/EXPRESSION-SEMANTICS-SPEC.md)).
   */
  Juel = "juel",
}

/** Which variables a Multi-Instance loop reads its collection from and gives each instance its item in. */
export enum MultiInstanceBinding {
  /** BPMN 2.0.2 §10.2.8, §10.4.1: the Data Associations into the loop's Data Inputs. */
  DataAssociations = "dataAssociations",
  /** CIB-INT-0014: the variable `loopDataInputRef` names and the `inputDataItem`'s `name`. */
  LoopReferences = "loopReferences",
}

/**
 * Where a value an Activity's work writes as its own lives: which values no output mapping consumes a completion may
 * carry.
 */
export enum LocalValues {
  /** BPMN 2.0.2 §10.4.1: nowhere, since the result is the Activity's OutputSet, so such a value is rejected (`undeclared-output`). */
  OutputSet = "outputSet",
  /**
   * CIB-EXT-0015: in a local, as a delegate's `setVariableLocal` leaves it: of the Activity's frame
   * (`programFramesElement`), or of the enclosing scope occurrence where it has none.
   */
  ActivityLocals = "activityLocals",
}

/** Which names a Multi-Instance completion condition reads besides the instance's own locals. */
export enum MultiInstanceCounters {
  /** BPMN 2.0.2 Table 10.30 names no expression variable: no counter name resolves. */
  None = "none",
  /** CIB-INT-0018: the four counters with CIB's values, each a Java `Integer`. */
  CibLocals = "cibLocals",
}

/**
 * The names CIB-INT-0018 binds, in `CibLocals`' order: the instance's index, the count, the active and the completed
 * instances (`MultiInstanceActivityBehavior.java:49-54`).
 */
export const multiInstanceCounterNames: readonly [string, string, string, string] = ["loopCounter", "nrOfInstances", "nrOfActiveInstances", "nrOfCompletedInstances"];

/** What a Multi-Instance count or collection that is unavailable or of the wrong kind does. */
export enum MultiInstanceInputFailure {
  /** BPMN 2.0.2 §10.4.2: an unavailable input holds the occurrence; a wrong kind is a semantic failure. */
  Hold = "hold",
  /** CIB-INT-0019: the operation fails, following the stimulus table. */
  Rollback = "rollback",
}

/** Which values a Multi-Instance cardinality counts by. */
export enum MultiInstanceCount {
  /** BPMN 2.0.2 Table 10.29: the expression "MUST evaluate to an integer". */
  Integer = "integer",
  /** CIB-EXT-0033: CIB's `resolveLoopCardinality`, which also counts parsed text and an integral Decimal, at `int` width. */
  JavaInt = "javaInt",
}

/**
 * When a sequential Multi-Instance Activity reads its input collection (PC-MI-08); a parallel one reads it once, as it
 * creates every instance.
 */
export enum CollectionRead {
  /** Once, as the Activity is entered: BPMN 2.0.2 §13.3.7 evaluates the number of instances once and is silent on re-reading the items. */
  EntrySnapshot = "entrySnapshot",
  /** CIB re-reads the collection as an instance completes, before the next one begins (`SequentialMultiInstanceActivityBehavior.java:57`). */
  SequentialReread = "sequentialReread",
}

/** What an Activity's output mappings read besides the values its completion or effect result submits. */
export enum OutputContext {
  /** BPMN 2.0.2 §10.4.2: nothing; the outputs map the submitted values alone. */
  Submission = "submission",
  /** CIB-EXT-0031: the variables visible from the Activity's own scope, its captured inputs first. */
  ActivityScope = "activityScope",
}

/** What a User Task's `documentation` means (A1). */
export enum TaskDescription {
  /** BPMN 2.0.2 §8.3.1: documentation documents the element and has no effect on execution. */
  Informational = "informational",
  /**
   * CIB-EXT-0050: CIB evaluates the joined documentation as an expression and publishes it as the task's description
   * (`BpmnParse.java:2833-2836`, `TaskDecorator#initializeTaskDescription`) when the task opens; the kernel evaluates it
   * after the name as a Task field and publishes it, refusing an expression under Simple Boolean (`work.user.description`).
   */
  Published = "published",
}

/** What an Activity whose one outgoing flow is conditional means. */
export enum SoleConditionalOutflow {
  /**
   * BPMN 2.0.2's Sequence Flow rules (§8.4.13, `BPMN-2.0.2.md:3025`): a conditional flow from an Activity needs another outgoing
   * flow, so the form is refused (`flow.soleConditionalOutflow`).
   */
  Refused = "refused",
  /**
   * CIB-EXT-0053: CIB deploys it and evaluates the condition like any outgoing condition, rolling the command back when
   * it fails (`BpmnActivityBehavior.java:115-116`).
   */
  Evaluated = "evaluated",
}

/** What an Event that no Sequence Flow leaves means, where BPMN requires one. */
export enum EventOutflow {
  /**
   * BPMN 2.0.2 §10.5.2 and §10.5.4 (`BPMN-2.0.2.md:7430`, `:7707`, `:7729`): a Start Event, a boundary Event but a
   * Compensation one and an intermediate Event but a throwing Link are sources of a Sequence Flow, so the form is refused
   * (`start.withoutOutflow`, `event.withoutOutflow`).
   */
  Required = "required",
  /** CIB-EXT-0054: CIB deploys it and ends the path at the Event (`BpmnActivityBehavior.java:118-127`). */
  EndsPath = "endsPath",
}

/** What a process level or Sub-Process with a Start Event and no End Event means. */
export enum LevelEnd {
  /**
   * BPMN 2.0.2 §10.5.3 (`BPMN-2.0.2.md:7490`): a level with a Start Event has an End Event, so the form is refused
   * (`start.withoutEnd`).
   */
  Required = "required",
  /** CIB-EXT-0055: CIB deploys it and ends each path where no flow leaves, as BPMN's implicit End Event does. */
  Implicit = "implicit",
}

/** What a catching Link Event that a Sequence Flow enters means. */
export enum LinkCatchInflow {
  /**
   * BPMN 2.0.2 §10.5.2 and §10.5.4 (`BPMN-2.0.2.md:7312`, `:7739`): a catching Link has no incoming flow, so the form
   * is refused (`link.catchWithIncoming`).
   */
  Refused = "refused",
  /**
   * CIB-EXT-0056: CIB deploys it and passes a token arriving by the flow on
   * (`IntermediateCatchLinkEventActivityBehavior.java:29-31`).
   */
  PassesOn = "passesOn",
}

/** What a Gateway with at most one incoming and at most one outgoing flow means. */
export enum GatewayFlows {
  /**
   * BPMN 2.0.2 §10.6.1 (`BPMN-2.0.2.md:8723`): a Gateway merges or splits, so the form is refused
   * (`gateway.neitherMergeNorSplit`).
   */
  MergeOrSplit = "mergeOrSplit",
  /** CIB-EXT-0057: CIB deploys it and runs it by its kind's own rule, a token passing through. */
  PassThrough = "passThrough",
}

/** What a Call's `camunda:in businessKey` gives its called instance (`CallWork.businessKeys`). */
export enum CalledBusinessKey {
  /** BPMN 2.0.2 names no business key for a called instance (§10.3.6), so the copy is refused (`work.call.businessKey`). */
  Refused = "refused",
  /**
   * CIB-EXT-0059: CIB evaluates it in the Call's execution after its inputs, a String the key and `null` none, another
   * type rolling back (`CallableElementActivityBehavior.java:115-129`, `CallableElement.java:52-63`).
   */
  Evaluated = "evaluated",
}

/** What a declared CIB implementation no binding matches selects (`ServiceWork.keyed`, `MessageThrow.keyed`). */
export enum ImplementationKeys {
  /**
   * No handler: the work is refused as unbound (`work.service.unboundImplementation`,
   * `throw.message.unboundImplementation`, CIB-LIM-0051).
   */
  Refused = "refused",
  /**
   * CIB-EXT-0061 (OD1): the declared text is an opaque handler key under its family's protocol, run by a host handler,
   * never by Java.
   */
  Opaque = "opaque",
}

/**
 * Whether a process's initial Start Event may carry a form (`StartPayload.form`), which CIB reads there
 * (`BpmnParse.java:1052-1074`) and applies only through `FormService`; a form on any other start is refused under every
 * value (`start.form.notInitial`).
 */
export enum StartForm {
  /** Refused (`start.form`), as before the start form was carried. */
  Refused = "refused",
  /**
   * CIB-EXT-0060: admitted as passive metadata of the definition under the User Task form's one rule
   * (`admission/work.ts` `form`).
   */
  InitialMetadata = "initialMetadata",
}

/**
 * What a process-level Start Event's `camunda:initiator` names (`StartPayload.initiator`), which CIB keeps on the process
 * definition from whichever start names it (`BpmnParse.java:1006-1012`).
 */
export enum Initiator {
  /** BPMN 2.0.2 names no starting user, so the name is refused (`start.initiator`). */
  Refused = "refused",
  /**
   * CIB-EXT-0062: CIB sets the named variable of every root instance to the authenticated user, `null` without one,
   * before the start variables (`ExecutionEntity.java:400-406`, `PvmExecutionImpl.java:278-295`); the kernel reads the
   * start input's issuer (`StartInput.issuer`). A called process's name and two names in one process stay refused
   * (`start.initiator.called`, `start.initiator.conflicting`).
   */
  InstallsActor = "installsActor",
}

/**
 * What a `camunda:inputParameter` or `outputParameter` whose value is a `camunda:list`, `camunda:map` or `camunda:script`
 * (`MappingSource.structured`) means, which neither BPMN 2.0.2 nor the standards reading defines.
 */
/**
 * Whether a host may change an open User Task as CIB's `TaskService` does (`CommandActionTag.UpdateUserTask`): its
 * assignee (CIB-INT-0099), its owner, its delegation and its own variables (CIB-EXT-0065). BPMN 2.0.2 names a task's
 * potential and actual owners (§10.3.4.1) and no operation on them.
 */
export enum TaskOperations {
  /** Every update is refused (`task-operations`). */
  Refused = "refused",
  /** CIB-INT-0099 and CIB-EXT-0065: each update acts as its `TaskService` call (`feature/work.ts` `updatedTask`). */
  TaskService = "taskService",
}

export enum StructuredParameters {
  /** No reading selects one, so it is refused (`mapping.structuredParameter`). */
  Refused = "refused",
  /**
   * CIB-EXT-0063: CIB builds the value from its node table at the parameter's document position
   * (`BpmnParseUtil.java:152-239`), each leaf read as a scalar parameter (`feature/data.ts` `construct`).
   */
  Built = "built",
}

/** What a Business Rule Task executes. */
export enum BusinessRuleTask {
  /** BPMN 2.0.2 §10.3.3 leaves the rule engine open, so a Business Rule Task has no meaning the kernel executes. */
  Refused = "refused",
  /** CIB-EXT-0032: `camunda:decisionRef` names a DMN 1.3 decision table the program carries. */
  DecisionTable = "decisionTable",
}

/**
 * What a Task carrying the project's `bpmnLean:taskDefinition` extension does
 * ([work semantics](../../../../../docs/kernel/semantics/WORK-SEMANTICS-SPEC.md#tasks-without-work)).
 */
export enum ConfiguredTask {
  /** BPMN 2.0.2 §7.7, §8.3.3: an extended Task type that waits for the external work its handler type names. */
  ExternalWork = "externalWork",
  /**
   * CIB-LIM-0011: CIB ignores the extension and passes the Task through as an Abstract Task, so a profile that claims CIB
   * compatibility refuses it rather than open work CIB never opens.
   */
  Refused = "refused",
}

/** What a Script Task executes ([script semantics](../../../../../docs/kernel/semantics/SCRIPT-SEMANTICS-SPEC.md)). */
export enum ScriptTask {
  /** BPMN 2.0.2 §10.3.3 names no script language, so a Script Task has no meaning the kernel executes. */
  Refused = "refused",
  /** A JavaScript Script Task is an effect the host evaluates over a committed snapshot of the visible variables. */
  Javascript = "javascript",
}

/**
 * Where a position held by an element continues when a converging Inclusive Gateway asks whether it can still reach one
 * of its empty inputs.
 */
export enum InclusiveJoinReach {
  /** BPMN 2.0.2 Table 13.3 leaves it open; the standards reading also follows the host's Boundary Events (§10.5.4). */
  WithBoundaries = "withBoundaries",
  /** CIB-INT-0020: `InclusiveGatewayActivityBehavior#isReachable` follows only outgoing transitions. */
  OutgoingOnly = "outgoingOnly",
}

/** How one closure orders the branches of a split. */
export enum BranchSchedule {
  /**
   * BPMN 2.0.2 Table 13.1, §13.3.1: branches are concurrent and any interleaving is permitted, so admission refuses a
   * split one of whose branches writes a name another reads or writes in the closure (`flow.concurrentWrite`), or
   * removes, resumes, compensates or wakes work another branch begins or completes (`flow.concurrentInterference`), so
   * the closure's order is immaterial.
   */
  OrderInvariant = "orderInvariant",
  /**
   * CIB-OP-0016: in Sequence Flow declaration order, each branch to its next wait, join or end before the next starts
   * (`PvmAtomicOperationTransitionDestroyScope:128-134`, `CommandInvocationContext:95,139`), an idle scope occurrence
   * completing before the next token moves (`PvmAtomicOperationActivityEnd:105`).
   */
  DeclarationDepthFirst = "declarationDepthFirst",
}

/** How often a non-interrupting Conditional boundary or Event Sub-Process start fires while its condition holds. */
export enum ConditionalRetrigger {
  /**
   * BPMN 2.0.2 Tables 10.89, 10.90: it is triggered when its condition becomes true, so it fires again only after an
   * evaluation found the condition false. `camunda:variableName` and `camunda:variableEvents` are refused.
   */
  Edge = "edge",
  /**
   * CIB-EXT-0035: each offered write whose evaluation is true fires it, same-value updates included, filtered by
   * `camunda:variableName` and `camunda:variableEvents` (`ConditionalEventDefinition.java:91-113`).
   */
  EachWrite = "eachWrite",
}

/**
 * What a firing does whose work an interruption of the same evaluation removes before that work begins. BPMN 2.0.2 orders
 * no simultaneous triggers (§13.4.4) and times no token on a Sequence Flow (§13.3.1), so the interruption may come
 * before the work (`feature/subscriptions/conditions.ts#settleOvertaken`).
 */
export enum OvertakenFiring {
  /** The input is refused (`interrupted-before-wait`): CIB runs the first firing to its wait first (CIB-LIM-0055). */
  Refused = "refused",
  /**
   * The firing occurred and is consumed, and its continuation is cancelled before it begins, which the journal says
   * (`Transition.dropped`).
   */
  Dropped = "dropped",
}

/** What a literal Timer value the pinned parser cannot read does. */
export enum MalformedTimer {
  /** BPMN 2.0.2 Table 10.101: the value MUST conform to ISO 8601, so such a model is refused at admission. */
  Refused = "refused",
  /** CIB-EXT-0036: the model deploys and the arming fails, rolling back the input that reached it. */
  RollsBackArming = "rollsBackArming",
}

/** What a Message's `name` is. */
export enum MessageNames {
  /**
   * BPMN 2.0.2 Table 8.48: a text description; a Message is addressed by its identifier, so a nameless Message is
   * admitted and a name is never an expression.
   */
  Description = "description",
  /**
   * CIB-LIM-0022: CIB addresses a Message subscription by its name, which must be non-blank and unique among the
   * subscriptions of one event scope, and may be an expression resolved when the subscription opens.
   */
  Addresses = "addresses",
}

/** What entering an embedded Sub-Process or Transaction without a start Event does. */
export enum ScopeStart {
  /** BPMN 2.0.2 §13.3.4: the Scope begins its Activities and Scopes that have no incoming flow. */
  Implicit = "implicit",
  /**
   * CIB-LIM-0024: such a Scope is refused at admission, as CIB refuses deploying a Sub-Process without a start Event
   * and fails entering such a Transaction.
   */
  Required = "required",
}

/** What addresses a Signal. */
export enum SignalNames {
  /**
   * BPMN 2.0.2 Table 10.100: an event references its Signal by `signalRef`, a QName; the Signal's `name` is descriptive
   * (`tSignal.name` is `xsd:string`, `Semantic.xsd:1394`).
   */
  Identifier = "identifier",
  /**
   * CIB keys a Signal subscription and a throw by the Signal's `name`, an expression where it holds one
   * (`BpmnParse.java:474-498`, `EventSubscriptionDeclaration#resolveExpressionOfEventName`).
   */
  Addresses = "addresses",
}

/** What a Signal carries besides its address. */
export enum SignalPayload {
  /**
   * No variables. BPMN 2.0.2 §10.5.1 moves a Signal's data only through a throw's Data Input and a catch's Data
   * Output, which admission refuses (`throw.signal.dataInput`, `event.outputs`).
   */
  None = "none",
  /**
   * CIB installs a Signal's variables into the receiving scope and the instance a Signal start creates
   * (`EventHandlerImpl.java:56-58`, `SignalEventHandler.java:56-57`, `SignalEventReceivedCmd.java:179`).
   */
  Variables = "variables",
}

/** Whom an external Signal reaches. */
export enum SignalDelivery {
  /** BPMN 2.0.2 Table 10.88: a Signal is broadcast to every process that can receive it. */
  BroadcastOnly = "broadcastOnly",
  /** CIB also delivers an external Signal to the one execution a request names (`SignalEventReceivedCmd.java:119-131`). */
  OccurrenceTargeted = "occurrenceTargeted",
}

/** What a Conditional root start Event evaluates. */
export enum ConditionalStart {
  /** BPMN 2.0.2 Table 10.84: the condition's environment lies outside the process, so no start input carries it. */
  Refused = "refused",
  /**
   * CIB evaluates a root start condition per request over the submitted variables alone
   * (`EvaluateStartConditionCmd.java:49-83`, `DefaultConditionHandler.java:44-134`).
   */
  SubmittedContext = "submittedContext",
}

/** How a Call Activity's `calledElement` names the process it calls. */
export enum CalledElementResolution {
  /**
   * BPMN 2.0.2 §15.3.2 and `Semantic.xsd:149`: a QName resolved against the element's namespace bindings, whose local
   * part is the called process's id.
   */
  QualifiedName = "qualifiedName",
  /**
   * CIB reads `calledElement` as a definition key text and selects by its `calledElementBinding`
   * (`BpmnParse.java:3934, 3945-3990`, `CallableElementUtil.java:75-103`).
   */
  CibKey = "cibKey",
}

/** Which Message throw forms run. */
export enum MessageThrowForms {
  /** BPMN 2.0.2 Tables 10.88 and 10.89: a Message throw sends a Message and names no transport, so it is refused. */
  Refused = "refused",
  /**
   * CIB runs a Message throw with a declared implementation as a Service Task and passes on one without
   * (`BpmnParse.java:1643-1659`, `3174-3189`; CIB-EXT-0039, CIB-INT-0027).
   */
  CibForms = "cibForms",
}

/** Which deployment errors admission raises besides BPMN validity (AD7). */
export enum DeploymentErrors {
  /** BPMN 2.0.2 alone decides what deploys. */
  BpmnValidity = "bpmnValidity",
  /**
   * CIB-LIM-0075: CIB also refuses deploying forms BPMN 2.0.2 or the Camunda extension schema allows, each classified in
   * the register with its own refusal code (`Program.deploymentFacts`, an empty `camunda:in` or `camunda:out` attribute,
   * and CIB-LIM-0080's Exclusive Gateway outflows and Escalation boundary hosts).
   */
  CibDeployment = "cibDeployment",
}

/**
 * Where the search for an Escalation raised deeper inside an Event Sub-Process that matches that same handler goes
 * (CIB-INT-0022). Every profile runs `PassesHandler`, at any depth of the handler.
 */
export enum HandlerEscalation {
  /** BPMN 2.0.2 §13.5.4: the running handler is passed and the search goes on outward. */
  PassesHandler = "passesHandler",
  /**
   * CIB catches it with that handler again and re-enters it without bound (`EscalationEventDefinitionFinder.java:58-61`).
   * Admission refuses the selection (`profile.handlerEscalation.reentersHandler`, CIB-DEV-0015).
   */
  ReentersHandler = "reentersHandler",
}

/**
 * The value domain's bounds (HD7, `docs/REWRITE-2-PROPOSAL.md`), Lean's `Bounds`: project policy, not CIB limits (the
 * portable-values contract's "Finite limits"). A program carries them with its options, so an instance keeps the bounds
 * it started with; `defaultBounds` are the ratified rows.
 */
export interface Bounds {
  /** Container levels a value nests at most. */
  readonly containerLevels: number;
  /** Members of a List or a Map, and Strings of a String List, at most. */
  readonly containerMembers: number;
  /** Tagged value nodes of a value, the root included, at most. */
  readonly valueNodes: number;
  /** UTF-8 bytes of a value's canonical JSON at most. */
  readonly canonicalBytes: number;
  /** UTF-8 bytes of a String at most: a value's text, alone or as a member. */
  readonly textBytes: number;
  /**
   * UTF-8 bytes of a name, a key or an identifier at most: a Map key, a handler's text, a code the model states, an opaque value's
   * digest and an issuing user's identifiers. Its own figure, so a longer text lengthens none of them.
   */
  readonly keyBytes: number;
  /**
   * UTF-8 bytes of a process instance's identifier at most (OD14): the host reserves room for an instance's identity
   * across instances, so a shared bound, unlike the others, may be lowered only when no registered identity is longer
   * (HD7).
   */
  readonly instanceIdentityBytes: number;
  /**
   * Answers to script requests one input carries at most: a run that needs one more ends `unsupported`
   * (`script-answer-bound`), so the host's reruns of one input stay bounded and one kernel run of the recorded input
   * reproduces the outcome (SCRIPT-SEMANTICS-SPEC "Host-evaluated values inside a transition", item 7).
   */
  readonly scriptAnswers: number;
  /**
   * Answers to listener requests one input carries at most: a run that needs one more ends `unsupported`
   * (`listener-answer-bound`), for the script bound's reason, so the host's reruns of one input stay bounded and one
   * kernel run of the recorded input reproduces the outcome. Its own figure, so listener answers never take a script's
   * share.
   */
  readonly listenerAnswers: number;
  /**
   * Variable operations one Script Task result or one listener answer carries at most (`VariableOp`, R-48, R-67): one
   * with more ends `unsupported` (`script-operation-bound`), so what one answer can make the kernel do stays bounded.
   */
  readonly scriptOperations: number;
  /**
   * Micro-steps one input's closure runs at most (`closureBound` in `step.ts`): a closure that does not settle within
   * them is `unsupported "closure-bound"`, committing nothing (CIB-LIM-0016). The closure budget is a host capacity
   * (O-T65) a program carries, so an instance keeps the budget it started with.
   */
  readonly closureSteps: number;
  /**
   * State entries (`entryCount`) one closure's micro-steps may run over together at most (`closureWorkBound` in
   * `step.ts`), refused as `closureSteps` is: a closure that grows the state at every micro-step costs time quadratic in
   * its length (100000 such steps took 77 s to 200 s, measured 2026-11-10), while the longest retained closure scans 12008
   * (`automatic-loop-long-burst`).
   */
  readonly closureWork: number;
}

/** Lean's `Bounds` defaults, the one place TypeScript writes their figures. */
export const defaultBounds: Bounds = {
  containerLevels: 4, containerMembers: 32, valueNodes: 256, canonicalBytes: 16384, textBytes: 8192, keyBytes: 1024,
  instanceIdentityBytes: 1024, scriptAnswers: 64, listenerAnswers: 64, scriptOperations: 64, closureSteps: 100000, closureWork: 10000000,
};

/**
 * An XML QName as the reader resolved it: the namespace its prefix is bound to (the Definitions' `targetNamespace` for
 * an unprefixed name), and its local part, which names an element by its id (BPMN 2.0.2 §15.3.2).
 */
export interface QName { readonly namespace: string | null; readonly localName: string; }

/**
 * Whether a retained or inert extension is an attribute or an extension element (AD1), so an attribute and an element
 * of one expanded name never match each other's entry; an element is retained whole, its children with it.
 */
export enum ExtensionForm {
  Attribute = "attribute",
  Element = "element",
}

/**
 * An extension a profile finds inert (AD1) by its expanded name and form, on every BPMN element type but those in
 * `readOn`, the closed list on which pinned CIB reads it into execution; there it stays retained and refused. An element
 * type is the reader's `bpmn:` type name, as `RetainedExtension.elementType` carries it.
 */
export interface InertExtension { readonly name: QName; readonly form: ExtensionForm; readonly readOn: readonly string[]; }

export interface ProfileOptions {
  readonly relations: readonly string[];
  readonly evaluator: Evaluator;
  readonly submission: SubmissionRule;
  /**
   * When set, a User Task submission may name only variables a scope occurrence on the task's chain declares, each
   * once, and its canonical JSON may take at most this many UTF-8 bytes (CIB-EXT-0020, `NSD-TASK-01`).
   */
  readonly scopeChainSubmissionBytes: number | null;
  readonly bounds: Bounds;
  readonly undeclaredWrite: UndeclaredWrite;
  readonly errorPathOutputs: ErrorPathOutputs;
  readonly raisedCallOutputs: RaisedCallOutputs;
  readonly technicalFailure: TechnicalFailure;
  /** An effect incident offers `cancelIncidentProcess` (CIB-OP-0009). */
  readonly incidentProcessCancellation: boolean;
  readonly continuationFailure: ContinuationFailure;
  readonly conditionOrder: ConditionOrder;
  readonly messageCorrelation: MessageCorrelation;
  readonly deliveryVariables: DeliveryVariables;
  readonly multiInstanceFinalBody: MultiInstanceFinalBody;
  readonly multiInstanceOutputs: MultiInstanceOutputs;
  readonly compensationOrder: CompensationOrder;
  readonly compensationHandlerFailure: CompensationHandlerFailure;
  readonly implicitCompensation: ImplicitCompensation;
  readonly errorExitCompensation: ErrorExitCompensation;
  readonly multiInstanceCompensation: MultiInstanceCompensation;
  readonly cancelledInstanceCompensation: CancelledInstanceCompensation;
  readonly transactionMethods: TransactionMethods;
  readonly compensationReferenceScope: CompensationReferenceScope;
  readonly abnormalScopeEnd: AbnormalScopeEnd;
  readonly interruptedScopeEnd: InterruptedScopeEnd;
  readonly unhandledError: UnhandledError;
  readonly rootOutputsRerun: RootOutputsRerun;
  readonly errorCatchVariables: ErrorCatchVariables;
  readonly callBindingTime: CallBindingTime;
  readonly timerZone: string | null;
  readonly multiInstanceBinding: MultiInstanceBinding;
  readonly localValues: LocalValues;
  readonly outputContext: OutputContext;
  readonly multiInstanceCounters: MultiInstanceCounters;
  readonly multiInstanceInputFailure: MultiInstanceInputFailure;
  readonly multiInstanceCount: MultiInstanceCount;
  readonly multiInstanceCollection: CollectionRead;
  readonly businessRuleTask: BusinessRuleTask;
  readonly scriptTask: ScriptTask;
  readonly configuredTask: ConfiguredTask;
  readonly inclusiveJoinReach: InclusiveJoinReach;
  readonly branchSchedule: BranchSchedule;
  readonly conditionalRetrigger: ConditionalRetrigger;
  readonly overtakenFiring: OvertakenFiring;
  readonly malformedTimer: MalformedTimer;
  readonly messageNames: MessageNames;
  readonly scopeStart: ScopeStart;
  readonly signalNames: SignalNames;
  readonly signalPayload: SignalPayload;
  readonly signalDelivery: SignalDelivery;
  readonly conditionalStart: ConditionalStart;
  readonly calledElementResolution: CalledElementResolution;
  readonly messageThrowForms: MessageThrowForms;
  readonly deploymentErrors: DeploymentErrors;
  readonly handlerEscalation: HandlerEscalation;
  readonly taskDescription: TaskDescription;
  readonly soleConditionalOutflow: SoleConditionalOutflow;
  readonly eventOutflow: EventOutflow;
  readonly levelEnd: LevelEnd;
  readonly linkCatchInflow: LinkCatchInflow;
  readonly gatewayFlows: GatewayFlows;
  readonly implementationKeys: ImplementationKeys;
  readonly calledBusinessKey: CalledBusinessKey;
  readonly startForm: StartForm;
  readonly initiator: Initiator;
  readonly structuredParameters: StructuredParameters;
  readonly taskOperations: TaskOperations;
  /**
   * CIB's engine-wide `failedJobRetryTimeCycle` text, the retry cycle of a job whose element states none or an empty one
   * (AD8, `retryCycleOf` in `hooks.ts`); admission refuses one outside what the kernel reads (`profile.defaultRetryCycle`).
   */
  readonly defaultRetryCycle: string | null;
  /**
   * The runs a job has before its incident opens where no retry cycle sets them (`failedRun` in `hooks.ts`): the retries
   * CIB gives every job it creates, an effect's included (`JobEntity.java:69`, `DEFAULT_RETRIES`), 3 where a profile
   * selects CIB-CFG-0022, else one run, since BPMN 2.0.2 defines no retry.
   */
  readonly defaultJobRetries: number;
  /**
   * AD1's inert table: the retained extensions (`Program.retainedExtensions`) admission lets pass, each on every
   * element type outside its entry's `readOn`; every other is refused (`extension.retained`). The reader derives it from
   * the selected relations, each stating why the item has no effect at the observation boundary where it passes:
   * CIB-AGR-0034 (`historyTimeToLive`), CIB-AGR-0035 (`isStartableInTasklist`), CIB-AGR-0036 (the Camunda Modeler's
   * `executionPlatform` and its version), CIB-AGR-0037 (`camunda:properties`) and CIB-AGR-0038 (every other Camunda
   * attribute).
   */
  readonly inertExtensions: readonly InertExtension[];
}
