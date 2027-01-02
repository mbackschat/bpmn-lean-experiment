module

/-! # Profile options

One enumerated field per decision point the kernel's behaviour branches on, plus the relation identifiers as
provenance; every default is the standards reading. The kernel never reads a profile identifier. Part of
`Kernel.IL.Types`, which re-exports it.
-/

public section

namespace Kernel

inductive SubmissionRule where
  /-- BPMN 2.0.2 §10.4.1. -/
  | outputSet
  /-- CIB-EXT-0005, CIB-EXT-0010. -/
  | installsVariables
  deriving DecidableEq

inductive UndeclaredWrite where
  /-- BPMN 2.0.2 §10.4.1: a target is a declared item. -/
  | refused
  /-- CIB-EXT-0005, CIB-EXT-0007, CIB-EXT-0009, CIB-EXT-0020: each selects a CIB write that creates an undeclared name
  as a process variable (`AbstractVariableScope.setVariable`). -/
  | atInstanceRoot
  deriving DecidableEq

inductive ErrorPathOutputs where
  /-- BPMN 2.0.2 §13.3.2. -/
  | none
  /-- CIB-EXT-0004, CIB-EXT-0009, CIB-EXT-0016. -/
  | mapped
  deriving DecidableEq

/-- Whether a Call writes its output mappings when an Error or Escalation raised in its called instance reaches the
called root. -/
inductive RaisedCallOutputs where
  /-- BPMN 2.0.2 §10.3.6, §13.3.2: an abnormally ended Call maps no outputs. -/
  | none
  /-- CIB-EXT-0034: once per crossing of a called root, innermost first, before that root's catcher runs. -/
  | atCalledRoot
  deriving DecidableEq

inductive TechnicalFailure where
  /-- No BPMN meaning (§13.3.3 defines only a fault). -/
  | hostFailure
  /-- CIB-EXT-0013, CIB-OP-0008, CIB-CFG-0008. -/
  | incident
  deriving DecidableEq

inductive ContinuationFailure where
  /-- CIB-OP-0004. -/
  | rolledBack
  /-- Proposed CIB-EXT-0026. -/
  | incident
  deriving DecidableEq

inductive MessageCorrelation where
  /-- BPMN 2.0.2 §8.4.2, CIB-LIM-0002. -/
  | modeledKey
  /-- PC-MESSAGE-08. -/
  | apiCriteria
  deriving DecidableEq

inductive DeliveryVariables where
  | mappedOnly
  | installs
  deriving DecidableEq

inductive MultiInstanceFinalBody where
  /-- BPMN 2.0.2 §13.3.7. -/
  | conditionEveryCompletion
  | modeSpecific
  deriving DecidableEq

inductive MultiInstanceOutputs where
  /-- BPMN 2.0.2 §13.3.7. -/
  | aggregates
  /-- CIB-LIM-0001. -/
  | none
  deriving DecidableEq

inductive CompensationOrder where
  /-- BPMN 2.0.2 §13.5.5: a handler whose subject a Sequence Flow leads to completes before its predecessor's starts. -/
  | dependency
  /-- CIB signals every handler of a trigger at once (`CompensationUtil.java:55-88`). -/
  | allAtOnce
  deriving DecidableEq

inductive CompensationHandlerFailure where
  /-- COMPH-FAIL-01. -/
  | failsInstance
  | selected (code : String)
  /-- An Error or Escalation leaving a handler is searched through the handler's own model scopes: its compensation
  context stands for the subject's place, and the search goes on from the scope occurrence holding the subject's
  record outward (CIB-INT-0038); CIB searches the model flow scopes (`ActivityExecutionHierarchyWalker.java:44-73`)
  while the handler's data reads the throwing execution's chain (`CompensationUtil.java:62-75`). It assumes a
  completed Sub-Process's records stay in its own scope occurrence until compensation, which no profile that selects
  it contradicts (`ImplicitCompensation.refused` moves them to the parent). -/
  | propagatesFromHandler
  deriving DecidableEq

/-- Whether a completed Sub-Process without a compensation handler keeps its inner records as one group. -/
inductive ImplicitCompensation where
  /-- BPMN 2.0.2 Tables 10.88 and 10.89: only an Activity with a compensation handler is compensated, so a throw
  naming such a Sub-Process is refused (`compensation.implicit`). -/
  | refused
  /-- CIB retains the inner records of every completed Sub-Process and compensates them as one group
  (`CompensationUtil.java:100-152`, `CompensationEventHandler.java:61-64`). -/
  | everySubProcess
  deriving DecidableEq

/-- What an Error leaving a Sub-Process does to the compensable work completed inside it. -/
inductive ErrorExitCompensation where
  /-- BPMN 2.0.2 §10.3.5, outcome 2 (an Error causes no compensation): the records end with the Sub-Process, as in CIB
  (`SubProcessActivityBehavior.java:61-66` retains only on completion). -/
  | drops
  /-- BPMN 2.0.2 §10.7.3, §13.5.5: compensation of all contained Activities runs by default. -/
  | compensatesContained
  deriving DecidableEq

/-- Which records a completed Multi-Instance Activity with a compensation handler leaves. -/
inductive MultiInstanceCompensation where
  /-- BPMN 2.0.2 §13.5.5: one per instance of a Multi-Instance Sub-Process, one for a Multi-Instance Task or Call. -/
  | perSubProcessInstance
  /-- CIB: one per completed instance of any Multi-Instance Activity (`AbstractBpmnActivityBehavior.java:69-74`). -/
  | perInstance
  deriving DecidableEq

/-- Whether a Multi-Instance Activity that ended while instances it had begun still ran, cancelling them, can be
compensated. -/
inductive CancelledInstanceCompensation where
  /-- BPMN 2.0.2 §13.3.7: "The MI Activity is compensated only if all its instances have completed successfully", its
  instances being the ones it began (Table 10.30). It retains nothing, nor does anything inside it. -/
  | notCompensable
  /-- CIB-INT-0048: CIB compensates what the completed instances retained (`AbstractBpmnActivityBehavior.java:69-74`). -/
  | compensable
  deriving DecidableEq

/-- Which BPMN `transactionMethod` values a Transaction runs. -/
inductive TransactionMethods where
  /-- `##Compensate` alone. -/
  | compensateOnly
  /-- `##Store` and `##Image` run as `##Compensate`, as CIB reads no such attribute (`BpmnParse.java:3902-3915`); a
  protocol URI stays refused. -/
  | compatibilityAsCompensate
  deriving DecidableEq

/-- Where a targeted Compensation throw resolves its `activityRef`. -/
inductive CompensationReferenceScope where
  /-- BPMN 2.0.2 Tables 10.88 and 10.89: an Activity visible from the throw, at its own level or, from a Compensation
  Event Sub-Process, at its parent's. -/
  | visible
  /-- CIB: a throw in any Event Sub-Process also names an Activity of its parent's level (`BpmnParse.java:1695-1720`). -/
  | eventSubProcessParent
  deriving DecidableEq

inductive AbnormalScopeEnd where
  /-- BPMN 2.0.2 §13.3.4, §13.5.6. -/
  | withoutOutflow
  | completesNormally
  deriving DecidableEq

/-- What becomes of a Sub-Process, or of the instance at its root, whose interrupting Event Sub-Process ends. -/
inductive InterruptedScopeEnd where
  /-- BPMN 2.0.2 §10.5.6, §13.3.2, §13.5.4: it ends terminated or failed. -/
  | terminated
  /-- CIB completes it as if its own flow had ended. -/
  | completed
  deriving DecidableEq

/-- What an Error that finds no catcher does. -/
inductive UnhandledError where
  /-- BPMN 2.0.2 Table 10.88 leaves it unspecified, "a common one being termination of the Process instance". -/
  | failsInstance
  /-- CIB-INT-0013, CIB-CFG-0010. -/
  | endsThrowingPath
  deriving DecidableEq

/-- What an instance's end does with the output parameters of the flow node whose leave ended its last path, a node
running directly in the instance's root that leaves by no flow. -/
inductive RootOutputsRerun where
  /-- BPMN knows no output parameters: they ran as the node left, and the instance ends. -/
  | none
  /-- CIB-LIM-0006: CIB runs them a second time as it destroys the process-instance execution, which has no parent
  scope to write to, and the command rolls back. -/
  | rollsBack
  deriving DecidableEq

/-- Whether an Error catcher may name variables for the caught code and message. -/
inductive ErrorCatchVariables where
  /-- BPMN 2.0.2 defines no such variables. -/
  | refused
  /-- CIB-EXT-0028: written from the catcher's event scope, outward. -/
  | eventScope
  deriving DecidableEq

/-- When a completing occurrence's outgoing conditions are evaluated relative to its own output writes. -/
inductive ConditionOrder where
  /-- BPMN 2.0.2 §13.3: an Activity's outputs are written before it leaves. -/
  | afterOutputs
  /-- CIB-INT-0011, `BpmnActivityBehavior#performOutgoingBehavior:81-92`. -/
  | beforeOutputs
  deriving DecidableEq

inductive CallBindingTime where
  | programAssembly
  | invocation
  deriving DecidableEq

/-- The expression language the kernel evaluates. -/
inductive Evaluator where
  /-- The standards profile's Simple Boolean ([decision](../../../docs/SIMPLE-BOOLEAN-EXPRESSION-DECISION.md)). -/
  | simpleBoolean
  /-- CIB-CFG-0011: the Core JUEL level of the pinned CIB Seven 2.2.0 environment
  ([expression semantics](../../../docs/kernel/semantics/EXPRESSION-SEMANTICS-SPEC.md)). -/
  | juel
  deriving DecidableEq

/-- Which variables a Multi-Instance loop reads its collection from and gives each instance its item in. -/
inductive MultiInstanceBinding where
  /-- BPMN 2.0.2 §10.2.8, §10.4.1: the Data Associations into the loop's Data Inputs. -/
  | dataAssociations
  /-- CIB-INT-0014: the variable `loopDataInputRef` names and the `inputDataItem`'s `name`. -/
  | loopReferences
  deriving DecidableEq

/-- Where a value an Activity's work writes as its own lives: which values no output mapping consumes a completion may
carry. -/
inductive LocalValues where
  /-- BPMN 2.0.2 §10.4.1: nowhere, since the result is the Activity's OutputSet, so such a value is rejected (`undeclared-output`). -/
  | outputSet
  /-- CIB-EXT-0015: in a local, as a delegate's `setVariableLocal` leaves it: of the Activity's frame
  (`Program.framesElement`), or of the enclosing scope occurrence where it has none. -/
  | activityLocals
  deriving DecidableEq

/-- Which names a Multi-Instance completion condition reads besides the instance's own locals
([expression semantics](../../../docs/kernel/semantics/EXPRESSION-SEMANTICS-SPEC.md#counter-values)). -/
inductive MultiInstanceCounters where
  /-- BPMN 2.0.2 Table 10.30 names no expression variable: no counter name resolves. -/
  | none
  /-- CIB-INT-0018: `loopCounter`, `nrOfInstances`, `nrOfActiveInstances` and `nrOfCompletedInstances` with CIB's
  values, each a Java `Integer`. -/
  | cibLocals
  deriving DecidableEq

/-- The names CIB-INT-0018 binds, in `cibLocals`' order: the instance's index, the count, the active and the completed
instances (`MultiInstanceActivityBehavior.java:49-54`). -/
def multiInstanceCounterNames : List String :=
  ["loopCounter", "nrOfInstances", "nrOfActiveInstances", "nrOfCompletedInstances"]

/-- What a Multi-Instance count or collection that is unavailable or of the wrong kind does. -/
inductive MultiInstanceInputFailure where
  /-- BPMN 2.0.2 §10.4.2: an unavailable input holds the occurrence; a wrong kind is a semantic failure. -/
  | hold
  /-- CIB-INT-0019: the operation fails, following the stimulus table. -/
  | rollback
  deriving DecidableEq

/-- When a sequential Multi-Instance Activity reads its input collection (PC-MI-08); a parallel one reads it once, as
it creates every instance. -/
inductive CollectionRead where
  /-- Once, as the Activity is entered: BPMN 2.0.2 §13.3.7 evaluates the number of instances once and is silent on
  re-reading the items. -/
  | entrySnapshot
  /-- CIB re-reads the collection as an instance completes, before the next one begins
  (`SequentialMultiInstanceActivityBehavior.java:57`). -/
  | sequentialReread
  deriving DecidableEq

/-- Which values a Multi-Instance cardinality counts by. -/
inductive MultiInstanceCount where
  /-- BPMN 2.0.2 Table 10.29: the expression "MUST evaluate to an integer". -/
  | integer
  /-- CIB-EXT-0033: CIB's `resolveLoopCardinality`, which also counts a String through `Integer.parseInt` and an
  integral Decimal, at Java's `int` width. -/
  | javaInt
  deriving DecidableEq

/-- What an Activity's output mappings read besides the values its completion or effect result submits. -/
inductive OutputContext where
  /-- BPMN 2.0.2 §10.4.2: nothing; the outputs map the submitted values alone. -/
  | submission
  /-- CIB-EXT-0031: the variables visible from the Activity's own scope, its captured inputs first. -/
  | activityScope
  deriving DecidableEq

/-- What a Business Rule Task executes. -/
inductive BusinessRuleTask where
  /-- BPMN 2.0.2 §10.3.3 leaves the rule engine open, so a Business Rule Task has no meaning the kernel executes. -/
  | refused
  /-- CIB-EXT-0032: `camunda:decisionRef` names a DMN 1.3 decision table the program carries
  ([decision semantics](../../../docs/kernel/semantics/DECISION-SEMANTICS-SPEC.md)). -/
  | decisionTable
  deriving DecidableEq

/-- What a Task carrying the project's `bpmnLean:taskDefinition` extension does
([work semantics](../../../docs/kernel/semantics/WORK-SEMANTICS-SPEC.md#tasks-without-work)). -/
inductive ConfiguredTask where
  /-- BPMN 2.0.2 §7.7, §8.3.3: an extended Task type that waits for the external work its handler type names. -/
  | externalWork
  /-- CIB-LIM-0011: CIB ignores the extension and passes the Task through as an Abstract Task, so a profile that claims
  CIB compatibility refuses it rather than open work CIB never opens. -/
  | refused
  deriving DecidableEq

/-- What a Script Task executes ([script semantics](../../../docs/kernel/semantics/SCRIPT-SEMANTICS-SPEC.md)). -/
inductive ScriptTask where
  /-- BPMN 2.0.2 §10.3.3 names no script language, so a Script Task has no meaning the kernel executes. -/
  | refused
  /-- A JavaScript Script Task is an effect the host evaluates over a committed snapshot of the visible variables. -/
  | javascript
  deriving DecidableEq

/-- Where a position held by an element continues when a converging Inclusive Gateway asks whether it can still reach
one of its empty inputs ([flow semantics](../../../docs/kernel/semantics/FLOW-SEMANTICS-SPEC.md#inclusive-join-activation-and-reach)). -/
inductive InclusiveJoinReach where
  /-- BPMN 2.0.2 Table 13.3 leaves it open; the standards reading also follows the host's Boundary Events (§10.5.4). -/
  | withBoundaries
  /-- CIB-INT-0020: `InclusiveGatewayActivityBehavior#isReachable` follows only outgoing transitions. -/
  | outgoingOnly
  deriving DecidableEq

/-- How one closure orders the branches of a split. -/
inductive BranchSchedule where
  /-- BPMN 2.0.2 Table 13.1, §13.3.1: branches are concurrent and any interleaving is permitted, so admission refuses a
  split one of whose branches writes a name another reads or writes in the closure (`flow.concurrentWrite`), or removes,
  resumes, compensates or wakes work another branch begins or completes (`flow.concurrentInterference`), so the closure's
  order is immaterial. -/
  | orderInvariant
  /-- CIB-OP-0016: in Sequence Flow declaration order, each branch to its next wait, join or end before the next starts
  (`PvmAtomicOperationTransitionDestroyScope:128-134`, `CommandInvocationContext:95,139`), an idle scope occurrence
  completing before the next token moves (`PvmAtomicOperationActivityEnd:105`). -/
  | declarationDepthFirst
  deriving DecidableEq

/-- How often a non-interrupting Conditional boundary or Event Sub-Process start fires while its condition holds
([subscriptions semantics](../../../docs/kernel/semantics/SUBSCRIPTIONS-SEMANTICS-SPEC.md#conditions)). -/
inductive ConditionalRetrigger where
  /-- BPMN 2.0.2 Tables 10.89, 10.90: it is triggered when its condition becomes true, so it fires again only after an
  evaluation found the condition false. `camunda:variableName` and `camunda:variableEvents` are refused. -/
  | edge
  /-- CIB-EXT-0035: each offered write whose evaluation is true fires it, same-value updates included, filtered by
  `camunda:variableName` and `camunda:variableEvents` (`ConditionalEventDefinition.java:91-113`). -/
  | eachWrite
  deriving DecidableEq

/-- What a firing does whose work an interruption of the same evaluation removes before that work begins. BPMN 2.0.2
orders no simultaneous triggers (§13.4.4) and times no token on a Sequence Flow (§13.3.1), so the interruption may come
before the work (`Feature.Subscriptions.settleOvertaken`). -/
inductive OvertakenFiring where
  /-- The input is refused (`interrupted-before-wait`): CIB runs the first firing to its wait first (CIB-LIM-0055). -/
  | refused
  /-- The firing occurred and is consumed, and its continuation is cancelled before it begins, which the journal says
  (`Transition.dropped`). -/
  | dropped
  deriving DecidableEq

/-- What a literal Timer value the pinned parser cannot read does. -/
inductive MalformedTimer where
  /-- BPMN 2.0.2 Table 10.101: the value MUST conform to ISO 8601, so such a model is refused at admission. -/
  | refused
  /-- CIB-EXT-0036: the model deploys and the arming fails, rolling back the input that reached it. -/
  | rollsBackArming
  deriving DecidableEq

/-- What a Message's `name` is. -/
inductive MessageNames where
  /-- BPMN 2.0.2 Table 8.48: a text description; a Message is addressed by its identifier, so a nameless Message is
  admitted and a name is never an expression. -/
  | description
  /-- CIB-LIM-0022: CIB addresses a Message subscription by its name, which must be non-blank and unique among the
  subscriptions of one event scope, and may be an expression resolved when the subscription opens. -/
  | addresses
  deriving DecidableEq

/-- What entering an embedded Sub-Process or Transaction without a start Event does. -/
inductive ScopeStart where
  /-- BPMN 2.0.2 §13.3.4: the Scope begins its Activities and Scopes that have no incoming flow. -/
  | implicit
  /-- CIB-LIM-0024: such a Scope is refused at admission, as CIB refuses deploying a Sub-Process without a start
  Event and fails entering such a Transaction. -/
  | required
  deriving DecidableEq

/-- What addresses a Signal. -/
inductive SignalNames where
  /-- BPMN 2.0.2 Table 10.100: an event references its Signal by `signalRef`, a QName; the Signal's `name` is
  descriptive (`tSignal.name` is `xsd:string`, `Semantic.xsd:1394`). -/
  | identifier
  /-- CIB keys a Signal subscription and a throw by the Signal's `name`, an expression where it holds one
  (`BpmnParse.java:474-498`, `EventSubscriptionDeclaration#resolveExpressionOfEventName`). -/
  | addresses
  deriving DecidableEq

/-- What a Signal carries besides its address. -/
inductive SignalPayload where
  /-- No variables. BPMN 2.0.2 §10.5.1 moves a Signal's data only through a throw's Data Input and a catch's Data Output,
  which admission refuses (`throw.signal.dataInput`, `event.outputs`). -/
  | none
  /-- CIB installs a Signal's variables into the receiving scope and the instance a Signal start creates
  (`EventHandlerImpl.java:56-58`, `SignalEventHandler.java:56-57`, `SignalEventReceivedCmd.java:179`). -/
  | variables
  deriving DecidableEq

/-- Whom an external Signal reaches. -/
inductive SignalDelivery where
  /-- BPMN 2.0.2 Table 10.88: a Signal is broadcast to every process that can receive it. -/
  | broadcastOnly
  /-- CIB also delivers an external Signal to the one execution a request names (`SignalEventReceivedCmd.java:119-131`). -/
  | occurrenceTargeted
  deriving DecidableEq

/-- What a Conditional root start Event evaluates. -/
inductive ConditionalStart where
  /-- BPMN 2.0.2 Table 10.84: the condition's environment lies outside the process, so no start input carries it. -/
  | refused
  /-- CIB evaluates a root start condition per request over the submitted variables alone
  (`EvaluateStartConditionCmd.java:49-83`, `DefaultConditionHandler.java:44-134`). -/
  | submittedContext
  deriving DecidableEq

/-- How a Call Activity's `calledElement` names the process it calls. -/
inductive CalledElementResolution where
  /-- BPMN 2.0.2 §15.3.2 and `Semantic.xsd:149`: a QName resolved against the element's namespace bindings, whose local
  part is the called process's id. -/
  | qualifiedName
  /-- CIB reads `calledElement` as a definition key text and selects by its `calledElementBinding`
  (`BpmnParse.java:3934, 3945-3990`, `CallableElementUtil.java:75-103`). -/
  | cibKey
  deriving DecidableEq

/-- Which Message throw forms run. -/
inductive MessageThrowForms where
  /-- BPMN 2.0.2 Tables 10.88 and 10.89: a Message throw sends a Message and names no transport, so it is refused. -/
  | refused
  /-- CIB runs a Message throw with a declared implementation as a Service Task and passes on one without
  (`BpmnParse.java:1643-1659`, `3174-3189`; CIB-EXT-0039, CIB-INT-0027). -/
  | cibForms
  deriving DecidableEq

/-- Which deployment errors admission raises besides BPMN validity (AD7). -/
inductive DeploymentErrors where
  /-- BPMN 2.0.2 alone decides what deploys. -/
  | bpmnValidity
  /-- CIB-LIM-0075: CIB also refuses deploying forms BPMN 2.0.2 or the Camunda extension schema allows, each classified
  in the register with its own refusal code (`Program.deploymentFacts`, an empty `camunda:in` or `camunda:out`
  attribute, and CIB-LIM-0080's Exclusive Gateway outflows and Escalation boundary hosts). -/
  | cibDeployment
  deriving DecidableEq

/-- What a User Task's `documentation` means (A1). -/
inductive TaskDescription where
  /-- BPMN 2.0.2 §8.3.1: documentation documents the element and has no effect on execution. -/
  | informational
  /-- CIB-EXT-0050: CIB evaluates the joined documentation as an expression and publishes it as the task's description
  (`BpmnParse.java:2833-2836`, `TaskDecorator#initializeTaskDescription`) when the task opens; the kernel evaluates it
  after the name as a Task field and publishes it, refusing an expression under Simple Boolean (`work.user.description`). -/
  | published
  deriving DecidableEq

/-- What an Activity whose one outgoing flow is conditional means. -/
inductive SoleConditionalOutflow where
  /-- BPMN 2.0.2's Sequence Flow rules (§8.4.13, `BPMN-2.0.2.md:3025`): a conditional flow from an Activity needs another outgoing
  flow, so the form is refused (`flow.soleConditionalOutflow`). -/
  | refused
  /-- CIB-EXT-0053: CIB deploys it and evaluates the condition like any outgoing condition, rolling the command back
  when it fails (`BpmnActivityBehavior.java:115-116`). -/
  | evaluated
  deriving DecidableEq

/-- What an Event that no Sequence Flow leaves means, where BPMN requires one. -/
inductive EventOutflow where
  /-- BPMN 2.0.2 §10.5.2 and §10.5.4 (`BPMN-2.0.2.md:7430`, `:7707`, `:7729`): a Start Event, a boundary Event but a
  Compensation one and an intermediate Event but a throwing Link are sources of a Sequence Flow, so the form is refused
  (`start.withoutOutflow`, `event.withoutOutflow`). -/
  | required
  /-- CIB-EXT-0054: CIB deploys it and ends the path at the Event (`BpmnActivityBehavior.java:118-127`). -/
  | endsPath
  deriving DecidableEq

/-- What a process level or Sub-Process with a Start Event and no End Event means. -/
inductive LevelEnd where
  /-- BPMN 2.0.2 §10.5.3 (`BPMN-2.0.2.md:7490`): a level with a Start Event has an End Event, so the form is refused
  (`start.withoutEnd`). -/
  | required
  /-- CIB-EXT-0055: CIB deploys it and ends each path where no flow leaves, as BPMN's implicit End Event does. -/
  | implicit
  deriving DecidableEq

/-- What a catching Link Event that a Sequence Flow enters means. -/
inductive LinkCatchInflow where
  /-- BPMN 2.0.2 §10.5.2 and §10.5.4 (`BPMN-2.0.2.md:7312`, `:7739`): a catching Link has no incoming flow, so the form
  is refused (`link.catchWithIncoming`). -/
  | refused
  /-- CIB-EXT-0056: CIB deploys it and passes a token arriving by the flow on (`IntermediateCatchLinkEventActivityBehavior.java:29-31`). -/
  | passesOn
  deriving DecidableEq

/-- What a Gateway with at most one incoming and at most one outgoing flow means. -/
inductive GatewayFlows where
  /-- BPMN 2.0.2 §10.6.1 (`BPMN-2.0.2.md:8723`): a Gateway merges or splits, so the form is refused
  (`gateway.neitherMergeNorSplit`). -/
  | mergeOrSplit
  /-- CIB-EXT-0057: CIB deploys it and runs it by its kind's own rule, a token passing through. -/
  | passThrough
  deriving DecidableEq

/-- What a Call's `camunda:in businessKey` gives its called instance (`CallWork.businessKeys`). -/
inductive CalledBusinessKey where
  /-- BPMN 2.0.2 names no business key for a called instance (§10.3.6), so the copy is refused (`work.call.businessKey`). -/
  | refused
  /-- CIB-EXT-0059: CIB evaluates it in the Call's execution after its inputs, a String the key and `null` none, another
  type rolling back (`CallableElementActivityBehavior.java:115-129`, `CallableElement.java:52-63`). -/
  | evaluated
  deriving DecidableEq

/-- What a declared CIB implementation no binding matches selects (`ServiceWork.keyed`, `MessageThrow.keyed`). -/
inductive ImplementationKeys where
  /-- No handler: the work is refused as unbound (`work.service.unboundImplementation`,
  `throw.message.unboundImplementation`, CIB-LIM-0051). -/
  | refused
  /-- CIB-EXT-0061 (OD1): the declared text is an opaque handler key under its family's protocol, run by a host handler,
  never by Java. -/
  | opaque
  deriving DecidableEq

/-- Whether a process's initial Start Event may carry a form (`StartPayload.form`), which CIB reads there
(`BpmnParse.java:1052-1074`) and applies only through `FormService`; a form on any other start is refused under every
value (`start.form.notInitial`). -/
inductive StartForm where
  /-- Refused (`start.form`), as before the start form was carried. -/
  | refused
  /-- CIB-EXT-0060: admitted as passive metadata of the definition under the User Task form's one rule
  (`Admission.Work.form`). -/
  | initialMetadata
  deriving DecidableEq

/-- Whether a host may change an open User Task as CIB's `TaskService` does (`CommandAction.updateUserTask`): its
assignee (CIB-INT-0099), its owner, its delegation and its own variables (CIB-EXT-0065). BPMN 2.0.2 names a task's
potential and actual owners (§10.3.4.1) and no operation on them. -/
inductive TaskOperations where
  /-- Every update is refused (`task-operations`). -/
  | refused
  /-- CIB-INT-0099 and CIB-EXT-0065: each update acts as its `TaskService` call (`Feature.Work.updateUserTask`). -/
  | taskService
  deriving DecidableEq

/-- What a process-level Start Event's `camunda:initiator` names (`StartPayload.initiator`), which CIB keeps on the process
definition from whichever start names it (`BpmnParse.java:1006-1012`). -/
inductive Initiator where
  /-- BPMN 2.0.2 names no starting user, so the name is refused (`start.initiator`). -/
  | refused
  /-- CIB-EXT-0062: CIB sets the named variable of every root instance to the authenticated user, `null` without one,
  before the start variables (`ExecutionEntity.java:400-406`, `PvmExecutionImpl.java:278-295`); the kernel reads the
  start input's issuer (`StartInput.issuer`). A called process's name and two names in one process stay refused
  (`start.initiator.called`, `start.initiator.conflicting`). -/
  | installsActor
  deriving DecidableEq

/-- What a `camunda:inputParameter` or `outputParameter` whose value is a `camunda:list`, `camunda:map` or `camunda:script`
(`MappingSource.structured`) means, which neither BPMN 2.0.2 nor the standards reading defines. -/
inductive StructuredParameters where
  /-- No reading selects one, so it is refused (`mapping.structuredParameter`). -/
  | refused
  /-- CIB-EXT-0063: CIB builds the value from its node table at the parameter's document position
  (`BpmnParseUtil.java:152-239`), each leaf read as a scalar parameter (`Kernel.Feature.Data.construct`). -/
  | built
  deriving DecidableEq

/-- Where the search for an Escalation raised deeper inside an Event Sub-Process that matches that same handler goes
(CIB-INT-0022). Every profile runs `passesHandler`, at any depth of the handler. -/
inductive HandlerEscalation where
  /-- BPMN 2.0.2 §13.5.4: the running handler is passed and the search goes on outward. -/
  | passesHandler
  /-- CIB catches it with that handler again and re-enters it without bound (`EscalationEventDefinitionFinder.java:58-61`).
  Admission refuses the selection (`profile.handlerEscalation.reentersHandler`, CIB-DEV-0015). -/
  | reentersHandler
  deriving DecidableEq

/-- The value domain's bounds (HD7, `docs/REWRITE-2-PROPOSAL.md`): project policy, not CIB limits (the portable-values
contract's "Finite limits"). A program carries them with its options, so an instance keeps the bounds it started with;
the defaults are the ratified rows, the one place their figures are written, and changing one is an owner decision. -/
structure Bounds where
  /-- Container levels a value nests at most. -/
  containerLevels : Nat := 4
  /-- Members of a List or a Map, and Strings of a String List, at most. -/
  containerMembers : Nat := 32
  /-- Tagged value nodes of a value, the root included, at most. -/
  valueNodes : Nat := 256
  /-- UTF-8 bytes of a value's canonical JSON at most. -/
  canonicalBytes : Nat := 16384
  /-- UTF-8 bytes of a String at most: a value's text, alone or as a member (owner decision 2026-12-29). Its canonical JSON
  counts against `canonicalBytes` too, so a List or a Map holds one text of this length and not two. -/
  textBytes : Nat := 8192
  /-- UTF-8 bytes of a name, a key or an identifier at most: a Map key, a handler's text, a code the model states, an opaque
  value's digest, an issuing user's identifiers, a task's users and groups and a business key. Its own figure, so a longer text
  lengthens none of them. -/
  keyBytes : Nat := 1024
  /-- UTF-8 bytes of a process instance's identifier at most (OD14): the host reserves room for an instance's identity
  across instances, so a shared bound, unlike the others, may be lowered only when no registered identity is longer
  (HD7). -/
  instanceIdentityBytes : Nat := 1024
  /-- Answers to script requests one input carries at most: a run that needs one more ends `unsupported`
  (`script-answer-bound`), so the host's reruns of one input stay bounded and one kernel run of the recorded input
  reproduces the outcome (SCRIPT-SEMANTICS-SPEC "Host-evaluated values inside a transition", item 7). -/
  scriptAnswers : Nat := 64
  /-- Answers to listener requests one input carries at most: a run that needs one more ends `unsupported`
  (`listener-answer-bound`), for the script bound's reason, so the host's reruns of one input stay bounded and one kernel
  run of the recorded input reproduces the outcome. Its own figure, so listener answers never take a script's share. -/
  listenerAnswers : Nat := 64
  /-- Variable operations one Script Task result or one listener answer carries at most (`VariableOp`, R-48, R-67): one
  with more ends `unsupported` (`script-operation-bound`), so what one answer can make the kernel do stays bounded. -/
  scriptOperations : Nat := 64
  /-- Micro-steps one input's closure runs at most (`Step.closureBound`): a closure that does not settle within them is
  `unsupported "closure-bound"`, committing nothing, never truncated (CIB-LIM-0016). The closure budget is a host
  capacity (O-T65) a program carries, so an instance keeps the budget it started with. -/
  closureSteps : Nat := 100000
  /-- State entries (`State.entryCount`) one closure's micro-steps may run over together at most
  (`Step.closureWorkBound`), refused as `closureSteps` is. A micro-step scans the state's lists, and a closure can grow
  them at every micro-step (a split whose one branch loops back while the other waits), so `closureSteps` alone lets a
  closure cost time quadratic in its length: 100000 such steps took 77 s to 200 s in the TypeScript kernel (measured
  2026-11-10). The longest closure of the retained scenarios runs over 12008 entries (`automatic-loop-long-burst`); a
  closure of constant small size still meets `closureSteps` first. -/
  closureWork : Nat := 10000000

/-- An XML QName as the reader resolved it: the namespace its prefix is bound to (the Definitions' `targetNamespace`
for an unprefixed name), and its local part, which names an element by its id (BPMN 2.0.2 §15.3.2). -/
structure QName where
  «namespace» : Option String
  localName : String
  deriving DecidableEq

/-- Whether a retained or inert extension is an attribute or an extension element (AD1), so an attribute and an element
of one expanded name never match each other's entry; an element is retained whole, its children with it. -/
inductive ExtensionForm where
  | attribute
  | element
  deriving DecidableEq

/-- An extension a profile finds inert (AD1) by its expanded name and form, on every BPMN element type but those in
`readOn`, the closed list on which pinned CIB reads it into execution; there it stays retained and refused. An element
type is the reader's `bpmn:` type name, as `RetainedExtension.elementType` carries it. -/
structure InertExtension where
  name : QName
  form : ExtensionForm
  readOn : List String

structure ProfileOptions where
  relations : List String := []
  evaluator : Evaluator := .simpleBoolean
  submission : SubmissionRule := .outputSet
  /-- When set, a User Task submission may name only variables a scope occurrence on the task's chain declares, each
  once, and its canonical JSON may take at most this many UTF-8 bytes (CIB-EXT-0020, `NSD-TASK-01`). -/
  scopeChainSubmissionBytes : Option Nat := none
  bounds : Bounds := {}
  undeclaredWrite : UndeclaredWrite := .refused
  errorPathOutputs : ErrorPathOutputs := .none
  raisedCallOutputs : RaisedCallOutputs := .none
  technicalFailure : TechnicalFailure := .hostFailure
  /-- An effect incident offers `cancelIncidentProcess` (CIB-OP-0009). -/
  incidentProcessCancellation : Bool := false
  continuationFailure : ContinuationFailure := .rolledBack
  conditionOrder : ConditionOrder := .afterOutputs
  messageCorrelation : MessageCorrelation := .modeledKey
  deliveryVariables : DeliveryVariables := .mappedOnly
  multiInstanceFinalBody : MultiInstanceFinalBody := .conditionEveryCompletion
  multiInstanceOutputs : MultiInstanceOutputs := .aggregates
  compensationOrder : CompensationOrder := .dependency
  compensationHandlerFailure : CompensationHandlerFailure := .failsInstance
  implicitCompensation : ImplicitCompensation := .refused
  errorExitCompensation : ErrorExitCompensation := .drops
  multiInstanceCompensation : MultiInstanceCompensation := .perSubProcessInstance
  cancelledInstanceCompensation : CancelledInstanceCompensation := .notCompensable
  transactionMethods : TransactionMethods := .compensateOnly
  compensationReferenceScope : CompensationReferenceScope := .visible
  abnormalScopeEnd : AbnormalScopeEnd := .withoutOutflow
  interruptedScopeEnd : InterruptedScopeEnd := .terminated
  unhandledError : UnhandledError := .failsInstance
  rootOutputsRerun : RootOutputsRerun := .none
  errorCatchVariables : ErrorCatchVariables := .refused
  callBindingTime : CallBindingTime := .programAssembly
  timerZone : Option String := none
  multiInstanceBinding : MultiInstanceBinding := .dataAssociations
  localValues : LocalValues := .outputSet
  outputContext : OutputContext := .submission
  multiInstanceCounters : MultiInstanceCounters := .none
  multiInstanceInputFailure : MultiInstanceInputFailure := .hold
  multiInstanceCount : MultiInstanceCount := .integer
  multiInstanceCollection : CollectionRead := .entrySnapshot
  businessRuleTask : BusinessRuleTask := .refused
  scriptTask : ScriptTask := .refused
  configuredTask : ConfiguredTask := .externalWork
  inclusiveJoinReach : InclusiveJoinReach := .withBoundaries
  branchSchedule : BranchSchedule := .orderInvariant
  conditionalRetrigger : ConditionalRetrigger := .edge
  overtakenFiring : OvertakenFiring := .dropped
  malformedTimer : MalformedTimer := .refused
  messageNames : MessageNames := .description
  scopeStart : ScopeStart := .implicit
  signalNames : SignalNames := .identifier
  signalPayload : SignalPayload := .none
  signalDelivery : SignalDelivery := .broadcastOnly
  conditionalStart : ConditionalStart := .refused
  calledElementResolution : CalledElementResolution := .qualifiedName
  messageThrowForms : MessageThrowForms := .refused
  deploymentErrors : DeploymentErrors := .bpmnValidity
  handlerEscalation : HandlerEscalation := .passesHandler
  taskDescription : TaskDescription := .informational
  soleConditionalOutflow : SoleConditionalOutflow := .refused
  eventOutflow : EventOutflow := .required
  levelEnd : LevelEnd := .required
  linkCatchInflow : LinkCatchInflow := .refused
  gatewayFlows : GatewayFlows := .mergeOrSplit
  implementationKeys : ImplementationKeys := .refused
  calledBusinessKey : CalledBusinessKey := .refused
  startForm : StartForm := .refused
  initiator : Initiator := .refused
  structuredParameters : StructuredParameters := .refused
  taskOperations : TaskOperations := .refused
  /-- CIB's engine-wide `failedJobRetryTimeCycle` text, the retry cycle of a job whose element states none or an empty
  one (AD8, `Hooks.retryCycleOf`); admission refuses one outside what the kernel reads (`profile.defaultRetryCycle`). -/
  defaultRetryCycle : Option String := none
  /-- The runs a job has before its incident opens where no retry cycle sets them (`Hooks.failedRun`): the retries CIB
  gives every job it creates, an effect's included (`JobEntity.java:69`, `DEFAULT_RETRIES`), 3 where a profile selects
  CIB-CFG-0022, else one run, since BPMN 2.0.2 defines no retry. -/
  defaultJobRetries : Nat := 1
  /-- AD1's inert table: the retained extensions (`Program.retainedExtensions`) admission lets pass, each on every
  element type outside its entry's `readOn`; every other is refused (`extension.retained`). The reader derives it from
  the selected relations, each stating why the item has no effect at the observation boundary where it passes: CIB-AGR-0034
  (`historyTimeToLive`), CIB-AGR-0035 (`isStartableInTasklist`), CIB-AGR-0036 (the Camunda Modeler's
  `executionPlatform` and its version), CIB-AGR-0037 (`camunda:properties`) and CIB-AGR-0038 (every other Camunda
  attribute). -/
  inertExtensions : List InertExtension := []

end Kernel
