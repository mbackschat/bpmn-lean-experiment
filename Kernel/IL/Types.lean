module

public import Kernel.IL.Types.Options
public import Kernel.IL.Types.Juel
public import Kernel.IL.Types.Decision
public import Kernel.IL.Types.Lexical
public import Kernel.IL.Types.Reference
public import Kernel.IL.Types.MultiInstance
public import Kernel.IL.Types.Message
public import Kernel.IL.Types.Work
public import Kernel.IL.Types.Recurrence
public import Kernel.IL.Types.Jobs

/-! # Kernel IL

The kernel's program representation: a flat table of elements keyed by identifier, fixed for every row of the
[coverage target](../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md). Each element is a header plus one payload record.
A field the admitted surface does not cover is refused by `Kernel.Admission`, never left out of these types
([forward-compatible restrictions](../../CLAUDE.md#forward-compatible-restrictions)).

Data values (`Value`) are the one nested inductive: element, scope and state structure is flat and refers by
identifier, but a business value is a tree on the wire and kernel logic never recurses through it.
-/

public section

namespace Kernel

structure ElementId where
  value : String
  deriving DecidableEq, Hashable, Inhabited

structure FlowId where
  value : String
  deriving DecidableEq, Hashable, Inhabited

/-! ## Subscriptions -/

/-- `signalRef` is the Signal the event references, `none` when the model names none; `name` is that Signal's `name`
(BPMN 2.0.2 Table 10.100), `none` when it has none. -/
structure SignalTrigger where
  signalRef : Option QName := none
  name : Option ValueSource := none

/-- A variable write a Conditional Event's `camunda:variableEvents` filter can name (`ConditionalEventDefinition.java:91-113`):
the kind of every write the kernel logs. -/
inductive VariableEvent where
  | create
  | update
  | delete
  deriving DecidableEq

/-- The `camunda:variableEvents` name of an event. -/
def VariableEvent.name : VariableEvent → String
  | .create => "create"
  | .update => "update"
  | .delete => "delete"

/-- Whether `name` names a variable event; the filter's names stay source text, so admission refuses any other. -/
def VariableEvent.named (name : String) : Bool :=
  [VariableEvent.create, .update, .delete].any (·.name == name)

structure ConditionTrigger where
  condition : Expression
  variableName : Option String := none
  variableEvents : List String := []

/-- `code = none` catches every Error: a catch naming no Error, and one naming an Error without an `errorCode`, which
BPMN 2.0.2 reads alike ("If there is no errorCode, then any error SHALL trigger the Event", Table 8.41) as CIB does
(`BpmnParse.java:3628-3633`), so the Error's identity decides nothing. -/
structure ErrorTrigger where
  code : Option String
  codeVariable : Option String := none
  messageVariable : Option String := none

/-- `code = none` catches every Escalation: a catch naming no Escalation, and one naming an Escalation without an
`escalationCode`, which BPMN 2.0.2 reads alike (Table 8.42) as CIB does (`BpmnParse.java:3684-3692`). -/
structure EscalationTrigger where
  code : Option String
  codeVariable : Option String := none

/-- A catching Event's definition the BPMN 2.0.2 tables do not list for a catch, so it has no trigger: none written
(`absent`; a None Event throws, Table 10.89), a Terminate, which only ends (Table 10.88), a Link outside a lone
intermediate catch, which `EventRole.linkCatch` carries (Tables 10.84, 10.86, 10.90; §10.5.1 lists no Multiple Link),
and a Timer giving no `timeDate`, `timeDuration` or `timeCycle` (Table 10.101), which has no time to fire. Admission
refuses each under every profile; a None start carries no subscription. -/
inductive UnlistedTrigger where
  | absent
  | terminate
  | link
  | timerWithoutTime

/-- Guarded type: `Kernel.Feature.Subscriptions` owns matching on it. -/
inductive Trigger where
  | timer (payload : TimerTrigger)
  | message (payload : MessageTrigger)
  | signal (payload : SignalTrigger)
  | condition (payload : ConditionTrigger)
  | error (payload : ErrorTrigger)
  | escalation (payload : EscalationTrigger)
  | compensation
  | cancel
  | unlisted (form : UnlistedTrigger)

/-- `alternatives` are a Multiple Event's definitions after the first, in document order, and `parallelMultiple` its
Parallel Multiple mark, also on an Event written without a definition (BPMN 2.0.2 §10.5.1); admission refuses both
(CIB-LIM-0008). `definitionRefs` name the reusable EventDefinitions the Event references (`eventDefinitionRef`,
§10.5.1), which `trigger` and `alternatives` read after its own definitions and admission refuses (CIB-LIM-0008).
`dataOutputs` are the catching Event's Data Outputs, which `outputs` read (#114). The Event's job settings live on its
`EventEnvelope`. -/
structure Subscription where
  trigger : Trigger
  outputs : List Mapping := []
  alternatives : List Trigger := []
  parallelMultiple : Bool := false
  definitionRefs : List String := []
  dataOutputs : List ItemDecl := []

/-- An element's or a process's `camunda:jobPriority` (`job`), read on every flow node and process
(`BpmnParse.java:1915`, `:631`), and `camunda:taskPriority` (`task`), read on an external task's element and process
(`BpmnParse.java:2559`, `:632`): a literal or an expression CIB evaluates when it creates the job or task, `none` when
absent. Admission refuses either until priorities are admitted (`job.priority`, `work.taskPriority`). -/
structure Priorities where
  job : Option ValueSource := none
  task : Option ValueSource := none

/-- A CIB execution listener's handler attribute: its `family`, never `externalTask`, which no listener declares; the
attribute's exact `text`, the key of the handler that answers for it, as `DeclaredImplementation.text` is a Service Task's;
the `delegateRoot` of an expression, as `ServiceWork.delegateRoot`; and the `camunda:field` injections CIB reads beside a
class or a delegate expression. -/
structure ListenerHandler where
  family : ImplementationFamily
  text : String
  delegateRoot : Option String
  fields : List FieldInjection

/-- What a CIB execution listener runs, the first its element declares of `camunda:class`, `camunda:expression`,
`camunda:delegateExpression` and a `camunda:script` child (`BpmnParse#parseExecutionListener`, `BpmnParse.java:4488-4523`). -/
inductive ListenerImplementation where
  | handler (payload : ListenerHandler)
  | script (payload : ParameterScript)

/-- A CIB execution listener (`camunda:executionListener`), each holder's in document order, which is the order CIB runs
them in. `event` is as written: CIB requires `start` or `end` on a flow node and a process and refuses any other at
deployment (`BpmnParse.java:4454-4464`), and ignores it on a Sequence Flow, whose listeners all run on `take`
(`:4466-4479`). `implementation` is `none` where the listener declares none, which CIB refuses at deployment. Admission
refuses every listener (`Kernel.Admission.Listeners`). -/
structure ExecutionListener where
  event : Option String := none
  implementation : Option ListenerImplementation := none

/-- What CIB parses on an Event or Gateway besides its definition: its asynchronous continuations
(`BpmnParse#parseAsynchronousContinuation`, `:2435-2444`; a start's `:953`, an intermediate catch's `:1523`, an
intermediate throw's `:1628`, an End's `:3220`, a boundary's `:3281`, a Gateway's `:2069`, `:2086`, `:2101`, `:2155`),
the `camunda:exclusive` of their jobs (`:4750-4752`) and the texts of its `camunda:failedJobRetryTimeCycle` elements
(`DefaultFailedJobParseListener.java:49-80`, `:83-102`), with the types `Envelope` gives an Activity's; and its
`camunda:inputOutput` parameters, which CIB parses only on an intermediate catch or throw and an End
(`BpmnParse.java:782`, `:1426`, `:2135`, `:3217`), refusing an End's outputs at deployment (`:4851-4853`), and with which
the Event becomes a variable scope (`:4800-4815`), each list in document order with a structured parameter as a mapping
whose source is structured (`MappingSource`). The reader fills the parameters only where CIB parses them. Its execution
`listeners` CIB parses on each of them (`:964`, `:1558`, `:1679`, `:2071`, `:2088`, `:2107`, `:2157`, `:3222`, `:3355`).
An Event's begin evaluates its inputs into its frame (`Kernel.Feature.Work.enterEvent`); its outputs nothing evaluates.
Admission refuses each (`Kernel.Admission.Work.eventEnvelope`) but an intermediate or End Event's continuations, which
stand jobs (`Element.jobBefore`, `Element.jobAfter`) at the positions `Kernel.Admission.Work.deferredPosition` admits; a
Message throw refuses its own parameters and continuations first (`throw.message.ioMapping`,
`throw.message.asynchronous`). -/
structure EventEnvelope where
  asyncBefore : Bool := false
  asyncAfter : Bool := false
  exclusive : Option Bool := none
  retryCycles : List ValueSource := []
  inputs : List Mapping := []
  outputs : List Mapping := []
  /-- The Event's or Gateway's `camunda:jobPriority`; admission refuses it (`job.priority`). -/
  priorities : Priorities := {}
  listeners : List ExecutionListener := []

/-- `sourceId` is the identifier the model's author wrote, which publication shows; `id` is unique in the program, as
`Header.id` is. -/
structure Boundary where
  id : ElementId
  sourceId : String
  subscription : Subscription
  interrupting : Bool
  outgoing : List FlowId
  envelope : EventEnvelope := {}

/-! ## Throws -/

/-- `binding = none` is an unbound pass-through (PC-MESSAGE-09); `delegateRoot` as `ServiceWork.delegateRoot`. CIB runs a
bound throw as a Service Task (`BpmnParse.java:1643-1653`), so the throw also carries what a Service Task's runs:
`implementation` names a declared CIB implementation attribute other than `camunda:delegateExpression` (`class`,
`expression`, `type` or `topic`), whose text names product code, as an unbound Service Task's does; `resultVariable` as
`ScriptWork.resultVariable`; and the `camunda:field` injections beside a delegate
expression. Its Event's `camunda:inputOutput` parameters, asynchronous continuations and execution listeners are the
Event's (`EventEnvelope`). Admission refuses each (`throw.message.implementation`, `.resultVariable`, `.ioMapping`,
`.asynchronous`, `.field`). `properties` are its Event's `camunda:properties`, which CIB reads only for an
external task, a declared `camunda:type` admission refuses whole (`throw.message.implementation`), so they run nothing.
`messageRef` and `operationRef` are the Message the throw sends and the Operation it invokes (BPMN 2.0.2 Table 10.99):
the standards profile refuses every Message throw (`throw.message.bound`, `.unbound`), and CIB's forms read neither
(CIB-EXT-0039, CIB-INT-0027). -/
structure MessageThrow where
  binding : Option EffectBinding := none
  -- guard-exception(19): CIB's forms never read it, and the standards profile refuses every Message throw.
  messageRef : Option String := none
  -- guard-exception(19): CIB's forms never read it, and the standards profile refuses every Message throw.
  operationRef : Option String := none
  /-- As `ServiceWork.keyed`, for `binding`. -/
  keyed : Bool := false
  delegateRoot : Option String := none
  fields : List FieldInjection := []
  payload : List Mapping := []
  implementation : Option String := none
  resultVariable : Option String := none
  -- guard-exception(19): read by CIB only for an external task, which `throw.message.implementation` refuses whole.
  properties : List ExtensionProperty := []
  /-- The `camunda:connector` of its Message definition (`Connector`), refused (`throw.message.connector`). -/
  connector : Option Connector := none

/-- `signalRef` and `name` as `SignalTrigger`'s; `payload` is the throw's copy list in document order, its Data Input
Associations, then the `camunda:in` entries of its definition, a `variables="all"` one copying every visible variable
where it stands (PC-SIGNAL-01). -/
structure SignalThrow where
  signalRef : Option QName := none
  name : Option ValueSource := none
  payload : List VariableCopy := []
  businessKey : Option Expression := none
  asynchronous : Bool := false

/-- `code` is the referenced Error's `errorCode`, `none` without an Error or a code, which admission refuses
(`throw.error.withoutCode`). -/
structure ErrorThrow where
  code : Option String
  message : Option ValueSource := none

/-- `code` is the referenced Escalation's `escalationCode`, `none` without an Escalation or a code, which admission
refuses (`throw.escalation.withoutCode`). -/
structure EscalationThrow where
  code : Option String

structure CompensationThrow where
  activity : Option ElementId
  waitForCompletion : Bool

/-- A throwing Event's definition the BPMN 2.0.2 tables do not list for a throw, so it has no result: a Timer or a
Conditional, which only catch (Tables 10.88, 10.89), and a Link outside a lone intermediate throw, which
`EventRole.linkThrow` carries (Table 10.88 lists no Link End; §10.5.1 no Multiple Link). Admission refuses each under
every profile; what the definition holds has no meaning on a throw and is not read. -/
inductive UnlistedThrow where
  | timer
  | condition
  | link

/-- Guarded type: `Kernel.Feature.Propagation` owns matching on it. -/
inductive Throw where
  | none
  | message (payload : MessageThrow)
  | signal (payload : SignalThrow)
  | error (payload : ErrorThrow)
  | escalation (payload : EscalationThrow)
  | compensation (payload : CompensationThrow)
  | cancel
  | terminate
  | unlisted (form : UnlistedThrow)

/-! ## The shared activity envelope -/

/-- A Standard Loop (BPMN 2.0.2 §10.3.8, Table 10.28; §13.3.6): the `loopCondition`, whether it is tested before each
iteration, and the `loopMaximum`, `none` when unbounded. Admission refuses it under every profile
(`activity.standardLoop`, CIB-LIM-0067). -/
-- guard-exception(19): refused whole (`activity.standardLoop`, `Kernel.Admission.Data`), so no field is read.
structure StandardLoop where
  loopCondition : Option Expression := none
  testBefore : Bool := false
  loopMaximum : Option Int := none

/-- Where a compensation Association is declared: a Process, by its id, or a Sub-Process. -/
inductive AssociationContainer where
  | process (id : String)
  | scope (id : ElementId)

/-- A compensation Association from an element's compensation boundary Event to `handler`, with the container that
declares it. CIB links it only from a container holding both the boundary and the handler, searching nested
Sub-Processes (`BpmnParse.java:848-883`, `CoreActivity.java:42-54`), and deploys any other unlinked; admission refuses
such an Association (`compensation.associationScope`, CIB-LIM-0060). -/
structure CompensationAssociation where
  handler : ElementId
  declaredIn : AssociationContainer

structure Envelope where
  incoming : List FlowId := []
  outgoing : List FlowId := []
  inputs : List Mapping := []
  outputs : List Mapping := []
  boundaries : List Boundary := []
  multiInstance : Option MultiInstance := none
  /-- The Activities and Scopes an Association names as this element's compensation handlers; admission admits at most
  one (`compensation.handlerCount`), the list keeps a second for that refusal. -/
  compensationHandlers : List ElementId := []
  /-- The compensation Associations from the element's compensation boundary, which name those handlers; a Compensation
  Event Sub-Process has none. -/
  compensationAssociations : List CompensationAssociation := []
  /-- BPMN `isForCompensation` (Table 10.3): the element is a compensation handler, outside the normal flow. -/
  forCompensation : Bool := false
  /-- PC-CF-07. -/
  defaultFlow : Option FlowId := none
  /-- A transaction boundary before the element begins and after it completes (CIB-EXT-0027). -/
  asyncBefore : Bool := false
  asyncAfter : Bool := false
  /-- The `camunda:exclusive` of the element's jobs, `none` when absent (`BpmnParse.java:4750-4752`), and the texts of
  its `camunda:failedJobRetryTimeCycle` elements (`DefaultFailedJobParseListener.java:158-178`), each a literal or an
  expression CIB evaluates when the job fails (`DefaultJobRetryCmd.java:148-158`); admission refuses both (`job.exclusive`,
  `job.retryCycle`), a second cycle first (`job.retryCycleRepeated`), an expression as `job.retryCycleExpression`. -/
  exclusive : Option Bool := none
  retryCycles : List ValueSource := []
  /-- The element's Standard Loop, beside which `multiInstance` is `none`. -/
  standardLoop : Option StandardLoop := none
  /-- The element's `camunda:jobPriority` and, on an external task's element, its `camunda:taskPriority`; admission
  refuses both (`job.priority`, `work.taskPriority`). -/
  priorities : Priorities := {}
  /-- The element's execution listeners. CIB runs a looping element's once for each instance, never for its
  Multi-Instance body. -/
  listeners : List ExecutionListener := []

/-! ## Elements -/

structure ActivityPayload where
  work : Work
  envelope : Envelope := {}

/-- BPMN `transactionMethod`. CIB reads no such attribute (`BpmnParse#parseTransaction`). -/
inductive TransactionMethod where
  | compensate
  | store
  | image
  | other (uri : String)
  deriving DecidableEq

structure TransactionScope where
  method : TransactionMethod := .compensate

/-- Guarded type: `Kernel.Feature.Scopes` owns matching on it. -/
inductive ScopeKind where
  | embedded
  | transaction (payload : TransactionScope)
  | eventSubProcess (start : Subscription) (interrupting : Bool)

structure ScopePayload where
  kind : ScopeKind
  children : List ElementId
  localVariables : List String := []
  /-- The item names the Scope declares, which exist per Scope occurrence (BPMN 2.0.2 §10.4.1): its Properties and Data
  Objects, read and written in the declaring occurrence (`Program.itemScope?`). -/
  items : List String := []
  envelope : Envelope := {}

inductive Placement where
  | intermediate
  | finish
  deriving DecidableEq

inductive EventRole where
  | catch (subscription : Subscription)
  | throw (record : Throw)
  | linkCatch (name : String)
  | linkThrow (name : String)

/-- `alternativeThrows` are a Multiple throw Event's definitions after the first, in document order (BPMN 2.0.2
§10.5.1). `definitionRefs` name the reusable EventDefinitions a throw or Link Event references (`eventDefinitionRef`),
read after its own definitions; a catch carries them on its subscription. Admission refuses them (CIB-LIM-0008). -/
structure EventPayload where
  role : EventRole
  placement : Placement
  incoming : List FlowId := []
  outgoing : List FlowId := []
  alternativeThrows : List Throw := []
  definitionRefs : List String := []
  envelope : EventEnvelope := {}

/-- How an Event-Based Gateway begins (BPMN 2.0.2 §10.6.6): `instantiate="false"` is `none`; `instantiate="true"` is
`exclusive`, or `parallel` with `eventGatewayType="Parallel"`, which also reads `parallel` without `instantiate`. -/
inductive EventGatewayInstantiation where
  | none
  | exclusive
  | parallel

/-- Guarded type: `Kernel.Feature.Flow` owns matching on it. Conditional candidates keep document order; a Sequence
Flow's condition lives on the `Flow`. An Event-Based Gateway's arms are the targets of its outgoing flows. -/
inductive GatewayKind where
  | exclusive (candidates : List FlowId) (default : Option FlowId)
  | parallel
  | inclusive (candidates : List FlowId) (default : Option FlowId)
  | eventBased (instantiation : EventGatewayInstantiation)

structure GatewayPayload where
  kind : GatewayKind
  incoming : List FlowId := []
  outgoing : List FlowId := []
  envelope : EventEnvelope := {}

/-- `initiator` is the `camunda:initiator` variable name (`BpmnParse.java:1009-1012`), which admission refuses
(`start.initiator`), and `form` the start's form, which CIB reads only on its process's initial start
(`BpmnParse.java:1052-1074`); admission refuses it on any other start (`start.form.notInitial`). -/
structure StartPayload where
  subscription : Option Subscription
  outgoing : List FlowId := []
  initiator : Option String := none
  form : FormMetadata := {}
  envelope : EventEnvelope := {}

/-- `sourceId` is the identifier the model's author wrote, which publication shows. `Header.id` is unique in the
program, so that two versions of one called definition can coexist. -/
structure ElementOrigin where
  definition : Option DefinitionRef := none
  sourceId : String

structure Header where
  id : ElementId
  origin : ElementOrigin
  sourceType : String
  parent : Option ElementId

/-- Guarded type: `Kernel.Step` owns matching on it. -/
inductive Element where
  | activity (header : Header) (payload : ActivityPayload)
  | scope (header : Header) (payload : ScopePayload)
  | event (header : Header) (payload : EventPayload)
  | gateway (header : Header) (payload : GatewayPayload)
  | start (header : Header) (payload : StartPayload)

structure Flow where
  id : FlowId
  source : ElementId
  target : ElementId
  condition : Option Expression := none
  /-- BPMN 2.0.2 `isImmediate` (Table 8.51): an executable process reads an absent value as true and "cannot have a
  false value" (§10.9, `BPMN-2.0.2.md:9254`), so admission refuses false (`flow.notImmediate`). -/
  immediate : Bool := true
  /-- The flow's `take` listeners. -/
  listeners : List ExecutionListener := []

/-- A process the program carries besides its root process, for a Call Activity to call: its bound definition and
its process-level elements, which have no parent. -/
structure CalledProcess where
  definition : DefinitionRef
  children : List ElementId
  /-- The item names the process declares: its Properties, Data Objects and its own Data Inputs and Outputs; a Data
  Object reference declares none, it names its Data Object's item. They are declared at the instance root before any
  value is bound (BPMN 2.0.2 §10.4.1). -/
  variables : List String := []
  /-- Table 10.1 `isExecutable`, absent read as `false`. -/
  executable : Bool := true
  /-- The ItemAwareElements the process declares at any depth, by their identifiers, which its Data Associations name:
  Data Objects, Properties and the Data Inputs and Outputs of its own, its Activities' and its throw Events'
  specifications and of its Multi-Instance loops. A catch Event's and a Receive Task's Data Outputs are carried by
  their records (`Subscription.dataOutputs`, `ReceiveWork.dataOutputs`). -/
  declarations : List ItemDecl := []
  /-- The process's `camunda:jobPriority` and `camunda:taskPriority`, its jobs' and external tasks' fallback; admission
  refuses both (`job.priority`, `work.taskPriority`). -/
  priorities : Priorities := {}
  /-- The process's execution listeners, which CIB runs as an instance of it starts and ends. -/
  listeners : List ExecutionListener := []

/-- An extension the reader retained without consuming it (AD1's inert tier): its expanded `name`, the BPMN
`elementType` it sits on, the source identifier of that `element` (a process's own included) and its `form`. Only an
item whose register entry finds it without effect at the observation boundary may ever pass, so no value text is
carried: an item with effect is a typed field. The profile's inert table (`ProfileOptions.inertExtensions`) decides by name,
form and element type, and admission refuses every other (`extension.retained`). -/
structure RetainedExtension where
  name : QName
  elementType : String
  element : String
  form : ExtensionForm

/-- A form of the source that CIB Seven refuses deploying although BPMN 2.0.2 or the Camunda extension schema allows it,
in content the IL deliberately carries nothing else of (AD7): inert root declarations, a second single-valued element,
Diagram Interchange and form-field constraints. The reader records each as found, whatever the profile; admission
refuses the first under `DeploymentErrors.cibDeployment` and reads none under `bpmnValidity`
([CIB-LIM-0075](../../docs/CIB-BPMN-RELATION-REGISTER.md)). -/
inductive DeploymentFactKind where
  /-- A root Signal whose `name` an earlier root Signal has (`BpmnParse.java:478-482`). -/
  | signalNameRepeated
  /-- A root Signal without `id` (`BpmnParse.java:485-486`). -/
  | signalWithoutId
  /-- A root Signal without `name` (`BpmnParse.java:487-488`). -/
  | signalWithoutName
  /-- A root Error without `id` (`BpmnParse.java:505-506`). -/
  | errorWithoutId
  /-- A root Escalation without `id` (`BpmnParse.java:528-529`). -/
  | escalationWithoutId
  /-- A root Message whose `name` no JUEL parse reads (`BpmnParse.java:458-461`, `JuelExpressionManager.java:71-87`). -/
  | messageNameUnparsed
  /-- A root Signal whose `name` no JUEL parse reads (`BpmnParse.java:490`). -/
  | signalNameUnparsed
  /-- A second `bpmn:collaboration` of the Definitions (`BpmnParse.java:584`, `util/xml/Element.java:109-111`). -/
  | collaborationRepeated
  /-- A `bpmndi:BPMNPlane` without `bpmnElement` (`BpmnParse.java:4564-4566`). -/
  | planeWithoutElement
  /-- A `bpmndi:BPMNShape` without `bpmnElement` (`BpmnParse.java:4610-4612`). -/
  | shapeWithoutElement
  /-- A `bpmndi:BPMNEdge` without `bpmnElement` (`BpmnParse.java:4651-4653`). -/
  | edgeWithoutElement
  /-- A second `camunda:inputOutput` of one element (`BpmnParseUtil.java:71`, `util/xml/Element.java:109-111`). -/
  | inputOutputRepeated
  /-- A `camunda:inputOutput`, an empty one included, on an Event Sub-Process (`BpmnParse.java:4837-4840`). -/
  | eventSubProcessInputOutput
  /-- A second `camunda:formData` of one element (`DefaultFormHandler.java:95`, `util/xml/Element.java:109-111`). -/
  | formDataRepeated
  /-- A form field's `validator` constraint without a `config` or with an empty one (`FormValidators.java:52-57`). -/
  | validatorWithoutConfig
  /-- A form field's constraint whose `name` the pinned engine's default validator registry lacks
  (`FormValidators.java:79-82`, `ProcessEngineConfigurationImpl.java:2645-2654`). -/
  | constraintUnregistered
  /-- A form field whose `label` no JUEL parse reads (`DefaultFormHandler.java:127-131`, `JuelExpressionManager.java:71-87`). -/
  | labelUnparsed
  /-- A form field whose `defaultValue` no JUEL parse reads (`DefaultFormHandler.java:145-149`). -/
  | defaultValueUnparsed
  /-- A `date` form field whose `datePattern` Java's `SimpleDateFormat` rejects (`FormTypes.java:49-50`,
  `DateFormType.java:42`). -/
  | datePatternRejected
  /-- A Process's `camunda:historyTimeToLive` that CIB's parse refuses under `enforceHistoryTimeToLive`: empty, negative,
  or neither a Java `int` nor `P<int>D` (`HistoryTimeToLiveParser.java:104-134`, `ParseUtil.java:37-74`). -/
  | historyTimeToLiveInvalid

/-- One recorded `DeploymentFactKind` and the source identifier of the element it is about: the Signal, Error,
Escalation, Message, Collaboration or diagram element itself, the element holding the extension block, or the form's
User Task; `none` where that element has no identifier. -/
structure DeploymentFact where
  kind : DeploymentFactKind
  element : Option String

/-- A resource of the program's deployment that a script names as `deployment://<name>`, the one place CIB loads a
script's text from the deployment rather than its class path (`ResourceUtil.loadResourceContent`,
`ResourceUtil.java:43-81`): its `name` in the deployment, the SHA-256 of its exact bytes and the bytes read as UTF-8, as
CIB decodes them. Admission refuses every script that names a resource (`work.script.resource`, `expression.resource`),
so no evaluation reads one until a level admits them. -/
-- guard-exception(19): carried for the level that admits a script resource; every script naming one is refused.
structure ScriptResource where
  name : String
  sourceSha256 : String
  text : String

/-- `processes` lists the called processes; every other parentless element belongs to the root process, whose
declared item names are `variables` and whose ItemAwareElements are `declarations` (as `CalledProcess`'s). -/
structure Program where
  identity : ProgramIdentity
  options : ProfileOptions := {}
  elements : List Element
  flows : List Flow
  variables : List String := []
  processes : List CalledProcess := []
  /-- Table 10.1 `isExecutable` of the root process, absent read as `false`. -/
  executable : Bool := true
  /-- The DMN resources deployed with the source, which a Business Rule Task's `decisionRef` names. -/
  decisionResources : List DecisionResource := []
  /-- The deployment's resources its scripts name (`ScriptResource`), in name order. -/
  scriptResources : List ScriptResource := []
  retainedExtensions : List RetainedExtension := []
  declarations : List ItemDecl := []
  /-- The source forms CIB refuses deploying that the IL carries nothing else of, in source order. -/
  deploymentFacts : List DeploymentFact := []
  /-- The root process's priorities and execution listeners, as `CalledProcess`'s. -/
  priorities : Priorities := {}
  listeners : List ExecutionListener := []
  /-- The overriding priorities the population's job-definition command set on the program's job definitions, read
  before an element's or a process's when a job is created; admission refuses one (`job.priorityOverride`). -/
  jobPriorityOverrides : List JobPriorityOverride := []

/-! ## Queries

Read-only projections of a `Program`, in this module so that no module beyond the three hubs has more than five
direct importers (guard 15). They project; they never dispatch on what an element means, so matching here does not
compete with the dispatch owners.
-/

def Element.header : Element → Header
  | .activity header _ => header
  | .scope header _ => header
  | .event header _ => header
  | .gateway header _ => header
  | .start header _ => header

/-- The envelope of an Activity or Scope; other elements have none. -/
def Element.envelope? : Element → Option Envelope
  | .activity _ payload => some payload.envelope
  | .scope _ payload => some payload.envelope
  | .event _ _ => none
  | .gateway _ _ => none
  | .start _ _ => none

def Element.activity? : Element → Option (Header × ActivityPayload)
  | .activity header payload => some (header, payload)
  | .scope _ _ => none
  | .event _ _ => none
  | .gateway _ _ => none
  | .start _ _ => none

def Element.scope? : Element → Option (Header × ScopePayload)
  | .scope header payload => some (header, payload)
  | .activity _ _ => none
  | .event _ _ => none
  | .gateway _ _ => none
  | .start _ _ => none

def Element.event? : Element → Option (Header × EventPayload)
  | .event header payload => some (header, payload)
  | .activity _ _ => none
  | .scope _ _ => none
  | .gateway _ _ => none
  | .start _ _ => none

def Element.gateway? : Element → Option (Header × GatewayPayload)
  | .gateway header payload => some (header, payload)
  | .activity _ _ => none
  | .scope _ _ => none
  | .event _ _ => none
  | .start _ _ => none

def Element.start? : Element → Option (Header × StartPayload)
  | .start header payload => some (header, payload)
  | .activity _ _ => none
  | .scope _ _ => none
  | .event _ _ => none
  | .gateway _ _ => none

/-- The `camunda:jobPriority` and `camunda:taskPriority` an element carries itself, read through the kind views as
`executionListeners` reads its listeners, so no reader beyond the views matches `Element` (G18). -/
def Element.priorities (element : Element) : Priorities :=
  ((element.envelope?.map (·.priorities)) <|> (element.event?.map (·.2.envelope.priorities)) <|>
    (element.gateway?.map (·.2.envelope.priorities)) <|> (element.start?.map (·.2.envelope.priorities))).getD {}

/-- The subscription of a catch Event. -/
def EventPayload.catch? (payload : EventPayload) : Option Subscription :=
  match payload.role with
  | .catch subscription => some subscription
  | .throw _ => none
  | .linkCatch _ => none
  | .linkThrow _ => none

/-- The throw of a throw Event. -/
def EventPayload.throw? (payload : EventPayload) : Option Throw :=
  match payload.role with
  | .throw record => some record
  | .catch _ => none
  | .linkCatch _ => none
  | .linkThrow _ => none

/-- The Link name of a throwing Link Event. -/
def EventPayload.linkThrow? (payload : EventPayload) : Option String :=
  match payload.role with
  | .linkThrow name => some name
  | .catch _ => none
  | .throw _ => none
  | .linkCatch _ => none

/-- The Link name of a catching Link Event. -/
def EventPayload.linkCatch? (payload : EventPayload) : Option String :=
  match payload.role with
  | .linkCatch name => some name
  | .catch _ => none
  | .throw _ => none
  | .linkThrow _ => none

/-- What a throw is read for outside its owners: whether it terminates its scope, the Signal it
references, whose name `Kernel.Admission.Subscriptions.signalDefinitionNames` compares, what that Signal's receivers
install (its payload's copy targets, and every visible name under a `variables="all"` entry), and the effect a bound Message throw opens
(PC-MESSAGE-09). The IL's one match on `Throw`. -/
structure ThrowView where
  terminates : Bool := false
  signal : Option SignalTrigger := none
  installs : List String := []
  installsAll : Bool := false
  effect : Option EffectBinding := none
  /-- A Signal throw whole, for what it evaluates as it broadcasts (`Kernel.throwReads`). -/
  broadcast : Option SignalThrow := none
  /-- Whether CIB parses the throw as a scope of its own (`Element.standsAsScope`): a Compensation throw or End
  (`BpmnParse.java:1642`, `:3200`), a Cancel End (`:3168`) and a Message throw run as an external task (`:2556`), which is
  named by its `type`, as CIB's mail and shell tasks are, whose throws admission refuses with it
  (`throw.message.implementation`). -/
  scope : Bool := false

def throwView : Throw → ThrowView
  | .terminate => { terminates := true }
  | .compensation _ => { scope := true }
  | .signal record =>
    { signal := some { signalRef := record.signalRef, name := record.name },
      installs := (copiedMappings record.payload).map (·.target), installsAll := !(allVariables record.payload).isEmpty
      broadcast := some record }
  | .message record =>
    { effect := record.binding, scope := record.implementation == some "type" }
  | .none => {}
  | .error _ => {}
  | .escalation _ => {}
  | .cancel => { scope := true }
  | .unlisted _ => {}

/-- The effect a bound Message throw opens, as a Service Task's. -/
def Throw.effect? (thrown : Throw) : Option EffectBinding := (throwView thrown).effect

/-- The outgoing flows of an element, boundaries' flows excluded. -/
def Element.outgoing : Element → List FlowId
  | .activity _ payload => payload.envelope.outgoing
  | .scope _ payload => payload.envelope.outgoing
  | .event _ payload => payload.outgoing
  | .gateway _ payload => payload.outgoing
  | .start _ payload => payload.outgoing

/-- The `camunda:inputOutput` parameters of an element, its inputs and its outputs (`MappingDialect.ioParameter`): an
Activity's or Scope's among its other mappings, an Event's, Gateway's or start's on its `EventEnvelope`, where the
reader fills them only as CIB parses them. CIB makes an element carrying any of them a variable scope
(`BpmnParse.java:4799-4814`), whose output parameters run as it is destroyed (CIB-EXT-0016). -/
def Element.parameters (element : Element) : List Mapping × List Mapping :=
  let (inputs, outputs) := match element with
    | .activity _ payload => (payload.envelope.inputs, payload.envelope.outputs)
    | .scope _ payload => (payload.envelope.inputs, payload.envelope.outputs)
    | .event _ payload => (payload.envelope.inputs, payload.envelope.outputs)
    | .gateway _ payload => (payload.envelope.inputs, payload.envelope.outputs)
    | .start _ payload => (payload.envelope.inputs, payload.envelope.outputs)
  (inputs.filter (·.dialect == .ioParameter), outputs.filter (·.dialect == .ioParameter))

/-- The incoming flows of an element; a start Event has none. -/
def Element.incoming : Element → List FlowId
  | .activity _ payload => payload.envelope.incoming
  | .scope _ payload => payload.envelope.incoming
  | .event _ payload => payload.incoming
  | .gateway _ payload => payload.incoming
  | .start _ _ => []

/-- Whether the element is a Compensation Activity, an Activity or Scope marked `isForCompensation` (BPMN 2.0.2
§10.7.1, Table 10.3): the one reading of a compensation handler outside the Event Sub-Processes, whether an Association
names it or not, as CIB reads it (`BpmnParse.java:2057-2059`). -/
def Element.isCompensationActivity (element : Element) : Bool :=
  element.envelope?.any (·.forCompensation)

/-- One trigger, read uniformly: the payload of its kind, `none` for every other. The IL's one match on `Trigger`; a
reader outside its owners takes the field it is about. -/
structure TriggerView where
  timer : Option TimerTrigger := none
  message : Option MessageTrigger := none
  signal : Option SignalTrigger := none
  condition : Option ConditionTrigger := none
  /-- The variables a catch of an Error or Escalation sets from what it caught. -/
  variables : List String := []
  unlisted : Option UnlistedTrigger := none
  compensation : Bool := false

def triggerView : Trigger → TriggerView
  | .timer payload => { timer := some payload }
  | .message payload => { message := some payload }
  | .signal payload => { signal := some payload }
  | .condition payload => { condition := some payload }
  | .error payload => { variables := payload.codeVariable.toList ++ payload.messageVariable.toList }
  | .escalation payload => { variables := payload.codeVariable.toList }
  | .compensation => { compensation := true }
  | .cancel => {}
  | .unlisted form => { unlisted := some form }

/-- The Timer of a trigger, if it is one. -/
def Trigger.timer? (trigger : Trigger) : Option TimerTrigger := (triggerView trigger).timer

/-- The Message of a trigger, if it is one. -/
def Trigger.message? (trigger : Trigger) : Option MessageTrigger := (triggerView trigger).message

/-- The Conditional trigger of a trigger, if it is one. -/
def Trigger.condition? (trigger : Trigger) : Option ConditionTrigger := (triggerView trigger).condition

/-- Whether a trigger is a Compensation Event's. -/
def Trigger.isCompensation (trigger : Trigger) : Bool := (triggerView trigger).compensation

/-- The unlisted form of a trigger, if it is one. -/
def Trigger.unlisted? (trigger : Trigger) : Option UnlistedTrigger := (triggerView trigger).unlisted

/-- The start subscription of an Event Sub-Process scope, if it is one. -/
def ScopeKind.start? : ScopeKind → Option Subscription
  | .eventSubProcess start _ => some start
  | .embedded => none
  | .transaction _ => none

def ValueSource.literal? : ValueSource → Option String
  | .literal value => some value
  | .expression _ => none

/-- Whether an element begins when its parent Scope is entered without a none start Event: it has no incoming flow, is
no Compensation Activity and is no Event Sub-Process (BPMN 2.0.2 §10.7.1, §13.3.4, §13.5.5). -/
def Element.beginsImplicitly (element : Element) : Bool :=
  let eventSubProcess := ((element.scope?).bind fun (_, payload) => payload.kind.start?).isSome
  element.incoming.isEmpty && element.start?.isNone && !element.isCompensationActivity && !eventSubProcess

/-- Whether the element's asynchronous continuations stand as jobs of their own (PLAN:J design D): an Activity whose work
does (`Work.standsAsJob`) or a Sub-Process other than an Event Sub-Process, neither looping. A Transaction Sub-Process's
marks parse as an embedded one's (`BpmnParse.java:3881,3905`). -/
def Element.jobStanding (element : Element) : Bool :=
  (element.activity?.any fun (_, payload) => payload.work.standsAsJob && payload.envelope.multiInstance.isNone) ||
    element.scope?.any fun (_, payload) => payload.kind.start?.isNone && payload.envelope.multiInstance.isNone

/-- Whether the element hosts an effect: an Activity, looping or not, whose work opens a host effect or runs a script
(`Work.standsAsJob` false). The effect's wait stands for the job of its `asyncBefore`, its own or its loop's
(CIB-EXT-0001, PLAN:J design D), so the kernel crosses that mark inside the input and runs nothing past it there. -/
def Element.effectHost (element : Element) : Bool :=
  element.activity?.any fun (_, payload) => !payload.work.standsAsJob

/-- Whether the element's Multi-Instance body stands its `asyncBefore` as a job where a flow arrives: a looping Activity's
or a looping Sub-Process's other than an Event Sub-Process's, whatever its work, as CIB puts the element's marks on the
body (`BpmnParse.java:2412-2426`) and asks them where a flow arrives (`PvmAtomicOperationTransitionCreateScope.java:28-31`). -/
def Element.bodyStanding (element : Element) : Bool :=
  (element.activity?.any fun (_, payload) => payload.envelope.multiInstance.isSome) ||
    element.scope?.any fun (_, payload) => payload.kind.start?.isNone && payload.envelope.multiInstance.isSome

/-- Whether each instance of the element's Multi-Instance loop stands its `asyncBefore` as a job of its own (R-01),
`Element.jobStanding`'s looping twin: a looping Activity whose work stands as a job (`Work.standsAsJob`) or a looping
Sub-Process other than an Event Sub-Process, that is a body that stands its jobs (`Element.bodyStanding`) other than an
effect host's. A looping effect host's instance stands no job of its own: its effect's wait stands for the instance's
job (CIB-EXT-0001, PLAN:J design D), so the kernel crosses that mark inside the input. -/
def Element.instanceStanding (element : Element) : Bool :=
  element.bodyStanding && !element.effectHost

/-- Whether an arrival at the element waits for its `asyncBefore` job (`Element.jobStanding`, or its body's,
`Element.bodyStanding`), and whether its completion leaves by its `asyncAfter` jobs, one per flow it leaves by or, with
no outgoing flow, one `finish` job: any Activity's or Sub-Process's other than an Event Sub-Process's, an effect's
completion included, a looping one's on its Multi-Instance body's completion, which CIB's own marks stand at
(`BpmnParse.java:2412-2426`); and any intermediate or End Event's, whose job CIB creates at the same operations as an
Activity's (`PvmAtomicOperationTransitionCreateScope.java:28-31`,
`PvmAtomicOperationTransitionNotifyListenerTake.java:27-28`, `PvmAtomicOperationActivityEnd.java:42`), on the Event's
own job counter; and any Gateway's, whose `asyncBefore` job CIB creates per arriving execution, the join running in the
job, and its `asyncAfter` jobs one per transition it takes (`PvmAtomicOperationTransitionDestroyScope.java:96-135`).
A start Event's `asyncAfter` leaves by its jobs as an Activity's, as CIB parses a start's marks as any activity's
(`BpmnParse.java:953`, R-37); its `asyncBefore` stands no arrival's job, as no flow arrives at it, but its firing's
(`Program.standingStart?`, `Program.standingScopeStart?`). A boundary is no element (`Feature.Flow.leavesByJobs`). -/
def Element.jobBefore (element : Element) : Bool :=
  (element.jobStanding || element.bodyStanding) && element.envelope?.any (·.asyncBefore) ||
    (element.event?.any fun (_, payload) => payload.envelope.asyncBefore) ||
    element.gateway?.any fun (_, payload) => payload.envelope.asyncBefore
/-- An element's execution listeners, from whichever payload carries them. -/
def Element.executionListeners (element : Element) : List ExecutionListener :=
  ((element.envelope?.map (·.listeners)) <|> (element.event?.map (·.2.envelope.listeners)) <|>
    (element.gateway?.map (·.2.envelope.listeners)) <|> (element.start?.map (·.2.envelope.listeners))).getD []

def Element.jobAfter (element : Element) : Bool :=
  (element.activity?.any fun (_, payload) => payload.envelope.asyncAfter) ||
    (element.scope?.any fun (_, payload) => payload.kind.start?.isNone && payload.envelope.asyncAfter) ||
    (element.event?.any fun (_, payload) => payload.envelope.asyncAfter) ||
    (element.start?.any fun (_, payload) => payload.envelope.asyncAfter) ||
    element.gateway?.any fun (_, payload) => payload.envelope.asyncAfter

/-- Whether the element is a Compensation Event Sub-Process marked `asyncBefore`, which stands that mark as a job in its
handler context (R-07): CIB starts the Event Sub-Process with `executeActivity` (`CompensationEventHandler.java:70-71`),
whose start reaches the async-capable `ACTIVITY_START_CREATE_SCOPE`
(`PvmAtomicOperationActivityStartCreateScope.java:30`), unlike a Compensation Activity's `ACTIVITY_START` (CIB-LIM-0042). -/
def Element.standsHandler (element : Element) : Bool :=
  element.scope?.any fun (_, payload) => payload.envelope.asyncBefore && payload.kind.start?.any (·.trigger.isCompensation)

/-- Whether the element is an Event Sub-Process marked `asyncBefore` whose start a trigger fires, which stands that mark as
a job on its own job counter in the scope occurrence it fires in (R-06): CIB interrupts that scope occurrence or creates
the concurrent execution at the firing and makes `ACTIVITY_START_CREATE_SCOPE` the job's operation
(`PvmAtomicOperationInterruptScope.java:42`, `PvmAtomicOperationCreateConcurrentExecution.java:58-69`). A Compensation
one stands in its handler context instead (`Element.standsHandler`); an Error or Escalation one, which a raise's catch
begins (`Feature.Propagation`), stands none. A non-interrupting Timer one's firing that closes the Timer cancels the
Timer's reservation, which no begin takes (`Subscriptions.standFired`), as a start's and a boundary's do (R-37). -/
def Element.standsParent (element : Element) : Bool :=
  element.scope?.any fun (_, payload) => payload.envelope.asyncBefore && payload.kind.start?.any fun start =>
    let view := triggerView start.trigger
    view.timer.isSome || view.message.isSome || view.signal.isSome || view.condition.isSome

/-- Whether `id` is the element itself or one of its boundaries: what may number a job in the scope occurrence the
element is a child of (`Feature.Flow.openJob`), since a boundary leaves in its host's scope occurrence. -/
def Element.declares (element : Element) (id : ElementId) : Bool :=
  element.header.id == id || element.envelope?.any (·.boundaries.any (·.id == id))

/-- What a program's readers take of a Gateway's kind without matching it: the candidates and default of a conditional
Gateway, whether one activation may leave on several flows at once, and whether it waits for an event. -/
structure Routing where
  conditional : Option (List FlowId × Option FlowId)
  concurrent : Bool
  waits : Bool

def GatewayKind.routes : GatewayKind → Routing
  | .exclusive candidates default => { conditional := some (candidates, default), concurrent := false, waits := false }
  | .inclusive candidates default => { conditional := some (candidates, default), concurrent := true, waits := false }
  | .parallel => { conditional := none, concurrent := true, waits := false }
  | .eventBased _ => { conditional := none, concurrent := false, waits := true }

/-- Whether CIB parses the element's own execution as a scope, by the element alone (`Program.standsAsScope` adds the
one site its program decides): every `setScope(true)` of `BpmnParse` (`v2.2.0`) but a loop body's (`:1811`), which
`Program.keepsScope` adds. A Sub-Process of any kind (`:3887`, `:3907`), an Event-Based Gateway (`:2099`), the throws
`ThrowView.scope` names, an Activity whose work is one (`Work.scopeInLoop`) and, where the Activity does not loop, a
Call (`:4004`), the host of a boundary that catches no compensation (`:3297`) and an Activity carrying
`camunda:inputOutput` (`:4814`), as an Event does. CIB reads that last one by the element's presence, so the reader
refuses an empty one (CIB-LIM-0179), and a property declaration, the one further site (`:4247`, R-51). -/
def Element.standsAsScope (element : Element) : Bool :=
  let parameters := !(element.parameters.1.isEmpty && element.parameters.2.isEmpty)
  element.scope?.isSome ||
    (element.activity?.any fun (_, payload) =>
      payload.work.scopeInLoop || (payload.envelope.multiInstance.isNone &&
        (parameters || payload.work.call?.isSome ||
          payload.envelope.boundaries.any (!·.subscription.trigger.isCompensation)))) ||
    (element.event?.any fun (_, payload) => parameters || payload.throw?.any (throwView · |>.scope)) ||
    element.gateway?.any fun (_, payload) => payload.kind.routes.waits

/-- Whether `element` waits for an input before it completes, so a token that reaches it stops in its closure: a User,
Service or Receive Task, a Script or Business Rule Task whose result an external worker delivers, or a catching Event.
An Event-Based Gateway passes on, since each element it leads to waits. -/
def Element.waitsForInput (element : Element) : Bool :=
  (element.activity?.any fun (_, payload) =>
    payload.work.isUser || payload.work.isService || payload.work.receive?.isSome ||
      payload.work.reader?.any (·.isLeft)) ||
  element.event?.any fun (_, payload) => payload.catch?.isSome

namespace Program

def element? (program : Program) (id : ElementId) : Option Element :=
  program.elements.find? (fun element => element.header.id == id)

/-- Whether the element `id` stages its Multi-Instance instances behind their own `asyncBefore` jobs (R-01): its loop is
marked `asyncBefore` and each instance stands that mark as a job of its own (`Element.instanceStanding`), never an
effect host's, whose effect's wait stands for the job (CIB-EXT-0001). -/
def stagesInstances (program : Program) (id : ElementId) : Bool :=
  (program.element? id).any fun element =>
    element.instanceStanding && (element.envelope?.bind (·.multiInstance)).any (·.asyncBefore)

/-- Whether the element `id` is a Compensation Event Sub-Process whose `asyncBefore` stands as a job in its handler
context (`Element.standsHandler`, R-07); `Feature.Compensation.beginHandler` stands it in place of the handler's begin. -/
def standsHandler (program : Program) (id : ElementId) : Bool :=
  (program.element? id).any (·.standsHandler)

/-- Whether the element `id` is an Event Sub-Process whose `asyncBefore` stands as a job in the scope occurrence its
start fires in (`Element.standsParent`, R-06). -/
def standsParent (program : Program) (id : ElementId) : Bool :=
  (program.element? id).any (·.standsParent)

def flow? (program : Program) (id : FlowId) : Option Flow :=
  program.flows.find? (·.id == id)

def target? (program : Program) (flow : FlowId) : Option ElementId :=
  (program.flows.find? (·.id == flow)).map (·.target)

def source? (program : Program) (flow : FlowId) : Option ElementId :=
  (program.flows.find? (·.id == flow)).map (·.source)

/-- The Event-Based Gateway a catch Event is an arm of, if a flow from one enters it. -/
def armedBy? (program : Program) (payload : EventPayload) : Option ElementId :=
  payload.incoming.findSome? fun flow => (program.source? flow).bind fun source =>
    ((program.element? source).bind (·.gateway?)).bind fun (header, gateway) =>
      if gateway.kind.routes.waits then some header.id else none

/-- Whether CIB parses the element's own execution, one instance's of a looping Activity, as a scope: the one owner of
that reading (R-49, clause 4). `Element.standsAsScope`, and an intermediate catch no Event-Based Gateway arms
(`BpmnParse.java:1531`). -/
def standsAsScope (program : Program) (element : Element) : Bool :=
  element.standsAsScope ||
    element.event?.any fun (_, payload) => payload.catch?.isSome && (program.armedBy? payload).isNone

/-- Whether CIB keeps a scope execution for the element past its completion: its own (`standsAsScope`) or its loop
body's (`BpmnParse.java:1811`). -/
def keepsScope (program : Program) (element : Element) : Bool :=
  element.envelope?.any (·.multiInstance.isSome) || program.standsAsScope element

/-- Whether a begun occurrence of the element enters a frame of its own whether or not it has locals to put there
(R-49): the elements CIB parses as a scope where the profile keeps local values in a frame, and none under the standards
reading, whose occurrences enter one only where it holds something. -/
def framesElement (program : Program) (element : Element) : Bool :=
  match program.options.localValues with
  | .outputSet => false
  | .activityLocals => program.standsAsScope element

/-- Whether `element` is a process-level element of a called process. -/
def inCalledProcess (program : Program) (element : ElementId) : Bool :=
  program.processes.any (·.children.contains element)

/-- The elements whose parent is `parent`; `none` is the root process level. -/
def children (program : Program) (parent : Option ElementId) : List Element :=
  program.elements.filter fun element =>
    element.header.parent == parent && !(parent.isNone && program.inCalledProcess element.header.id)

/-- The start Event `id` of the root process, read off the root's children: a called process's start and a
Sub-Process's are none. -/
def rootStart? (program : Program) (id : ElementId) : Option StartPayload :=
  (program.children none).findSome? fun child => child.start?.bind fun (header, payload) =>
    if header.id == id then some payload else none

/-- The start Event `id` of the root process where its `asyncBefore` stands as a job (R-37): the instance starts with that
job in place of the start's begin, as CIB makes the process start the job's operation
(`PvmAtomicOperationProcessStart.java:31-38`). A Sub-Process's start stands at its scope's begin
(`standingScopeStart?`); a called process's is none. -/
def standingStart? (program : Program) (id : ElementId) : Option StartPayload :=
  (program.rootStart? id).filter (·.envelope.asyncBefore)

/-- Whether the start Event `id` is marked `asyncBefore`: where an instance starts at it, its job stands in the
instance's root in place of its begin, the root's (`standingStart?`, `Step.standRoot`) and a called process's, which its
Call stands (`Feature.Work.Call.invoke`), as CIB makes the called instance's `PROCESS_START` the job's operation
(`PvmAtomicOperationProcessStart.java:31-38`, `AsyncStartEventTest.java:108-126`). -/
def startStands (program : Program) (id : ElementId) : Bool :=
  (program.element? id).any fun element => element.start?.any (·.2.envelope.asyncBefore)

/-- The start Event of the Scope `scope` where its `asyncBefore` stands as a job (R-37): its job stands inside the scope
occurrence the Scope's begin entered, in place of the start's begin, and its run begins the start afresh there, as CIB
creates the start's job once the Scope's execution exists: an Event Sub-Process's triggered start
(`PvmExecutionImpl.java:632-648`), and an embedded Sub-Process's or Transaction's none start, whose Conditional Event
Sub-Processes CIB evaluates at the Scope's execute, before it (`PvmAtomicOperationActivityExecute.java:44-47`,
`AsyncStartEventTest.java:130-156`). Read off the Scope's children, so the job's element is one the entered scope
occurrence declares; admission gives a Scope one start Event (`start.subProcessTrigger`), the one
`Feature.Scopes.innerStart?` begins. -/
def standingScopeStart? (program : Program) (scope : ElementId) : Option ElementId :=
  (program.children (some scope)).findSome? fun child => child.start?.bind fun (header, payload) =>
    if payload.envelope.asyncBefore then some header.id else none

/-- Whether the process an instance runs declares the item `name`: the root process for `none`, else the called
process of the definition its Call bound. -/
def declares (program : Program) (definition : Option DefinitionRef) (name : String) : Bool :=
  match definition with
  | none => program.variables.contains name
  | some bound => program.processes.any fun process => process.definition == bound && process.variables.contains name

/-- The Scope element that declares the item `name` (`ScopePayload.items`); `none` for any other name, a process's item
included. Element identifiers are unique, so at most one Scope declares it. -/
def itemScope? (program : Program) (name : String) : Option ElementId :=
  (program.elements.find? fun element => ((element.scope?).map (·.2.items.contains name)).getD false).map (·.header.id)

/-- The carried processes a Call's selector admits for `caller` (`CallWork.selects`);
admission requires exactly one. Two versions of one key coexist because `Header.id` stays unique (PC-SCOPE-03). -/
def calledProcessFor (program : Program) (resolution : CalledElementResolution) (caller : CallerRef)
    (work : CallWork) : List CalledProcess :=
  let chosen := work.selects resolution caller (program.processes.map (·.definition))
  program.processes.filter (chosen.contains ·.definition)

/-- Whether a Call names the root process: by QName under `qualifiedName`, by key text under `cibKey`. -/
def callsRoot (program : Program) (resolution : CalledElementResolution) (work : CallWork) : Bool :=
  work.namesDefinition resolution { key := program.identity.processId, «namespace» := program.identity.«namespace» }

/-- Every decision the program carries with its definition identity and the resource that declares it: its id as the key,
its version and tag, and its resource's deployment, tenant and digest. -/
def decisionDefinitions (program : Program) : List (DefinitionRef × DecisionResource × Decision) :=
  program.decisionResources.flatMap fun resource => resource.decisions.map fun decision =>
    ({ key := decision.id, version := decision.version, versionTag := decision.versionTag
       deployment := resource.deployment, tenant := resource.tenant, sourceSha256 := some resource.sourceSha256 },
     resource, decision)

/-- The decision a Business Rule Task's work selects for `caller`, with the resource that
declares it and so resolves its required decisions: the one definition its literal key and binding admit
(`CallBinding.selects`), `none` for an expression key, none or several. -/
def decisionSelected? (program : Program) (caller : CallerRef) (work : RuleWork) :
    Option (DecisionResource × Decision) := do
  let key ← work.decision.literal?
  let carried := program.decisionDefinitions
  match work.binding.selects caller (·.key == key) (carried.map (·.1)) with
  | [chosen] => (carried.find? (·.1 == chosen)).map (·.2)
  | _ => none

/-- The decision `decisionSelected?` selects. Admission refuses a key two resources declare (`decision.duplicateId`), so
under the admitted `latest` binding the key alone decides. -/
def decisionFor? (program : Program) (caller : CallerRef) (work : RuleWork) : Option Decision :=
  (program.decisionSelected? caller work).map (·.2)

/-- The process-level elements of a called process. -/
def processChildren (program : Program) (process : CalledProcess) : List Element :=
  process.children.filterMap program.element?

/-- The start Event a Call begins its called process at: the first of the process's process-level None Start Events,
the one start BPMN 2.0.2 §10.5.2 invokes a called Process at (`BPMN-2.0.2.md:7348`). Admission refuses a Call whose bound
process has none (`work.call.calledWithoutNoneStart`). -/
def calledStart? (program : Program) (process : CalledProcess) : Option Header :=
  (program.processChildren process).findSome? fun child => child.start?.bind fun (start, payload) =>
    if payload.subscription.isNone then some start else none

/-- The `camunda:initiator` a process names, the root's for `none`, from whichever of its starts names it, as CIB keeps
it on the process definition (`BpmnParse.java:1006-1012`); admission admits one name per process
(`start.initiator.conflicting`). -/
def initiatorOf (program : Program) (process : Option CalledProcess) : Option String :=
  (((process.map program.processChildren).getD (program.children none)).filterMap Element.start?).findSome? (·.2.initiator)

/-- The elements on the level of `header`'s element: its parent's children, or at a process's top level that process's
own, since `children none` is only the root process's and a called Process behaves as a normal Process (BPMN 2.0.2
§13.3.4). -/
def siblings (program : Program) (header : Header) : List Element :=
  match header.parent, program.processes.find? (·.children.contains header.id) with
  | none, some process => program.processChildren process
  | parent, _ => program.children parent

/-- The called process `header`'s element belongs to: the one whose top level holds the element or its outermost
enclosing element; `none` for an element of the root process. -/
def processOf (program : Program) (header : Header) : Option CalledProcess :=
  let rec outermost : Nat → ElementId → ElementId
    | 0, id => id
    | fuel + 1, id =>
      match (program.element? id).bind (·.header.parent) with
      | some parent => outermost fuel parent
      | none => id
  let top := outermost program.elements.length header.id
  program.processes.find? (·.children.contains top)

/-- The caller a Call or a Business Rule Task on `header`'s element binds for: its copy's deploy ordinal and tenant, for
an element of another deployment's process the program carries, else the program's own, so a process binds the same
callees in every program that carries it (PC-SCOPE-03). -/
def caller (program : Program) (header : Header) : CallerRef :=
  match (program.processOf header).filter (·.definition.deployment.isSome) with
  | some process => { deployment := process.definition.deployment, tenant := process.definition.tenant }
  | none => { deployment := program.identity.deployment, tenant := program.identity.tenant }

/-- The source element type of an element or boundary, which semantic publication shows. A boundary has no header; BPMN
has one element type for it. -/
def sourceType? (program : Program) (id : ElementId) : Option String :=
  match program.element? id with
  | some element => some element.header.sourceType
  | none => (program.elements.find? fun element =>
      (element.envelope?.any (·.boundaries.any (·.id == id)))).map fun _ => "boundaryEvent"

/-- A boundary by its id, with the element it is attached to. -/
def boundary? (program : Program) (id : ElementId) : Option (Element × Boundary) :=
  program.elements.findSome? fun element =>
    (element.envelope?.bind fun envelope => envelope.boundaries.find? (·.id == id)).map (element, ·)

/-- The execution listeners the element or boundary `id` declares, its own and never its host's; none for an identifier
the program declares neither. -/
def executionListeners (program : Program) (id : ElementId) : List ExecutionListener :=
  match program.element? id with
  | some element => element.executionListeners
  | none => ((program.boundary? id).map (·.2.envelope.listeners)).getD []

/-- The priorities of the process that declares `header`'s element: a called process's own, else the root's
(`Program.priorities`). -/
def processPriorities (program : Program) (header : Header) : Priorities :=
  ((program.processOf header).map (·.priorities)).getD program.priorities

/-- The `camunda:jobPriority` CIB evaluates as it creates a job of `element` (`JobDeclaration.java:145-156`,
`DefaultJobPriorityProvider.java:38-46`): a boundary's own, else the element's own, else the declaring process's
(`DefaultPriorityProvider.java:106-131`); `none` where none carries one, CIB's default of 0. A job a looping element
stands for its Multi-Instance body (`inner = false`) reads the process's alone: CIB parses the body as an activity of
its own (`BpmnParse.java:1807-1820`), which the attribute read of `createActivityOnScope` (`:1915`) never reaches, while an
instance's job and the Timer of its User Task's timeout belong to the inner activity, which carries it. -/
def jobPrioritySource (program : Program) (element : ElementId) (inner : Bool) : Option ValueSource :=
  match program.boundary? element with
  | some (host, boundary) => boundary.envelope.priorities.job <|> (program.processPriorities host.header).job
  | none =>
    (program.element? element).bind fun found =>
      let body := !inner && found.envelope?.any (·.multiInstance.isSome)
      (if body then none else found.priorities.job) <|> (program.processPriorities found.header).job

/-- The `camunda:taskPriority` CIB evaluates as it creates the external task of `element`
(`ExternalTaskActivityBehavior.java`, `DefaultExternalTaskPriorityProvider`): the element's own, else the declaring
process's, `none` for CIB's default of 0. An external task belongs to the inner activity of a looping element. -/
def taskPrioritySource (program : Program) (element : ElementId) : Option ValueSource :=
  (program.element? element).bind fun found => found.priorities.task <|> (program.processPriorities found.header).task

/-- The outgoing flows of an element or a boundary, a boundary's own and never its host's: what an asynchronous
continuation's job of either leaves by (`Feature.Subscriptions.fireJob`). `none` for an identifier the program declares
neither. -/
def outgoing? (program : Program) (id : ElementId) : Option (List FlowId) :=
  match program.element? id with
  | some element => some element.outgoing
  | none => (program.boundary? id).map (·.2.outgoing)

/-- The identifier publication and addressing show for an element or boundary: the one its author wrote. -/
def publicId (program : Program) (id : ElementId) : ElementId :=
  match program.element? id with
  | some element => ⟨element.header.origin.sourceId⟩
  | none => ((program.boundary? id).map fun (_, boundary) => ⟨boundary.sourceId⟩).getD id

/-- The identifiers whose public identifier (`publicId`) may be `id`: every element's and boundary's whose author wrote
`id`, and `id` itself, which names itself where no element or boundary has it. One pass over the program, never over a
state, which an occurrence reference resolves through (`Hooks.Ctx.refOccurrences`). -/
def publicNamed (program : Program) (id : ElementId) : List ElementId :=
  (id :: program.elements.flatMap fun element =>
    (if element.header.origin.sourceId == id.value then [element.header.id] else []) ++
      ((element.envelope?.map fun envelope => (envelope.boundaries.filter (·.sourceId == id.value)).map (·.id)).getD [])).eraseDups

end Program

/-- Whether the element's occurrences are published: a Link Event, throw or catch, publishes none, since its token
passes on as if the Sequence Flow connected the elements around it (`onward`), the observation contract's Link exception
([publication](../../docs/kernel/semantics/PUBLICATION-AND-OBSERVATION-SEMANTICS-SPEC.md#flow-node-occurrences),
CIB-AGR-0018). -/
def Program.publishesOccurrences (program : Program) (id : ElementId) : Bool :=
  ((program.element? id).bind (·.event?)).all fun (_, payload) => payload.linkThrow?.isNone && payload.linkCatch?.isNone

end Kernel
