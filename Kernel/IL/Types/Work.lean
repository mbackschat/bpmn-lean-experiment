module

public import Kernel.IL.Types.Expression
public import Kernel.IL.Types.Message
public import Kernel.IL.Types.Reference

/-! # Work

What an Activity does, one record per kind, and the IL's queries on it. Part of `Kernel.IL.Types`, which re-exports it.
-/

public section

namespace Kernel

/-- A `camunda:formRef` and the `formRefBinding` and `formRefVersion` beside it, each the attribute's text
(`BpmnParse.java:2851-2886`); admission refuses every one (`work.user.formRef`, `start.formRef`): the kernel has no
deployed form definition to resolve it against (OD6). -/
-- guard-exception(19): refused whole with its holder (`start.formRef`, `work.user.formRef`), so no field is read.
structure FormRef where
  key : String
  binding : Option String := none
  version : Option String := none

/-- A form as CIB's one `DefaultFormHandler` reads it on a User Task and on a process's initial Start Event
(`DefaultFormHandler.java:76-200`, `BpmnParse.java:1052-1074`): its `camunda:formKey` text, its fields' `(id, type)` pairs in
document order and its `camunda:formRef`. One admission rule reads it for both holders (`Admission.Work.form`); every
other detail of the form is inert (`bpmn-source`'s `form.ts`). -/
structure FormMetadata where
  key : Option ValueSource := none
  fields : List (String × String) := []
  ref : Option FormRef := none

/-- Whether a holder declares a form: a key, a field or a reference. -/
def FormMetadata.declaresForm (form : FormMetadata) : Bool :=
  form.key.isSome || !form.fields.isEmpty || form.ref.isSome

/-- The CIB implementation family a Service Task-like element declares, in CIB's precedence
(`BpmnParse#parseServiceTaskLike`, `:2271-2305`): `camunda:type="external"`, then `camunda:class`, `camunda:delegateExpression`
and `camunda:expression`. -/
inductive ImplementationFamily where
  | externalTask
  | javaClass
  | delegateExpression
  | expression
  deriving DecidableEq

/-- A CIB execution or task listener's handler attribute: its `family`, never `externalTask`, which no listener declares;
the attribute's exact `text`, the key of the handler that answers for it, as `DeclaredImplementation.text` is a Service
Task's; the `delegateRoot` of an expression, as `ServiceWork.delegateRoot`; and the `camunda:field` injections CIB reads
beside a class or a delegate expression. -/
structure ListenerHandler where
  family : ImplementationFamily
  text : String
  delegateRoot : Option String
  fields : List FieldInjection

/-- What a CIB execution or task listener runs, the first its element declares of `camunda:class`, `camunda:expression`,
`camunda:delegateExpression` and a `camunda:script` child: CIB reads both kinds by that precedence, the fields beside a
class or a delegate expression alone (`BpmnParse#parseExecutionListener`, `BpmnParse.java:4488-4523`;
`#parseTaskListener`, `:3066-3093`). -/
inductive ListenerImplementation where
  | handler (payload : ListenerHandler)
  | script (payload : ParameterScript) -- guard-exception(19): admission refuses a script listener whole (`runsScript`)

/-- Whether a `camunda:script` is the implementation, which needs a script host (R-67). -/
def ListenerImplementation.scripted : ListenerImplementation → Bool
  | .script _ => true
  | .handler _ => false

/-- A CIB task listener (`camunda:taskListener`), which CIB reads on a User Task alone (`BpmnParse#parseTaskListeners`,
called only by `parseTaskDefinition` for a `userTask`, `:2977`, `:1401`), each in document order. `event` is as
written: CIB accepts `create`, `assignment`, `complete`, `update`, `delete` and `timeout` and refuses any other or none at
deployment (`:3046-3061`). `implementation` is read as an execution listener's (`ListenerImplementation`), `none` where
the listener declares none, which CIB refuses at deployment. A `timeout` listener's `id` and Timer CIB reads for that
event alone (`parseTimeoutTaskListener`, `:3095-3113`); `timer` is `none` where it declares no `timerEventDefinition` or
one without a time, and CIB refuses both, and a missing `id`, at deployment (`:3098-3104`, `:3594-3597`). Both stay
`none` for every other event, whose `id` and Timer CIB ignores. Admission refuses every task listener
(`Kernel.Admission.Work.taskListenerRefusal`). -/
structure TaskListener where
  event : Option String := none
  id : Option String := none
  implementation : Option ListenerImplementation := none
  timer : Option TimerTrigger := none

/-- A timeout listener's identifier and Timer, the view the kernel opens beside its task (R-N4): read from a `timeout`
`TaskListener` that declares both (`UserWork.timeouts`), never carried in the IL, so the listener alone owns its shape.
Its body is a listener's, which R-18 owns. -/
structure TaskTimeout where
  id : String
  trigger : TimerTrigger

/-- The timeout a task listener declares: its identifier and Timer, where it listens to `timeout` and declares both. -/
def TaskListener.timeout? (listener : TaskListener) : Option TaskTimeout :=
  if listener.event == some "timeout" then
    match listener.id, listener.timer with
    | some id, some trigger => some { id, trigger }
    | _, _ => none
  else none

/-- One `bpmn:property` of a User Task, by whose presence CIB makes the task a scope, whatever else it says
(`BpmnParse.java:4247`; `Work.scopeInLoop`). `name` is `none` where it declares none. `write` is the `ioParameter`
mapping from its `camunda:src` or `srcExpr` to its `dst`, `none` for a Property that declares none of them, which reads
and writes nothing. -/
structure TaskProperty where
  -- guard-exception(19): names the Property for a reader; what runs is decided by its presence and its write alone.
  id : String
  -- guard-exception(19): names the Property for a reader; what runs is decided by its presence and its write alone.
  name : Option String := none
  write : Option Mapping := none

/-- The name, assignee, candidates, dates and priority are values CIB creates an expression from
(`BpmnParse.java:2829-2831`, `:2946-2990`) and evaluates when the task opens (`TaskDecorator#decorate`): a literal is
read as written, an expression only under `Evaluator.juel` (the Task fields level). Each candidate entry is one entry of
CIB's comma list (`BpmnParse#parseCommaSeparatedList`), whose String value CIB splits again (`candidateSplit`). -/
structure UserWork where
  name : Option ValueSource := none
  assignee : Option ValueSource := none
  candidateUsers : List ValueSource := []
  candidateGroups : List ValueSource := []
  form : FormMetadata := {}
  dueDate : Option ValueSource := none
  followUpDate : Option ValueSource := none
  priority : Option ValueSource := none
  /-- The task's `documentation` as CIB joins it (`BpmnParse#parseDocumentation`: each text trimmed, a blank line
  between); what it means is the profile's `TaskDescription`. -/
  description : Option ValueSource := none
  /-- The task's `camunda:taskListener`s in document order (`TaskListener`); a timeout listener's Timer is read through
  `UserWork.timeouts`. -/
  taskListeners : List TaskListener := []
  /-- The task's `bpmn:property` entries in document order; what they write is read through `UserWork.propertyWrites`. -/
  properties : List TaskProperty := []

/-- The task's timeout listeners that declare an identifier and a Timer, in declaration order (`TaskListener.timeout?`). -/
def UserWork.timeouts (task : UserWork) : List TaskTimeout := task.taskListeners.filterMap TaskListener.timeout?

/-- What the task's properties write once as the task begins, in document order (R-51; `VariableDeclaration.java:44-75`,
`ExecutionEntity.java:394-398`). A Property without a write contributes nothing: no read, no write and no order. -/
def UserWork.propertyWrites (task : UserWork) : List Mapping := task.properties.filterMap (·.write)

/-- `instantiate` marks a Receive Task that instantiates its Process (BPMN 2.0.2 §10.3.3, Table 10.10).
`dataOutputs` are the Data Outputs of its `ioSpecification` and `outputSets` counts its OutputSets; a Receive Task
associated with a Message has at most one of each (§10.4.1, "Receive Task Mapping"). -/
structure ReceiveWork where
  message : MessageTrigger
  instantiate : Bool := false
  dataOutputs : List ItemDecl := []
  outputSets : Nat := 0

/-- One `camunda:errorEventDefinition` of an external task (`BpmnParse#parseCamundaErrorEventDefinitions`,
`BpmnParse.java:3365-3386`), which CIB evaluates when the task completes or fails and, on `true`, raises as a BPMN Error
(`ExternalTaskEntity.java:519-545`): its `errorRef` as written, `none` when absent, for which CIB skips the definition;
its `code`, the `errorCode` of the Error with that id, or else the `errorRef` text itself, as CIB resolves it; its
`expression`, `none` when absent, which never matches; and its `camunda:`-qualified `errorCodeVariable` and
`errorMessageVariable`, which admission refuses (`work.service.externalErrorDefinition.variables`). The worker's report
evaluates the others (`Kernel.Feature.Work.definedError`, CIB-EXT-0066). -/
structure ExternalErrorDefinition where
  errorRef : Option String
  code : Option String
  expression : Option Expression
  codeVariable : Option String := none
  messageVariable : Option String := none

/-- A declared CIB implementation: its family and the exact text that names it, the attribute's own or, for an external
task, its `camunda:topic` (OD1). For an external task, `topic` is that topic as CIB reads it: CIB makes an expression of
every topic (`BpmnParse#parseTopic`, `createParameterValueProvider`, `BpmnParse.java:4870-4876`), so a text with an
expression marker anywhere is an `expression` evaluated per execution, which admission refuses
(`work.service.topicExpression`) until admitted, and any other one a `literal` equal to `text`, the handler key; and
`errorDefinitions` are its `camunda:errorEventDefinition`s, which CIB reads for no other family. Both stay empty for every
other family. -/
structure DeclaredImplementation where
  family : ImplementationFamily
  text : String
  topic : Option ValueSource := none
  errorDefinitions : List ExternalErrorDefinition := []

/-- `(protocol, operation)` is the effect descriptor: an overlay's or built-in binding's, or else the family's protocol
and the declared text (OD1), which `keyed` marks and admission admits only under `ImplementationKeys.opaque`. `declared`
is the CIB implementation the source names. `delegateRoot` is the root
identifier of a `camunda:delegateExpression` or `camunda:expression`, which CIB resolves against process variables before
its beans (CIB-LIM-0017); admission compares it with the declared names. `resultVariable` is the name a
`camunda:expression`'s value is written to (`camunda:resultVariable`, or `resultVariableName` without it), which the
handler's success result writes; `fields` are the `camunda:field` injections. `taskDefinition` marks the work of a Task
that carries the project's `bpmnLean:taskDefinition` extension, which CIB ignores (CIB-LIM-0011), so admission can refuse
it where a profile selects `ConfiguredTask.refused`. `properties` are the element's `camunda:properties`, which CIB reads
only for an external task; admission refuses them there (`work.service.externalProperties`) and admits them beside
every other implementation, where they run nothing. `connector` is the element's `camunda:connector` (`Connector`),
refused (`work.service.connector`). -/
structure ServiceWork where
  protocol : String
  operation : String
  keyed : Bool := false
  declared : Option DeclaredImplementation := none
  delegateRoot : Option String := none
  resultVariable : Option String := none
  fields : List FieldInjection := []
  taskDefinition : Bool := false
  properties : List ExtensionProperty := []
  connector : Option Connector := none

/-- A Send Task. CIB parses one that declares a CIB implementation as a Service Task (`BpmnParse#parseSendTask`,
`BpmnParse.java:2505-2521`), so it carries that implementation (`declared`) and the `camunda:resultVariable` (or
`resultVariableName`) its `camunda:expression`'s value is written to, as `ServiceWork` does; admission refuses the
Send Task whole (`work.send`). -/
-- guard-exception(19): a Send Task is refused whole (`work.send`), so only admission's `delegateRoot` check reads one.
structure SendWork where
  binding : EffectBinding
  declared : Option DeclaredImplementation := none
  /-- As `ServiceWork.delegateRoot`. -/
  delegateRoot : Option String := none
  resultVariable : Option String := none
  fields : List FieldInjection := []
  recipient : Option ValueSource := none
  correlation : List CorrelationCriterion := []
  messageRef : Option String := none
  operationRef : Option String := none
  /-- As `ServiceWork.properties`. -/
  properties : List ExtensionProperty := []
  /-- As `ServiceWork.connector`. -/
  connector : Option Connector := none

/-- `format` is the `scriptFormat` attribute, `none` when absent, which CIB reads as `juel`, distinct from an empty one,
which CIB refuses at deployment (`ScriptUtil#getScript`'s `ensureNotEmpty`); admission refuses both
(`work.script.language`). `source` is the inline `script` element's text, `none` when the element is absent, which CIB
refuses at deployment unless a resource is given (`ScriptUtil#getScript`); `resource` is the external script a
`camunda:resource` names instead (CIB's `BpmnParse#parseScriptTaskElement`), which admission refuses
(`work.script.resource`, SCRIPT-SEMANTICS-SPEC). -/
structure ScriptWork where
  format : Option String := none
  source : Option String := none
  resultVariable : Option String := none
  resource : Option String := none

inductive DecisionResultMapping where
  | singleEntry
  | singleResult
  | collectEntries
  | resultList
  deriving DecidableEq

structure RuleWork where
  decision : ValueSource
  resultVariable : Option String := none
  binding : CallBinding := .latest
  resultMapping : DecisionResultMapping := .resultList
  tenant : Option ValueSource := none

/-- Guarded type: `Kernel.Feature.Work` owns matching on it. -/
inductive Work where
  | none
  | manual
  | user (payload : UserWork)
  | receive (payload : ReceiveWork)
  | service (payload : ServiceWork)
  | send (payload : SendWork)
  | script (payload : ScriptWork)
  | rule (payload : RuleWork)
  | call (payload : CallWork)

/-- The Call a work record names, if it is one. -/
def Work.call? : Work → Option CallWork
  | .call work => some work
  | Work.none => Option.none
  | .manual => Option.none
  | .user _ => Option.none
  | .receive _ => Option.none
  | .service _ => Option.none
  | .send _ => Option.none
  | .script _ => Option.none
  | .rule _ => Option.none

/-- The Service Task a work record names, if it is one. -/
def Work.service? : Work → Option ServiceWork
  | .service work => some work
  | Work.none => Option.none
  | .manual => Option.none
  | .user _ => Option.none
  | .receive _ => Option.none
  | .send _ => Option.none
  | .script _ => Option.none
  | .rule _ => Option.none
  | .call _ => Option.none

/-- Whether the work opens a host effect (a Service Task). -/
def Work.isService (work : Work) : Bool := work.service?.isSome

/-- Whether an external task's worker performs the work. -/
def Work.isExternalTask (work : Work) : Bool :=
  work.service?.any fun service => service.declared.any (·.family == .externalTask)

/-- The User Task a work opens, if it opens one. -/
def Work.user? : Work → Option UserWork
  | .user task => some task
  | Work.none => Option.none
  | .manual => Option.none
  | .receive _ => Option.none
  | .service _ => Option.none
  | .send _ => Option.none
  | .script _ => Option.none
  | .rule _ => Option.none
  | .call _ => Option.none

/-- Whether the work opens a User Task. -/
def Work.isUser (work : Work) : Bool := work.user?.isSome

/-- The names a work's own result writes, beside its element's mappings: a User Task's form fields and a Script,
Business Rule or Service Task's result variable. -/
def Work.results : Work → List String
  | .user task => task.form.fields.map (·.1)
  | .script work => work.resultVariable.toList
  | .rule work => work.resultVariable.toList
  | .service work => work.resultVariable.toList
  | Work.none => []
  | .manual => []
  | .receive _ => []
  | .send _ => []
  | .call _ => []

/-- The Receive work a record names, if it waits for a Message. -/
def Work.receive? : Work → Option ReceiveWork
  | .receive work => some work
  | Work.none => Option.none
  | .manual => Option.none
  | .user _ => Option.none
  | .service _ => Option.none
  | .send _ => Option.none
  | .script _ => Option.none
  | .rule _ => Option.none
  | .call _ => Option.none

/-- The Script or Business Rule work a record names: the two work kinds whose run reads the instance's variables
beside their element's mappings, a Script Task every visible variable (its effect opens with all of them,
`Kernel.Feature.Work.scriptSnapshot`) and a Business Rule Task its decision's inputs
(`Kernel.Feature.Decision.readInput`). -/
def Work.reader? : Work → Option (ScriptWork ⊕ RuleWork)
  | .script work => some (.inl work)
  | .rule work => some (.inr work)
  | Work.none => Option.none
  | .manual => Option.none
  | .user _ => Option.none
  | .receive _ => Option.none
  | .service _ => Option.none
  | .send _ => Option.none
  | .call _ => Option.none

/-- Whether an asynchronous continuation on the work stands as a job of its own (PLAN:J design D): none that opens a host
effect or runs a script, whose `asyncBefore` the effect's own wait stands for (CIB-EXT-0001, CIB-EXT-0038). Read from
the work's existing classifications, so it adds no dispatch site (guard 18); a Send Task counts as standing, as
admission refuses it (`work.send`) and its arrival is unsupported wherever it begins. -/
def Work.standsAsJob (work : Work) : Bool := !work.isService && !(work.reader?.any Sum.isLeft)

/-- Whether CIB parses an Activity as a scope for its work alone, a loop's inner Activity included: a DMN Business Rule
Task (`BpmnParse.java:2360`), an external task (`:2556`), a Receive Task with a `messageRef` (`:2755`) and a User Task with
a timeout listener (`:3105`) or a property (`:4246`). -/
def Work.scopeInLoop (work : Work) : Bool :=
  (work.reader?.any Sum.isRight) || work.isExternalTask ||
    (work.receive?.any (·.message.messageRef.isSome)) ||
      (work.user?.any fun task => !task.timeouts.isEmpty || !task.properties.isEmpty)

end Kernel
