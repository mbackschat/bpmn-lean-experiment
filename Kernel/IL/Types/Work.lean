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

/-- A `camunda:taskListener` of event `timeout`: its mandatory identifier and Timer (`BpmnParse.java:3095-3110`). Its body is
a listener's, which R-18 owns. -/
structure TaskTimeout where
  id : String
  trigger : TimerTrigger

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
  timeouts : List TaskTimeout := []
  /-- The task's `bpmn:property` entries CIB reads, each an `ioParameter` mapping from its `camunda:src` or `srcExpr` to its
  `dst`, written once as the task begins (R-51; `VariableDeclaration.java:44-75`, `ExecutionEntity.java:394-398`). -/
  properties : List Mapping := []

/-- `instantiate` marks a Receive Task that instantiates its Process (BPMN 2.0.2 §10.3.3, Table 10.10).
`dataOutputs` are the Data Outputs of its `ioSpecification` and `outputSets` counts its OutputSets; a Receive Task
associated with a Message has at most one of each (§10.4.1, "Receive Task Mapping"). -/
structure ReceiveWork where
  message : MessageTrigger
  instantiate : Bool := false
  dataOutputs : List ItemDecl := []
  outputSets : Nat := 0

/-- The CIB implementation family a Service Task-like element declares, in CIB's precedence
(`BpmnParse#parseServiceTaskLike`, `:2271-2305`): `camunda:type="external"`, then `camunda:class`, `camunda:delegateExpression`
and `camunda:expression`. -/
inductive ImplementationFamily where
  | externalTask
  | javaClass
  | delegateExpression
  | expression
  deriving DecidableEq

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
  (work.reader?.any Sum.isRight) || (work.service?.any (·.declared.any (·.family == .externalTask))) ||
    (work.receive?.any (·.message.messageRef.isSome)) ||
      (work.user?.any fun task => !task.timeouts.isEmpty || !task.properties.isEmpty)

end Kernel
