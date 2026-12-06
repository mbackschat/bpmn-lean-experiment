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
(`BpmnParse.java:2851-2886`); admission refuses every one (`work.user.formRef`, `start.formRef`). -/
-- guard-exception(19): refused whole with its holder (`start.formRef`, `work.user.formRef`), so no field is read.
structure FormRef where
  key : String
  binding : Option String := none
  version : Option String := none

structure UserWork where
  name : Option String := none
  assignee : Option ValueSource := none
  candidateUsers : List ValueSource := []
  candidateGroups : List ValueSource := []
  formKey : Option String := none
  formFields : List (String × String) := []
  dueDate : Option ValueSource := none
  followUpDate : Option ValueSource := none
  priority : Option ValueSource := none
  formRef : Option FormRef := none
  /-- The task's `documentation` as CIB joins it (`BpmnParse#parseDocumentation`: each text trimmed, a blank line
  between); what it means is the profile's `TaskDescription`. -/
  description : Option ValueSource := none

/-- `instantiate` marks a Receive Task that instantiates its Process (BPMN 2.0.2 §10.3.3, Table 10.10).
`dataOutputs` are the Data Outputs of its `ioSpecification` and `outputSets` counts its OutputSets; a Receive Task
associated with a Message has at most one of each (§10.4.1, "Receive Task Mapping"). -/
structure ReceiveWork where
  message : MessageTrigger
  instantiate : Bool := false
  dataOutputs : List DataOutputDecl := []
  outputSets : Nat := 0

/-- `handlerKey` is the root identifier of the `camunda:delegateExpression` the binding was read from, which CIB
resolves against process variables before its beans (CIB-LIM-0017); admission compares it with the declared names.
`taskDefinition` marks the work of a Task that carries the project's `bpmnLean:taskDefinition` extension, which CIB
ignores (CIB-LIM-0011), so admission can refuse it where a profile selects `ConfiguredTask.refused`. -/
structure ServiceWork where
  protocol : String
  operation : String
  handlerKey : Option String := none
  taskDefinition : Bool := false

-- guard-exception(19): a Send Task is refused whole (`work.send`), so only admission's `handlerKey` check reads one.
structure SendWork where
  binding : EffectBinding
  /-- As `ServiceWork.handlerKey`. -/
  handlerKey : Option String := none
  recipient : Option ValueSource := none
  correlation : List CorrelationCriterion := []
  messageRef : Option String := none
  operationRef : Option String := none

/-- `source` is the inline `script` element's text, `none` when the element is absent, which CIB refuses at deployment
unless a resource is given (`ScriptUtil#getScript`); `resource` is the external script a `camunda:resource` names
instead (CIB's `BpmnParse#parseScriptTaskElement`), which admission refuses (`work.script.resource`,
SCRIPT-SEMANTICS-SPEC). -/
structure ScriptWork where
  format : String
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

/-- Whether the work opens a host effect (a Service Task). -/
def Work.isService : Work → Bool
  | .service _ => true
  | Work.none => false
  | .manual => false
  | .user _ => false
  | .receive _ => false
  | .send _ => false
  | .script _ => false
  | .rule _ => false
  | .call _ => false

/-- Whether the work opens a User Task. -/
def Work.isUser : Work → Bool
  | .user _ => true
  | Work.none => false
  | .manual => false
  | .receive _ => false
  | .service _ => false
  | .send _ => false
  | .script _ => false
  | .rule _ => false
  | .call _ => false

/-- The names a work's own result writes, beside its element's mappings: a User Task's form fields and a Script or
Business Rule Task's result variable. -/
def Work.results : Work → List String
  | .user task => task.formFields.map (·.1)
  | .script work => work.resultVariable.toList
  | .rule work => work.resultVariable.toList
  | Work.none => []
  | .manual => []
  | .receive _ => []
  | .service _ => []
  | .send _ => []
  | .call _ => []

/-- The Message a work record waits for, if it does. -/
def Work.receive? : Work → Option MessageTrigger
  | .receive work => some work.message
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

end Kernel
