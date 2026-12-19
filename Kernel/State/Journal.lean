module

public import Kernel.State.Raise
public import Kernel.State.Wait

/-! # The occurrence journal

The facts each micro-step records about the occurrences it began and ended, each named by its public key
(`Kernel.State.Key`'s `OccurrenceKey`) and the activation counter that numbers a key's activation. Part of
`Kernel.State`, which re-exports it.
-/

public section

namespace Kernel

inductive Terminal where
  | completed
  | cancelled
  deriving DecidableEq

/-- What caused a micro-step. -/
inductive Cause where
  | input (tag : InputTag)
  | signal (name : String)
  | arrive (flow : FlowId)
  | idle (scope : ScopeOccurrenceId)

/-- An occurrence began: its key, its parent's key and its element's source type, which semantic publication shows.
`parent` is the occurrence that owns the nearest enclosing scope occurrence (a Sub-Process, a Multi-Instance body, an
Activity), `none` at its process instance's root; it is written at begin, while that scope occurrence stands, because
the commit may remove the scope occurrence and a scope occurrence's key does not name its owner's activation. -/
structure StartedFact where
  occurrence : OccurrenceKey
  parent : Option OccurrenceKey
  sourceType : String

/-- A process instance began, the record a host publishes for it: its name, its definition, its business key and the
Call occurrence that called it. The root instance's record (`State.initial`) names no definition, as `InstanceData`
does not, since the root runs the program's own process, and no caller; a called instance's names the definition its
Call bound and its Call (`State.enterCalled`). A journal fact rather than committed state, because a called instance can
begin and end inside one closure. -/
structure InstanceFact where
  processInstanceId : InstanceName
  definition : Option DefinitionRef
  businessKey : Option String
  caller : Option OccurrenceKey

/-- Guarded type: `WriteSource.map` and the run's writer alone match on it. Who wrote a variable, as CIB's history names
it (`DefaultHistoryEventProducer.java:416-421`): a flow-node occurrence; a listener at the take of a sequence flow, which
has none; the process instance, for the values it begins with; or a host's command. -/
inductive WriteSource where
  | occurrence (key : OccurrenceKey)
  | take (flow : FlowId) (scope : ScopeOccurrenceId)
  | instance (name : InstanceName)
  | command

/-- `source` with each key, scope occurrence and instance name in it mapped: what a renaming or a publication does. -/
def WriteSource.map (key : OccurrenceKey → OccurrenceKey) (scope : ScopeOccurrenceId → ScopeOccurrenceId)
    (name : InstanceName → InstanceName) : WriteSource → WriteSource
  | .occurrence writer => .occurrence (key writer)
  | .take flow at_ => .take flow (scope at_)
  | .instance started => .instance (name started)
  | .command => .command

/-- Guarded type: `ScopeName.map`, the publication and the run's writer alone match on it. A variable scope by
published identities only (`State.scopeName?`), so a write names its scope after the scope occurrence is gone: the
process instance; the occurrence that owns the scope; the Multi-Instance instance of the body `body` with the
zero-based index `index`, which a write can name before the instance's occurrence begins; or the compensation context
that restored the snapshot of `subject`. -/
inductive ScopeName where
  | instance (name : InstanceName)
  | occurrence (key : OccurrenceKey)
  | item (body : OccurrenceKey) (index : Nat)
  | context (subject : OccurrenceKey)

/-- `scope` with each key and instance name in it mapped, as `WriteSource.map`. -/
def ScopeName.map (key : OccurrenceKey → OccurrenceKey) (name : InstanceName → InstanceName) : ScopeName → ScopeName
  | .instance started => .instance (name started)
  | .occurrence owner => .occurrence (key owner)
  | .item body index => .item (key body) index
  | .context subject => .context (key subject)

/-- One variable write: a set with its value, a same-value set included, or a removal, `value` none. CIB records both
(`AbstractVariableScope.java:374-375`, `ExecutionEntity.java:1688-1698`) and nothing for the variables a scope's end
drops (`ExecutionEntity.java:564-572`), so no fact here says a scope ended. -/
structure WriteFact where
  scope : ScopeName
  name : String
  kind : VariableEvent
  value : Option Value
  source : WriteSource

/-- `fact` with its scope and source mapped (`ScopeName.map`, `WriteSource.map`). -/
def WriteFact.map (key : OccurrenceKey → OccurrenceKey) (scope : ScopeOccurrenceId → ScopeOccurrenceId)
    (name : InstanceName → InstanceName) (fact : WriteFact) : WriteFact :=
  { fact with scope := fact.scope.map key name, source := fact.source.map key scope name }

/-- A firing whose work an interruption of the same evaluation removed before it began (`OvertakenFiring.dropped`): the
subscription's event occurred and was consumed, its continuation was cancelled. `occurrence` is the subscription's, which
its open wait published and no started fact follows, and `interruptedBy` the interrupting firing's. -/
structure DroppedFact where
  occurrence : OccurrenceKey
  interruptedBy : OccurrenceKey

/-- `fact` with both occurrences mapped. -/
def DroppedFact.map (key : OccurrenceKey → OccurrenceKey) (fact : DroppedFact) : DroppedFact :=
  { occurrence := key fact.occurrence, interruptedBy := key fact.interruptedBy }

/-- An open item a micro-step added, as it opened: `occurrence` is the one it waits for or whose reservation it holds, and
`kind` its detail. Of a wait that opens and closes in one closure nothing else tells, since no committed state holds it;
CIB writes a task, job-log or incident row for it all the same (`DefaultHistoryEventProducer.java:1042-1166`). Its end is
the occurrence's ended fact, or the started fact of a subscription that fired. -/
structure OpenedFact where
  occurrence : OccurrenceKey
  kind : OpenKind

/-- `fact` with its occurrence mapped. -/
def OpenedFact.map (key : OccurrenceKey → OccurrenceKey) (fact : OpenedFact) : OpenedFact :=
  { fact with occurrence := key fact.occurrence }

/-- A rule a decision table's hit policy selected: its `id` as the definition carries it, and its output entries, each
converted by its output's `typeRef`, in output-clause order (CIB's `HistoricDecisionOutputInstance` per entry,
`DefaultDmnHistoryEventProducer.java:277-305`, whose `ruleOrder` is the rule's place in `matched`). -/
structure MatchedRule where
  ruleId : String
  outputs : List Value

/-- What one evaluation of the decision `decision` read and selected, before any result mapping: each input clause's
converted value in clause order, and the rules the hit policy selected, in rule order: CIB applies the hit policy before
its history listener reads them (`DecisionTableEvaluationHandler.java:84-92`). Clauses are named by position, since the
definition names them. `collectResult` is a COLLECT aggregation's value, `none` while admission refuses an aggregation
(`decision.hitPolicy`). -/
structure DecisionEvaluation where
  decision : String
  inputs : List Value
  matched : List MatchedRule
  collectResult : Option Value := none

/-- A decision the occurrence `occurrence` evaluated, CIB's `HistoricDecisionInstance` of its activity instance, and the
evaluations of the decisions it requires, empty while admission refuses a requirement (`decision.requirements`). An
evaluation that fails rolls back with its command and leaves none, as CIB's history does. -/
structure DecisionFact where
  occurrence : OccurrenceKey
  evaluation : DecisionEvaluation
  required : List DecisionEvaluation := []

/-- `fact` with its occurrence mapped. -/
def DecisionFact.map (key : OccurrenceKey → OccurrenceKey) (fact : DecisionFact) : DecisionFact :=
  { fact with occurrence := key fact.occurrence }

/-- One micro-step's occurrence facts. `ready` names the occurrences the micro-step leaves in BPMN's Ready state
([BPMN 2.0.2 §13.3.2](../../docs/reference/bpmn-2.0.2/README.md), Fig. 13.2): begun, their InputSet unavailable
(§10.4.2); `State.hold` is its only writer. `activated` names the held occurrences the micro-step moves from Ready to Active,
their InputSet available at their release; `Step.recordActivation` is its only writer. `writes` are the micro-step's
variable writes in order, the ones a scope's entry makes included (`State.recordWrites`). `dropped` are the firings the
micro-step consumed without their work, `opened` the open items it added (`State.putItem`), and `decisions` the decisions it
evaluated (`State.recordDecision`). -/
structure Transition where
  cause : Cause
  element : Option ElementId
  owner : ScopeOccurrenceId
  started : List StartedFact := []
  ended : List (OccurrenceKey × Terminal) := []
  ready : List OccurrenceKey := []
  activated : List OccurrenceKey := []
  instances : List InstanceFact := []
  writes : List WriteFact := []
  dropped : List DroppedFact := []
  opened : List OpenedFact := []
  decisions : List DecisionFact := []

end Kernel
