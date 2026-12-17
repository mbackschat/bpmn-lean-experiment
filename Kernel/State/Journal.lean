module

public import Kernel.State.Raise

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

/-- Who wrote a variable, as CIB's history names it (`DefaultHistoryEventProducer.java:416-421`): a flow-node occurrence; a
listener at the take of a sequence flow, which has none; the process instance, for the values it begins with; or a
host's command. -/
inductive WriteSource where
  | occurrence (key : OccurrenceKey)
  | take (flow : FlowId) (scope : ScopeOccurrenceId)
  | instance (name : InstanceName)
  | command

/-- One micro-step's occurrence facts. `ready` names the occurrences the micro-step leaves in BPMN's Ready state
([BPMN 2.0.2 §13.3.2](../../docs/reference/bpmn-2.0.2/README.md), Fig. 13.2): begun, their InputSet unavailable
(§10.4.2); `State.hold` is its only writer. `activated` names the held occurrences the micro-step moves from Ready to Active,
their InputSet available at their release; `Step.recordActivation` is its only writer. -/
structure Transition where
  cause : Cause
  element : Option ElementId
  owner : ScopeOccurrenceId
  started : List StartedFact := []
  ended : List (OccurrenceKey × Terminal) := []
  ready : List OccurrenceKey := []
  activated : List OccurrenceKey := []
  instances : List InstanceFact := []

end Kernel
