module

public import Kernel.State.Raise

/-! # The occurrence journal

The facts each micro-step records about the occurrences it began and ended, each named by its public key
(`Kernel.State.Key`'s `OccurrenceKey`), the transaction-boundary marks an occurrence carries and the activation counter
that numbers a key's activation. Part of `Kernel.State`, which re-exports it.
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

/-- The `asyncBefore` and `asyncAfter` marks of the occurrence `key` that its closure crosses: a Multi-Instance
Activity's envelope marks its body, and its loop characteristics mark each instance (CIB-EXT-0027,
`BpmnParse#parseMultiInstanceLoopCharacteristics`). A mark a job stands for (PLAN:J design D) is none: an arrival by a
flow leaves the `asyncBefore` job in place of the begin, so the element begins only in the job's run, and a completion
that leaves by a flow leaves the `asyncAfter` jobs, so nothing past it runs in the closure; the job's run is a
transaction of its own. An element with no incoming flow begins without a job, and one with no outgoing flow leaves
none, so their marks stay. -/
def marks (program : Program) (key : OccurrenceKey) : Bool × Bool :=
  match program.element? key.element with
  | none => (false, false)
  | some element =>
    match element.envelope? with
    | none => (false, false)
    | some envelope =>
      match key.role, envelope.multiInstance with
      | .multiInstanceBody, _ => (envelope.asyncBefore, envelope.asyncAfter)
      -- CIB skips loop marks on a compensation handler (`BpmnParse.java:2416`); admission refuses a Multi-Instance
      -- handler (`compensation.handlerMultiInstance`).
      | .element, some loop => (loop.asyncBefore, loop.asyncAfter)
      | .element, none =>
        (envelope.asyncBefore && !(element.jobBefore && !element.incoming.isEmpty),
          envelope.asyncAfter && !(element.jobAfter && !element.outgoing.isEmpty))
      -- A job's anchor carries no asynchronous mark of its element.
      | .job, _ => (false, false)

end Kernel
