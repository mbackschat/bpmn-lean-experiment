module

public import Kernel.State.Journal
public import Kernel.State.Token

/-! # Kernel runtime state: the cross-feature signal protocol

`Signal`, the request a feature queues for another feature's mechanism, which `Kernel.Step` hands to the owning hook
before any token moves, and the values only it carries: the status an instance ends with (`InstanceStatus`), what a
completing occurrence writes as it leaves (`Outputs`) and how a write lands (`WriteRule`, `Writer`). `Kernel.State`
re-exports it and queues each signal (`State.signal`).
-/

public section

namespace Kernel

inductive InstanceStatus where
  | running
  | completed
  | cancelled
  | failed
  /-- The process ended abnormally without a failure: "the entire Process is abnormally terminated" (BPMN 2.0.2
  §13.5.6), or an interrupting Event Sub-Process no Error began ended it (§13.5.4, §13.2; CIB-INT-0007). -/
  | terminated

/-- How the instance ended, as its process's end listeners are marked: `none` while it runs, else whether it was
cancelled. -/
def InstanceStatus.endMark? : InstanceStatus → Option Bool
  | .running => none
  | .cancelled => some true
  | .completed | .failed | .terminated => some false

/-- Whether the instance still takes inputs: every other status is final. -/
def InstanceStatus.isRunning (status : InstanceStatus) : Bool := status.endMark?.isNone

/-- The status's published name. -/
def InstanceStatus.statusName : InstanceStatus → String
  | .running => "running"
  | .completed => "completed"
  | .cancelled => "cancelled"
  | .failed => "failed"
  | .terminated => "terminated"

/-- Where writes land (`Kernel.Feature.Data`). -/
inductive WriteRule where
  /-- The innermost scope that binds the name, else the instance root when its process declares the name; any other
  name follows `ProfileOptions.undeclaredWrite`. -/
  | outward
  /-- The writing scope's own variables, the rule of one Multi-Instance instance's output. -/
  | own

/-- How a write lands and who makes it. -/
structure Writer where
  rule : WriteRule
  source : WriteSource
  /-- The names among the writes that the transaction alone holds (`State.transients`). No site hands any on yet: an
  input's marks are rejected (`TransientMark`, R-41). -/
  transients : List String := []
  /-- Whether the writes are offered to Conditional items (`Hooks.written`). A worker's variables on a failure that keeps
  its task are journalled but never offered: CIB delays their variable events until an atomic operation that the
  failure's command never runs, and drops them with it (`PvmExecutionImpl.java:1981,1999-2012`, CIB-EXT-0066). -/
  offered : Bool := true

/-- Guarded type: `Kernel.Step.Outputs` owns matching on it (`Step.resolveOutputs`). What a completing occurrence writes as it
leaves: the `values` its feature resolved, a trigger's payload or a work's result, or the output parameters `Step`'s
completion pipeline evaluates when the completion runs, so that what the pipeline runs before them is read by them, as
CIB runs an element's end listeners and then destroys its scope, which runs the output parameters
(`PvmAtomicOperationTransitionNotifyListenerEnd.java:40-58`, `ExecutionEntity.java:523-524`; R-18): an Activity's
(`activity`), over its own frame with the values its work `installed` through it and the `values` it submits, and an
idle Scope's (`scope`), none for a Scope an interrupting Event Sub-Process ended (BPMN 2.0.2 §13.3.2). -/
inductive Outputs where
  | values (writes : List (String × Value))
  | activity (unconsumed : LocalValues) (installed values : List (String × Value))
  | scope (scope : ScopeOccurrenceId)

/-- Guarded type: `Kernel.Step` owns matching on it. The cross-feature protocol: a feature that needs another
feature's mechanism enqueues a signal, and `Step` hands it to the owning hook before any token moves. -/
inductive Signal where
  | raise (event : Raised) (origin : Origin)
  /-- Begin a flow-node occurrence without a token. -/
  | begin (request : BeginRequest)
  /-- The occurrence is done: `Step`'s one completion pipeline runs. -/
  | complete (occurrence : OccurrenceId) (leave : Leave) (outputs : Outputs) (rule : WriteRule)
  /-- Write without ending an occurrence: outputs passed by a non-interrupting Escalation, an external variable
  command (`EscalationHandler:60`, PC-SCOPE-06). -/
  | write (scope : ScopeOccurrenceId) (writes : List (String × Value)) (writer : Writer)
  /-- Delete variables, as seen from `scope`. -/
  | remove (scope : ScopeOccurrenceId) (names : List String) (source : WriteSource)
  /-- Begin and complete a fresh occurrence of `element` at once: a boundary caught without a reservation, one firing
  of a subscription that stays open. `offers` are the writes a raise left unoffered (`Origin.offers`), and an interrupting
  boundary's catch its own micro-step's (`State.carryUnoffered`), which the caught boundary's begin offers before it
  completes, and none for every other occurrence. -/
  | occur (element : ElementId) (scope : ScopeOccurrenceId) (leave : Leave) (writes : List (String × Value))
      (rule : WriteRule) (offers : List WriteEvent)
  /-- Cancel the occurrence wherever it stands. -/
  | cancel (occurrence : OccurrenceId)
  /-- Fire the open item, before anything queued behind this signal: a Signal's receivers run before its thrower leaves
  (`ThrowSignalEventActivityBehavior#execute`). -/
  | fire (item : ItemKey) (fired : Fired)
  /-- End the process instance with `status`, recording `failure`. -/
  | endInstance (status : InstanceStatus) (failure : Option InstanceFailure)
  /-- Run the compensation handlers retained in `scope` for `trigger`, those of `activity` when one is named; once all
  have completed, cancel the occurrence `leave` if any and go on as `resume` says. -/
  | compensate (scope : ScopeOccurrenceId) (activity : Option ElementId) (trigger : OccurrenceName) (leave : Option OccurrenceId)
      (resume : Option Resume)
  /-- Readiness work of the run `trigger` started in `scope`, under `BranchSchedule.orderInvariant` (DC30): the start of
  the handler that waits for two or more others at `ordinal` in the run's joins (`CompensationRun.joins`), or at the
  joins' length the run's end, each a unit of its own. -/
  | compensationReady (scope : ScopeOccurrenceId) (trigger : OccurrenceName) (ordinal : Nat)
  /-- The scope occurrence `scope` is interrupted by its Event Sub-Process `element`, whose firing withdrew it and stood its
  `asyncBefore` as a job (R-06): clear all but the jobs `element` still stands there, behind the work queued before the
  firing (#151, `Kernel.Step.interruptBehind`). -/
  | interrupt (scope : ScopeOccurrenceId) (element : ElementId)
  /-- Re-evaluate the InputSet of the held occurrence `occurrence`, which a write may have made available
  (`Kernel.Step.Release`). -/
  | release (occurrence : OccurrenceId)

end Kernel
