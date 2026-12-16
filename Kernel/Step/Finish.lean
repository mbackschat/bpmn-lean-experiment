module

public import Kernel.Step.Stale

/-! # Step: the finish of a Multi-Instance body and a compensation run's readiness

Which unit a Multi-Instance body's finish and a compensation run's readiness work run as (DC30). The instance whose
completion makes a body finish is the one the closure ran last among its siblings, so a finish run in that instance's
unit is keyed by the order the closure ran them in (probe P11). Under `BranchSchedule.orderInvariant` the finish
therefore runs under the body's finish root (`UnitKey.finishUnit?`) at the least ordinal whose root is neither queued
nor run (`freeOrdinal`): for a committed scope occurrence holding the body's instances, a root naming that scope
occurrence, the body's element and the ordinal; for one issued in the closure, a step below the unit that issued it
naming its issue index and the ordinal, whatever the element, so bodies in one such scope occurrence share one family of
roots, which the least free ordinal keeps apart between batches (`Laws.Step.freeOrdinal_free`). Within one batch only
one body finishes (`Kernel.Proofs.Compensation.FinishesOnce`, which `conclude_groupsFresh` reads), since one instance
completes per micro-step and a loop whose instances complete together under a completion condition is refused
(`admission-refusals-multi-instance.test.ts`). `Kernel.Step.conclude` queues the finish there, and `Kernel.Step.absorb`
never runs it in place. A compensation run's end, and the start of a handler that waits for two or more others, likewise
lands in whichever handler's completion the closure ran last (probe P17 W2, W3), so `Feature.Compensation.advance`
queues a join's start and `Feature.Compensation.handlerCompleted` the run's end as `Signal.compensationReady`, which
runs under the run's readiness root at the join's index or the run's end (`UnitKey.readyUnit?`). None matches a guarded
type.
-/

public section

namespace Kernel.Step

/-- The record of the Multi-Instance body a queued signal's work completes (`SignalWork.completion`), under
`BranchSchedule.orderInvariant`: the body's finish. Under `declarationDepthFirst` the finish stays in the completing
unit, where CIB leaves the body in the operation that ends its last instance
(`ParallelMultiInstanceActivityBehavior:84-96`). -/
def finishOf? (ctx : Ctx) (state : State) (work : SignalWork) : Option MultiInstanceRun :=
  match ctx.program.options.branchSchedule with
  | .declarationDepthFirst => none
  | .orderInvariant =>
    match work.completion, work.acts with
    | true, [body] => state.slots.multiInstanceMap[body]?.map (·.toRun body)
    | _, _ => none

/-- Whether the running micro-step is a join firing offered under `BranchSchedule.orderInvariant`, a unit whose key
ends in an offer (`UnitKey.offerUnit?`), whose completions all run as units of their own, a lone one included, so every
firing has one unit shape (DC22). Not `UnitKey.offerBase?`, which also maps a compensation readiness root to its
trigger's offers, where `State.offerRounds` counts them. Under `declarationDepthFirst` a re-offered Inclusive join keeps
its lone completion in place, as CIB continues the arriving execution. -/
def offerFiring (ctx : Ctx) (state : State) : Bool :=
  match ctx.program.options.branchSchedule with
  | .declarationDepthFirst => false
  | .orderInvariant =>
    match state.issuing.parent?, state.issuing.root with
    | some (_, .offer _ _), _ | none, .offer _ _ => true
    | _, _ => false

/-- The least ordinal whose group unit key `key` names is neither queued nor run in the closure, which is the number
of the group's units before, since a queued one leaves the queue only to run. A probe per earlier unit, never a scan of
the closure's transitions. -/
def freeOrdinal (state : State) (key : Nat → Option UnitKey) : Nat :=
  let taken (ordinal : Nat) := (key ordinal).any fun key =>
    state.queuedSignals.contains key || state.transitions.contains key
  let rec least : Nat → Nat → Nat
    | 0, ordinal => ordinal
    | fuel + 1, ordinal => if taken ordinal then least fuel (ordinal + 1) else ordinal
  least (state.queuedSignals.size + state.transitions.size) 0

/-- The ordinal of the next finish of the body of `element` whose instances `scope` holds (`UnitKey.finishUnit?`). -/
def finishOrdinal (state : State) (scope : ScopeOccurrenceId) (element : ElementId) : Nat :=
  freeOrdinal state (UnitKey.finishUnit? scope element)

/-- The key a queued signal runs under instead of its place among the running batch's ungrouped ones
(`State.queueBatch`): a body's finish its finish root (`finishOf?`), `none` for every other signal; a finish without one
is an invariant failure. It reads no unit, so the finish's key is the same whichever unit queued it. -/
def finishKey? (ctx : Ctx) (state : State) (work : SignalWork) : Except Failure (Option UnitKey) :=
  match finishOf? ctx state work with
  | none => .ok none
  | some run =>
    match UnitKey.finishUnit? run.scope run.element (finishOrdinal state run.scope run.element) with
    | some key => .ok (some key)
    | none => .error (.semanticFailure .invariant "finish-unit-unkeyed")

/-- The key a compensation run's readiness signal (`SignalWork.ready`) runs under: the run's readiness root at the work's
own ordinal in the run (`UnitKey.readyUnit?`, `CompensationRun.anchor?`), a join's index in the run's joins or, for the
run's end, their length, `none` for every other signal; a readiness without its run, or without a key, is an invariant
failure. The ordinal names what the work starts, never when the closure queued it, so the key reads neither a unit nor
the order of the handlers' completions (`compensation-readiness-schedules.test.ts`). -/
def readyKey? (state : State) (work : SignalWork) : Except Failure (Option UnitKey) :=
  match work.ready with
  | none => .ok none
  | some (scope, trigger, ordinal) =>
    match state.slots.compensation.runMap.get? { scope, trigger } with
    | none => .error (.semanticFailure .invariant "ready-run-missing")
    | some record =>
      match UnitKey.readyUnit? scope (record.toRun { scope, trigger }).anchor? ordinal with
      | some key => .ok (some key)
      | none => .error (.semanticFailure .invariant "ready-unit-unkeyed")

/-- The group root a queued signal runs under instead of its place among the running batch's ungrouped ones
(`State.queueBatch`): a body's finish (`finishKey?`) or a compensation run's readiness (`readyKey?`), `none` for every
other signal. -/
def groupKey? (ctx : Ctx) (state : State) (work : SignalWork) : Except Failure (Option UnitKey) := do
  match ← finishKey? ctx state work with
  | some key => .ok (some key)
  | none => readyKey? state work

/-- Whether the group roots `groups` of one batch are fresh: no two share a key and none is queued already, so
`State.queueBatch` overwrites no queued signal. A body finishes once per closure, since finishing it twice needs
instances completing together under a completion condition, which admission refuses
(`multiInstance.concurrentInstances`, `admission-refusals-multi-instance.test.ts`); a run readies each join once and
ends once. A break is an invariant failure, never an overwrite; the law that no batch breaks it is issue #196's L2. -/
def groupsFresh (state : State) : List (Option UnitKey) → Bool
  | [] => true
  | none :: rest => groupsFresh state rest
  | some key :: rest => !rest.contains (some key) && !state.queuedSignals.contains key && groupsFresh state rest

end Kernel.Step
