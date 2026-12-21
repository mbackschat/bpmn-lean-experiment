module

public import Kernel.Proofs.Concurrency.EqualThrow
public import Kernel.Laws.Compensation
public import Kernel.Laws.Registry
import all Kernel.State
import all Kernel.Hooks
import all Kernel.Step
import all Kernel.Step.Finish
import all Kernel.Step.Stale
import all Kernel.Feature.Compensation

/-! # Spike (K5b StateSquare calibration): the readiness unit that begins a join's handler, as its stages

Gate 3's `y`: the signal unit of `Signal.compensationReady scope trigger ordinal` at an ordinal one of the run's joins
holds, where the join's handler is an Activity that stands no job. The whole unit on the registered hooks equals its
closed form `readyRun`: the unit's opening, `enterScope` of the context, `retain` of the record's children there, the
handler's begin queued, the snapshot's journal facts, the run stored with the join moved to running, and `conclude`
as `batchEnded`. This is the first half of the unit's `LocalShared` (`SharedSquare.lean`); the cell analysis is not
here. -/

@[expose] public section

namespace K5bStateSquare.ReadyUnit

open Kernel Kernel.Step Kernel.Laws.State Kernel.Proofs.Concurrency.Equal

/-- The join's handler begin `beginHandler` queues in the context `context`. -/
def handlerBegin (ctx : Ctx) (handler : ElementId) (scope context : ScopeOccurrenceId) (s : State) : Signal :=
  .begin { element := handler, scope := context, continuation := .compensation (s.publishedIn ctx.program scope) }

/-- The unit's body, as stages, from the opened state `e`. -/
def readyBody (ctx : Ctx) (scope : ScopeOccurrenceId) (owner : CompensationRun) (c : Issue) (record : Compensable)
    (handler : ElementId) (e : State) : State :=
  let (e1, context) := e.enterScope handler scope record.snapshot.toList none
  let e2 := e1.retain [] (Feature.Compensation.begunChildren record context)
  let e3 := e2.signal (handlerBegin ctx handler scope context e2)
  let e4 := e3.recordSnapshot record.occurrence record.snapshot
  e4.storeRun { owner with
    pending := owner.pending.erase c, running := owner.running.insert context record, readied := owner.readied.erase c }

/-- The whole unit. -/
def readyRun (ctx : Ctx) (u : UnitKey) (sig : Signal) (scope : ScopeOccurrenceId) (owner : CompensationRun) (c : Issue)
    (record : Compensable) (handler : ElementId) (s : State) : State :=
  { batchEnded u (.signal (signalName sig)) none State.root
      (readyBody ctx scope owner c record handler
        { s with queuedSignals := s.queuedSignals.erase u, issuing := u, issueNext := 0 }) with reporting := [] }

/-- What the run lookup, the join and its handler are at the unit's start: the join `c` at `ordinal` is pending,
readied and unblocked, and its handler an Activity that stands no job. -/
structure Joined (ctx : Ctx) (scope : ScopeOccurrenceId) (trigger : OccurrenceName) (ordinal : Nat) (s : State)
    (owner : CompensationRun) (c : Issue) (record : Compensable) (handler : ElementId) : Prop where
  found : (s.slots.compensation.runMap[({ scope, trigger } : RunKey)]?).map (·.toRun { scope, trigger }) = some owner
  joined : owner.joins.foldl (fun found completion at_ => if at_ == ordinal then some completion else found) none = some c
  pending : owner.pending[c]? = some record
  readied : owner.readied.contains c = true
  unblocked : (owner.pending.values ++ owner.running.values).any (Feature.Compensation.precedes ctx record ·) = false
  handled : record.handler = some handler
  activity : ∃ element, ctx.program.element? handler = some element ∧ (element.activity?.isSome ∨ element.scope?.isSome)
  unstood : ctx.program.standsHandler handler = false

theorem readyBody_ok {ctx : Ctx} {scope : ScopeOccurrenceId} {trigger : OccurrenceName} {ordinal : Nat} {e : State}
    {owner : CompensationRun} {c : Issue} {record : Compensable} {handler : ElementId}
    (joined : Joined ctx scope trigger ordinal e owner c record handler) :
    Feature.Compensation.ready ctx scope trigger ordinal e = .ok (readyBody ctx scope owner c record handler e) := by
  obtain ⟨found, at_, pending, readied, unblocked, handled, ⟨element, elem, activity⟩, unstood⟩ := joined
  have bound : ∃ n, Feature.Compensation.runBound ctx scope = n + 1 := ⟨_, rfl⟩
  obtain ⟨n, bound⟩ := bound
  unfold Feature.Compensation.ready
  rw [found]
  simp only [at_, pending, readied, unblocked, Bool.not_true, Bool.false_eq_true, ite_false, bound]
  unfold Feature.Compensation.beginHandler
  have notNone : ¬(element.activity?.isNone = true ∧ element.scope?.isNone = true) := by
    rintro ⟨h1, h2⟩
    rcases activity with a | a
    · rw [Option.isNone_iff_eq_none] at h1; rw [h1] at a; cases a
    · rw [Option.isNone_iff_eq_none] at h2; rw [h2] at a; cases a
  simp only [handled, elem, bind, Except.bind]
  rw [if_neg (by simpa [Bool.and_eq_true] using notNone)]
  simp only [Feature.Compensation.handlerPriority, unstood, Bool.false_eq_true, ite_false]
  rfl

/-- What `readyBody` keeps of the running parts: it appends the handler's begin to the batch and leaves the writes and
the cancellations alone. -/
theorem readyBody_parts (ctx : Ctx) (scope : ScopeOccurrenceId) (owner : CompensationRun) (c : Issue) (record : Compensable)
    (handler : ElementId) (e : State) :
    ∃ sig, (readyBody ctx scope owner c record handler e).batchSignals = e.batchSignals ++ [sig] ∧
      (∃ request, sig = .begin request) ∧
      (readyBody ctx scope owner c record handler e).writes = e.writes ∧
      (readyBody ctx scope owner c record handler e).draft.cancelled = e.draft.cancelled := by
  let entered := e.enterScope handler scope record.snapshot.toList none
  let kept := entered.1.retain [] (Feature.Compensation.begunChildren record entered.2)
  refine ⟨handlerBegin ctx handler scope entered.2 kept, ?_, ⟨_, rfl⟩, ?_, ?_⟩ <;>
    simp [readyBody, kept, entered, storeRun_eq, recordWrites_eq, signal_eq, retain_eq, enterScope_eq]

/-- **The readiness unit that begins a join's handler is its stages**, on the registered hooks, from a state at rest. -/
theorem unitRun_ready {ctx : Ctx} {s : State} (at_ : Rested ctx.program s) (unmarked : Unmarked ctx.program)
    (unoffered : Unoffered Registry.hooks ctx) (silent : Unlistened ctx) {u : UnitKey} (unseeded : u ≠ .ofRoot .seed)
    (fresh : s.transitions.contains u = false) {scope : ScopeOccurrenceId} {trigger : OccurrenceName} {ordinal : Nat}
    {owner : CompensationRun} {c : Issue} {record : Compensable} {handler : ElementId} (stands : s.stands scope = true)
    (joined : Joined ctx scope trigger ordinal s owner c record handler) (batch : UnitKey) :
    unitRun Registry.hooks ctx (.signal u (.compensationReady scope trigger ordinal) batch) s =
      .ok (readyRun ctx u (.compensationReady scope trigger ordinal) scope owner c record handler s) := by
  have run := at_.running
  simp only [runningOf, Prod.mk.injEq] at run
  obtain ⟨_, _, _, signals, _, unwritten, draft⟩ := run
  generalize entered : ({ s with queuedSignals := s.queuedSignals.erase u, issuing := u, issueNext := 0 } : State) = e
  have joined' : Joined ctx scope trigger ordinal e owner c record handler := by
    subst entered
    exact ⟨joined.found, joined.joined, joined.pending, joined.readied, joined.unblocked, joined.handled, joined.activity,
      joined.unstood⟩
  have stands' : e.stands scope = true := by subst entered; exact stands
  have body : dispatchSignal Registry.hooks ctx (.compensationReady scope trigger ordinal) e =
      .ok (readyBody ctx scope owner c record handler e) := by
    unfold dispatchSignal
    rw [Laws.Step.perform_run (by simp [stale, signalWork]) (by simp [gone, signalWork, stands'])]
    simp only [signalWork, Laws.Registry.hooks_compensationReady, readyBody_ok joined', Except.mapError]
  obtain ⟨sig, batched, ⟨request, begins⟩, writes, cancelled⟩ := readyBody_parts ctx scope owner c record handler e
  have eSignals : e.batchSignals = [] := by subst entered; exact signals
  have eWrites : e.writes = [] := by subst entered; exact unwritten
  have eDraft : e.draft = {} := by subst entered; exact draft
  have absorbed : absorb Registry.hooks ctx 0 (readyBody ctx scope owner c record handler e) =
      .ok (readyBody ctx scope owner c record handler e) := by
    unfold absorb
    rw [batched, eSignals, begins]
    simp [signalWork]
  have empty : s.batchSignals.length = 0 := by simp [signals]
  have seed : (u == UnitKey.ofRoot .seed) = false := by simpa using unseeded
  have concluded := conclude_batched (unit := u) (cause := .signal (signalName (.compensationReady scope trigger ordinal)))
    (element := none) (owner := State.root) unoffered silent (s := readyBody ctx scope owner c record handler e)
    (by rw [writes, eWrites]) (by rw [cancelled, eDraft])
    (by
      rw [batched, eSignals, begins]
      intro signal inside
      simp only [List.nil_append, List.mem_singleton] at inside
      subst inside
      cases h : ctx.program.options.branchSchedule <;>
        simp [h, groupKey?, finishKey?, finishOf?, readyKey?, signalWork, bind, Except.bind])
    (writeAheadOfEnd_unchanging (by
      rw [batched, eSignals, begins]
      intro work inside
      simp only [List.nil_append, List.map_cons, List.map_nil, List.mem_singleton] at inside
      subst inside
      rfl))
  unfold unitRun runEnabled microStep readyRun
  simp only [fresh, seed, Bool.or_self, Bool.false_eq_true, ite_false, bind, Except.bind, pure, Except.pure,
    Laws.Step.deferred_unmarked unmarked, empty]
  rw [entered, body]
  dsimp only
  rw [absorbed]
  dsimp only
  rw [concluded]
  rfl

end K5bStateSquare.ReadyUnit

#print axioms K5bStateSquare.ReadyUnit.unitRun_ready
