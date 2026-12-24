module

public import Offered
public import EqualEffect
public import Kernel.Laws.Registry
import all Kernel.State
import all Kernel.Hooks
import all Kernel.Feature.Starts
import all Kernel.Feature.Flow
import all Kernel.Feature.Scopes

/-! Scratch (K5b Q3, second half): the hooks that only queue work.

A hook of this class computes a list of signals, or its failure, from a few cells and queues them into the running micro-step
(`Queues`). One lemma gives its footprint, in success and in failure (`Queues.runs_at`); an effect that places work where the
hook runs tells of it (`queued_told`) and lies within every account (`placing_sound`), since it opens, uses, ends, reads and
writes no name. -/

@[expose] public section

namespace K5bQueues

open Kernel Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bQ3.Offer
open Kernel.Laws.Flow (WorkUnit)

/-- The state with `signals` queued, in their order. -/
def queue (signals : List Signal) (s : State) : State := signals.foldl State.signal s

theorem queue_agree {c : Cell} (other : c ≠ .running) : ∀ (signals : List Signal) (s : State), c.Agree s (queue signals s)
  | [], s => Cell.Agree.refl c s
  | signal :: rest, s => (signal_agree c s signal other).trans (queue_agree other rest (s.signal signal))

theorem queue_running : ∀ (signals : List Signal) {s s' : State}, Cell.running.Agree s s' → Cell.running.Agree (queue signals s) (queue signals s')
  | [], _, _, run => run
  | _ :: rest, _, _, run => queue_running rest (signal_running run)

/-- `f` queues the signals it computes from the cells `R`, or fails as they say, and does nothing else. -/
structure Queues (f : State → Outcome) (R : Cell → Prop) (signals : State → Except Failure (List Signal)) : Prop where
  runs : ∀ s, f s = (signals s).map (queue · s)
  seen : ∀ s s', (∀ c, R c → c.Agree s s') → signals s' = signals s

/-- What such a hook reads and writes: the running micro-step's own part, and it reads `R`. -/
def queueCells (R : Cell → Prop) : Kernel.Proofs.Concurrency.Equal.Footprint := ⟨fun c => c = .running ∨ R c, fun c => c = .running⟩

/-- **The footprint of the whole class**, in success and in failure, from any state. -/
theorem Queues.runs_at {f : State → Outcome} {R : Cell → Prop} {signals : State → Except Failure (List Signal)} (queues : Queues f R signals)
    (Holds : State → Prop) (s : State) : Runs Holds (lift f) (queueCells R) s := by
  refine ⟨fun s' _ agree t a ran => ?_, fun s' _ agree e ran => ?_⟩
  · have same := queues.seen s s' fun c reads => agree c (.inr reads)
    rw [lift_ok, queues.runs] at ran
    cases found : signals s with
    | error e => rw [found] at ran; cases ran
    | ok made =>
      rw [found] at ran
      cases ran
      refine ⟨queue made s', by rw [lift_ok, queues.runs, same, found]; rfl, fun c => ⟨fun written _ => ?_, fun other => ⟨queue_agree other made s, queue_agree other made s'⟩⟩⟩
      cases (show c = .running from written)
      exact queue_running made (agree _ (.inl rfl))
  · have same := queues.seen s s' fun c reads => agree c (.inr reads)
    refine ⟨e, ?_⟩
    unfold lift at ran ⊢
    rw [queues.runs] at ran ⊢
    rw [same]
    cases found : signals s with
    | error e' => rw [found] at ran; exact ran
    | ok made => rw [found] at ran; cases ran

/-- An effect that places work at `at_` and does nothing else. -/
def placing (at_ : Place → Prop) : Effect where
  opens _ := False
  uses _ := False
  ends _ := False
  reads _ := False
  writes _ := False
  removes _ := False
  places := at_

/-- Such an effect lies within every account. -/
theorem placing_sound (program : Program) (bounded : Laws.Flow.Region → (Place → Prop) → Prop) (account : Laws.Flow.Account) (at_ : Place → Prop) :
    Sound program bounded account (placing at_) where
  reads _ read := read.elim
  writes _ written := written.elim
  opens _ opened := opened.elim
  uses _ used := used.elim
  ends _ ended := ended.elim
  withdraws _ removed := removed.elim

/-- What a hook of the class touches is its unit's own, and what else it reads is told where the unit places its work. -/
theorem queued_told {names : ElementId → String → Prop} {program : Program} {unit : UnitKey} {s : State} {effect : Effect} {R : Cell → Prop}
    (reads : ∀ c, R c → Read names program unit s effect c) : Told names program unit s effect (queueCells R) :=
  ⟨fun c written => .own (by cases (show c = .running from written); exact .running),
    fun c read => read.elim (fun same => .own (same ▸ .running)) (reads c)⟩

/-- **What Q3 asks of one hook of the class**, as `K5bWaking.written_held` states it: its footprint, an effect that tells of it,
and that every account covers the effect. -/
theorem Queues.held {f : State → Outcome} {R : Cell → Prop} {signals : State → Except Failure (List Signal)} (queues : Queues f R signals)
    {names : ElementId → String → Prop} {program : Program} {s : State} {at_ : Place → Prop}
    (reads : ∀ c, R c → ∀ unit, Read names program unit s (placing at_) c) (Holds : State → Prop) :
    Runs Holds (lift f) (queueCells R) s ∧ (∀ unit, Told names program unit s (placing at_) (queueCells R)) ∧
      ∀ bounded (unit : WorkUnit), Sound program bounded (unit.account program) (placing at_) :=
  ⟨queues.runs_at Holds s, fun unit => queued_told fun c read => reads c read unit, fun bounded unit => placing_sound program bounded (unit.account program) at_⟩

/-! ## The registered hooks of the class -/

def Nothing : Cell → Prop := fun _ => False

theorem arriveStart_queues (ctx : Ctx) (header : Header) (payload : StartPayload) (occurrence : Occurrence) :
    Queues (Registry.hooks.arriveStart ctx header payload occurrence) Nothing fun _ => .ok [.complete occurrence.id .outgoing (.values []) .outward] := by
  rw [Laws.Registry.hooks_arriveStart]
  exact ⟨fun _ => rfl, fun _ _ _ => rfl⟩

theorem arriveLink_queues (ctx : Ctx) (header : Header) (payload : EventPayload) (occurrence : Occurrence) :
    Queues (Registry.hooks.arriveLink ctx header payload occurrence) Nothing fun _ =>
      match payload.linkThrow? with
      | some name =>
        match Feature.Flow.linkCatches ctx.program header name with
        | [(_, target)] => .ok [.complete occurrence.id (.flows target.outgoing) (.values []) .outward]
        | [] => .error (.semanticFailure .invariant "link-without-catch")
        | _ :: _ :: _ => .error (.semanticFailure .invariant "link-ambiguous-catch")
      | none => .ok [.complete occurrence.id .outgoing (.values []) .outward] := by
  rw [Laws.Registry.hooks_arriveLink]
  refine ⟨fun s => ?_, fun _ _ _ => rfl⟩
  unfold Feature.Flow.arriveLink
  cases payload.linkThrow? with
  | none => rfl
  | some name =>
    dsimp only
    cases Feature.Flow.linkCatches ctx.program header name with
    | nil => rfl
    | cons first rest => cases rest <;> rfl

/-- An idle Scope's end reads whether its interior was interrupted and the Error its handler handled. -/
def EndReads (scope : ScopeOccurrenceId) (c : Cell) : Prop := c = .interrupted scope ∨ c = .handledError

theorem completeScope_queues (ctx : Ctx) (header : Header) (payload : ScopePayload) (scope : ScopeOccurrence) (owner : Occurrence) :
    Queues (Registry.hooks.completeScope ctx header payload scope owner) (EndReads scope.id) fun s =>
      .ok (.complete owner.id (Feature.Scopes.leaveOf owner (s.interrupted.contains scope.id)) (.scope scope.id) .outward ::
        if (ctx.eventStart payload).any (·.2) && ctx.interruptionEndsInstance owner.scope then
          [match s.handledError with
            | some failure => .endInstance .failed (some failure)
            | none => .endInstance .terminated none]
        else []) := by
  rw [Laws.Registry.hooks_completeScope]
  refine ⟨fun s => ?_, fun s s' agree => ?_⟩
  · unfold Feature.Scopes.completeScope
    dsimp only
    split <;> rfl
  · have one := agree _ (.inl rfl)
    have two := agree _ (.inr rfl)
    simp only [Cell.Agree] at one two
    simp only [Std.ExtTreeMap.contains_eq_isSome_getElem?, one, two]

/-- The effect of an idle check that ends the scope occurrence the occurrence `id` owns: it goes on with that occurrence and places its work there. -/
def idlingEffect (id : OccurrenceId) (element : ElementId) : Effect := { placing (· = ⟨id.scope, element⟩) with acts := (· = id) }

/-- It does nothing an account charges. -/
theorem idling_sound (program : Program) (bounded : Laws.Flow.Region → (Place → Prop) → Prop) (account : Laws.Flow.Account) (id : OccurrenceId) (element : ElementId) :
    Sound program bounded account (idlingEffect id element) :=
  ⟨fun _ no => no.elim, fun _ no => no.elim, fun _ no => no.elim, fun _ no => no.elim, fun _ no => no.elim, fun _ no => no.elim⟩

/-- **What Q3 asks of an idle Scope's completion**, run by the idle check: its work goes on at the Scope, in the scope occurrence
around the one that ends. -/
theorem completeScope_held (ctx : Ctx) (header : Header) (payload : ScopePayload) (scope : ScopeOccurrence) (owner : Occurrence) {s : State}
    {names : ElementId → String → Prop} (stands : ∃ record, s.occurrenceMap[owner.id]? = some record) (outer : owner.id.scope ∈ s.scopeMap)
    (owned : ∃ entry, s.scopeMap[scope.id]? = some entry ∧ entry.occurrence = some owner.id) (Holds : State → Prop) :
    Runs Holds (lift (Registry.hooks.completeScope ctx header payload scope owner)) (queueCells (EndReads scope.id)) s ∧
      (∀ unit, ByIdle unit → Told names ctx.program unit s (idlingEffect owner.id header.id) (queueCells (EndReads scope.id))) ∧
      ∀ bounded (unit : WorkUnit), Sound ctx.program bounded (unit.account ctx.program) (idlingEffect owner.id header.id) := by
  refine ⟨(completeScope_queues ctx header payload scope owner).runs_at Holds s, fun unit idle => queued_told fun c reads => ?_,
    fun _ _ => idling_sound _ _ _ _ _⟩
  rcases reads with rfl | rfl
  · exact .leaving ⟨rfl, stands, ⟨_, rfl, rfl⟩, owned⟩ idle .interrupted
  · exact .handledError (place := ⟨owner.id.scope, header.id⟩) rfl outer

/-- A begun Sub-Process queues its inner starts, which the text alone names. -/
theorem behaveSubProcess_queues (ctx : Ctx) (header : Header) (payload : ScopePayload) (entry : ScopeEntry) (scope : ScopeOccurrenceId) :
    Queues (Registry.hooks.behaveSubProcess ctx header payload entry scope) Nothing fun _ =>
      match Feature.Scopes.innerStart? ctx header.id payload with
      | some start => .ok [.begin { element := start, scope, reserved := entry.inner }]
      | none =>
        match Feature.Scopes.implicitStart ctx header.id with
        | .error e => .error e
        | .ok [] => .error (.semanticFailure .invariant "scope-without-start-event")
        | .ok (first :: rest) => .ok ((first :: rest).map fun element => .begin { element, scope }) := by
  rw [Laws.Registry.hooks_behaveSubProcess]
  refine ⟨fun s => ?_, fun _ _ _ => rfl⟩
  unfold Feature.Scopes.behaveSubProcess
  cases Feature.Scopes.innerStart? ctx header.id payload with
  | some start => rfl
  | none =>
    dsimp only
    cases Feature.Scopes.implicitStart ctx header.id with
    | error e => rfl
    | ok begun =>
      cases begun with
      | nil => rfl
      | cons first rest => simp only [bind, Except.bind, Except.map, queue, List.foldl_map]

end K5bQueues

#print axioms K5bQueues.completeScope_held
#print axioms K5bQueues.behaveSubProcess_queues
#print axioms Kernel.Proofs.Concurrency.Equal.told_apart
