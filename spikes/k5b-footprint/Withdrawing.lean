module

public import Removing
public import Swaps
public import Moves
public import Meeting
public import Closes
public import Paths
public import Mingling
public import Passers
public import Homing
import all Homing
import all Mingling
import all Passers
import all Neighbours
import all Mixing
import all EqualLeave
import all EqualEffect
import all Tended
import all Broods
import all Meeting
import all Paths
import all Closes
import all Queued
import all Lanes
import all Allots
import all Passages
import all Throughs
import all Crossing
import all Exits
import all Closers
import all Born
import all Lines
import all Kinds
import all Batch
import all Survive
import all Inner
import all Solo
import all Signalled
import all Tallied
import all Writes
import all Strangers
import all Siblings
import all Passes
import all Counts
import all Settles
import all Removes
import all Works
import all Cancels
import all Crosses
import all Fired
import all Stages
import all Unit
import all Leaves
import all Mixed
import all Lineage
import all EqualWrite
import all EqualNames
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Wait
import all Kernel.State.Token
import all Kernel.State.Removal
import all Kernel.State.Busy
import all Kernel.State.Draft
import all Kernel.Hooks
import all Kernel.IL.Types
import all Kernel.Step
import all Kernel.Step.Begin
import all Kernel.Step.Stale
import all Kernel.Step.Outputs
import all Kernel.Step.Release
import all Kernel.Registry
import all Kernel.Feature.Flow
import all Kernel.Feature.Data
import all Kernel.Feature.Compensation
import all Kernel.Feature.Subscriptions
import all Kernel.Laws.Step
import all Kernel.Step.Finish
import all Kernel.State.Tree
import all Kernel.Feature.Scopes
import all Kernel.Laws.Hooks
import all Accounts
import all Fork
import all Alone
import all Twins
import all Ties
import all Exchange
import all Growing
import all Due
import all Heirs
import all Tells
import all Bared
import all Arrived
import all Begun
import all Strands
import all Kernel.State.ParkedOrder
import all Kernel.Laws.State
import all Kernel.Step.Order
import all Kernel.Step.Offer
import all Moves
import all Tying
import all Swaps
import all Always
import all Swaps
import all Homing
import all Arriving
import all Shifting
import all Queued
import all Mingling
import all Mixing
import all Exchange
import all Ties
import all Due
import all Paths
import all Closes
import all Squares
import all Acting
import all Freely
import all Stilled
import all Removing

/-!
# Spike (K5b, fifteenth pilot): the three units of an interruption only take away

The firing, the host's cancellation and the boundary's completion: what stands after each stood before (`Shrinks`), but the signals and tokens it queued.
-/

@[expose] public section

namespace K5bAlways

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.State (atOrBelow below)
open K5bGeneral K5bSignalled K5bCancels K5bFired K5bWipes K5bDisarms K5bInterrupts K5bCarried K5bBreaks
open K5bPasses (Passer PassStart passes pass_leaves passed)
open K5bAccuracy (Wired)

local instance waitsWithdrawing : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t : State} {v w : UnitKey}

theorem ended_marks {next : Signal} : (K5bSignalled.ended v next s).interrupted = s.interrupted := by
  simp [K5bSignalled.ended, queueBatch_grouped_eq, Kernel.Laws.Step.journalDraft_eq]

theorem filtered_or {κ ν : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] {m : TreeMap κ ν compare} {p : κ → ν → Bool} {k : κ} : (m.filter p)[k]? = none ∨ (m.filter p)[k]? = m[k]? := by
  cases found : (m.filter p)[k]? with
  | none => exact .inl rfl
  | some w => exact .inr (K5bCounts.filtered found).symm

/-- **A cancellation only takes away.** -/
theorem cancel_shrinks (wired : Wired ctx) {id : OccurrenceId} {x : ScopeOccurrenceId} {o : Occurrence} (known : Kind.CancelKnown ctx v id x o s) (ran : act ctx v (.cancel id) s = .ok t) : Shrinks v ⟨id.scope, some id, true⟩ s t := by
  obtain ⟨unseeded, site, ending, _, _⟩ := known
  have shrunk := K5bBatches.removal_shrunk wired unseeded ending site ran
  obtain ⟨tokens, retained, bodies⟩ := removal_shrinks wired unseeded ending site ran
  have start : CancelStart ctx v id x o s s := ⟨site, ending.cancelable⟩
  obtain ⟨left, dispatched, batched, rfl⟩ := act_ended wired unseeded (cancel_works ending.keyed (taken v s)) site start.body ran
  have body := start.body.held
  rw [dispatch_cancel body.record ending.keyed, cancel_eq body.record ending.keyed body.alike.formed body.owned, leave_erased] at dispatched
  obtain ⟨_, slots, _, _⟩ := K5bCancels.withdrawn_leaves body.alike.formed body.owned
  have withdrawn : K5bWipes.Fewer (taken v s) ((taken v s).withdrawOccurrence id) :=
    (withdrawOccurrence_step (a := cancelArea id (taken v s)) ⟨rfl, fun _ same => same, fun _ inside => inside, rfl⟩ (alike_self body.alike.formed body.alike.runless) (.refl _)).fewer
  obtain ⟨e₀, listed, same₀⟩ := List.map_eq_singleton_iff.mp body.owned
  have steady : ((taken v s).withdrawOccurrence id).queuedSignals = (taken v s).queuedSignals ∧ ((taken v s).withdrawOccurrence id).interrupted = (taken v s).interrupted := by
    rw [withdrawOccurrence_def, listed]
    simp only [List.foldl_cons, List.foldl_nil, withdrawInside_eq, disarm_def, closeOwnItems_def, and_self]
  have unmarked : (((taken v s).withdrawOccurrence id).withoutRecord id).interrupted = s.interrupted := by rw [withoutRecord_eq]; exact steady.2
  obtain ⟨_, made⟩ := Kernel.Laws.State.clearInside_eq (le := ctx.positionLe) (((taken v s).withdrawOccurrence id).withoutRecord id) x []
  rw [made] at dispatched
  cases dispatched
  have signals : (K5bSignalled.ended v (.cancel id) (noted o _ (erased x _))).queuedSignals = s.queuedSignals.erase v := (K5bTwins.ended_none batched.signals).trans (by
    dsimp only [noted, erased]; rw [withoutRecord_eq]; exact steady.1)
  refine { drained := by rw [signals]; simp, tokens := fun key token found => .inl (tokens key token found), signals := fun key signal found => .inl (K5bLanes.erased_back (signals ▸ found)).2, scopes := shrunk.scopes, items := shrunk.items, retained, bodies,
           records := fun i r found => ?_, parked := fun i flow found => ?_, waiting := fun i r found => ?_, marks := fun z => ?_ }
  · rw [ended_same.2.2.2.2.1] at found
    dsimp only [noted, erased] at found
    have := K5bCounts.filtered found
    rw [withoutRecord_eq] at this; dsimp only at this
    rw [Std.ExtTreeMap.getElem?_erase] at this
    split at this
    · cases this
    · exact withdrawn.records i r this
  · rw [ended_same.2.2.2.2.2.1] at found
    dsimp only [noted, erased] at found
    have := K5bCounts.filtered found
    rw [withoutRecord_eq] at this; dsimp only at this; rw [slots] at this; exact this
  · rw [ended_same.2.2.2.2.2.1] at found
    dsimp only [noted, erased] at found
    have := K5bCounts.filtered found
    rw [withoutRecord_eq] at this; dsimp only at this; rw [slots] at this; exact this
  · rw [ended_marks]
    dsimp only [noted, erased]
    rw [Std.ExtTreeMap.getElem?_erase]
    split
    · exact .inl rfl
    · exact filtered_or.imp (fun h => h) fun same => same.trans (congrArg (·[z]?) unmarked)

/-- It queues nothing, and the scope occurrence is gone. -/
theorem cancel_queues (wired : Wired ctx) {id : OccurrenceId} {x : ScopeOccurrenceId} {o : Occurrence} (known : Kind.CancelKnown ctx v id x o s) (ran : act ctx v (.cancel id) s = .ok t) :
    (∀ (key : UnitKey) token, t.queuedTokens[key]? = some token → s.queuedTokens[key]? = some token) ∧ t.queuedSignals = s.queuedSignals.erase v ∧ t.scopeMap[x]? = none := by
  obtain ⟨unseeded, site, ending, _, _⟩ := known
  obtain ⟨tokens, _, _⟩ := removal_shrinks wired unseeded ending site ran
  have start : CancelStart ctx v id x o s s := ⟨site, ending.cancelable⟩
  obtain ⟨left, dispatched, batched, rfl⟩ := act_ended wired unseeded (cancel_works ending.keyed (taken v s)) site start.body ran
  have body := start.body.held
  rw [dispatch_cancel body.record ending.keyed, cancel_eq body.record ending.keyed body.alike.formed body.owned, leave_erased] at dispatched
  obtain ⟨e₀, listed, same₀⟩ := List.map_eq_singleton_iff.mp body.owned
  have steady : ((taken v s).withdrawOccurrence id).queuedSignals = (taken v s).queuedSignals := by
    rw [withdrawOccurrence_def, listed]
    simp only [List.foldl_cons, List.foldl_nil, withdrawInside_eq, disarm_def, closeOwnItems_def]
  obtain ⟨_, made⟩ := Kernel.Laws.State.clearInside_eq (le := ctx.positionLe) (((taken v s).withdrawOccurrence id).withoutRecord id) x []
  rw [made] at dispatched
  cases dispatched
  refine ⟨tokens, (K5bTwins.ended_none batched.signals).trans (by dsimp only [noted, erased]; rw [withoutRecord_eq]; exact steady), ?_⟩
  rw [ended_same.1]
  dsimp only [noted, erased]
  exact Std.ExtTreeMap.getElem?_erase_self

/-- What a boundary's completion leaves, part by part. -/
structure PassedOn (ctx : Ctx) (v : UnitKey) (o : Occurrence) (flows : List FlowId) (s t : State) : Prop where
  signals : t.queuedSignals = s.queuedSignals.erase v
  tokens : t.queuedTokens = ((Feature.Flow.queued ctx false flows).map (Token.flow · o.scope (Feature.Flow.leaveSource (K5bPasses.entered o)))).zipIdx.foldl (fun queued (token, index) => queued.insert (v.tokenUnit index) token) s.queuedTokens
  records : t.occurrenceMap = (s.occurrenceMap.insert o.id (K5bPasses.entered o)).erase o.id
  marks : t.interrupted = s.interrupted

theorem passed_on (wired : Wired ctx) {o : Occurrence} {flows : List FlowId} {type_ : String} (known : Kind.PassKnown ctx v o flows type_ s) (ran : act ctx v (passes o flows) s = .ok t) : PassedOn ctx v o flows s t := by
  obtain ⟨unseeded, passer, start, _, _, _⟩ := known
  have at_ : K5bPasses.Passing ctx v o flows (taken v s) := ⟨s, start, rfl⟩
  obtain ⟨h, same⟩ := settled_stages wired unseeded (K5bPasses.pass_settles (v := v) (flows := flows) wired passer) start.site at_
  have ran' : act ctx v (passes o flows) s = .ok t := ran
  rw [lift_ok (a := ()) |>.mpr ran'] at same
  simp only [andThen, lift, K5bPasses.dispatch_pass wired passer at_, Except.map, Except.mapError, Except.ok.injEq, Prod.mk.injEq] at same
  obtain ⟨rfl, _⟩ := same
  obtain ⟨_, _, _, shape⟩ := K5bPasses.passed_shape (ctx := ctx) (flows := flows) (type_ := type_) (u := taken v s) passer.reserved start.record
  have run := start.site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  refine ⟨(K5bTwins.ended_none (by rw [shape]; exact run.2.2.2.1)).trans (by rw [shape]; rfl), ?_, ?_, ?_⟩
  · rw [shape]; simp [K5bSignalled.ended, queueBatch_grouped_eq, Kernel.Laws.Step.journalDraft_eq, taken, run.2.2.1]
  · rw [ended_same.2.2.2.2.1, shape]; rfl
  · rw [ended_marks, shape]; rfl

theorem PassedOn.back {o : Occurrence} {flows : List FlowId} (on_ : PassedOn ctx v o flows s t) (key : UnitKey) (token : Token) (found : t.queuedTokens[key]? = some token) :
    s.queuedTokens[key]? = some token ∨ ∃ i flow, (Feature.Flow.queued ctx false flows)[i]? = some flow ∧ token = .flow flow o.scope (Feature.Flow.leaveSource (K5bPasses.entered o)) ∧ key = v.tokenUnit i := by
  rw [on_.tokens] at found
  rcases K5bSolo.inserted_tokens _ found with was | ⟨i, inside, same⟩
  · exact .inl was
  · obtain ⟨flow, inside, made⟩ := Option.map_eq_some_iff.mp (List.getElem?_map ▸ List.mem_zipIdx_iff_getElem?.mp inside); exact .inr ⟨i, flow, inside, made.symm, same⟩

/-- **A boundary's completion only takes away**, but for the tokens it sends. -/
theorem pass_shrinks (wired : Wired ctx) {o : Occurrence} {flows : List FlowId} {type_ : String} (known : Kind.PassKnown ctx v o flows type_ s) (ran : act ctx v (passes o flows) s = .ok t) : Shrinks v ⟨o.scope, some o.id, true⟩ s t := by
  have on_ := passed_on wired known ran
  obtain ⟨items, slots, scopes, _, _⟩ := pass_leaves wired known.unseeded known.passer known.start ran
  refine ⟨by rw [on_.signals]; simp, fun key token found => (on_.back key token found).imp (fun h => h) fun ⟨i, _, _, is_, same⟩ => ⟨.at (by rw [is_]; rfl), i, same⟩, fun key signal found => .inl (K5bLanes.erased_back (on_.signals ▸ found)).2, fun i r found => ?_, fun z r found => scopes ▸ found,
    fun key item found => items ▸ found, fun i r found => slots ▸ found, fun i r found => slots ▸ found, fun i r found => slots ▸ found, fun i r found => slots ▸ found, fun z => .inr (by rw [on_.marks])⟩
  rw [on_.records, Std.ExtTreeMap.getElem?_erase] at found
  split at found
  · cases found
  · rename_i other
    rw [Std.ExtTreeMap.getElem?_insert, ite_eq_right other] at found
    exact found

/-- A withdrawal queues nothing and marks nothing. -/
theorem withdrawn_steady (u : State) (host : OccurrenceId) : (u.withdrawOccurrence host).queuedSignals = u.queuedSignals ∧ (u.withdrawOccurrence host).interrupted = u.interrupted := by
  have folds : ∀ (l : List ScopeOccurrence) (u : State), (l.foldl (fun u e => u.withdrawInside e.id) u).queuedSignals = u.queuedSignals ∧ (l.foldl (fun u e => u.withdrawInside e.id) u).interrupted = u.interrupted := fun l => by
    induction l with
    | nil => exact fun _ => ⟨rfl, rfl⟩
    | cons e rest ih => exact fun u => ⟨(ih _).1.trans (by dsimp only; rw [withdrawInside_eq]), (ih _).2.trans (by dsimp only; rw [withdrawInside_eq])⟩
  rw [withdrawOccurrence_def]
  exact ⟨(folds _ _).1.trans (by rw [disarm_def, closeOwnItems_def]), (folds _ _).2.trans (by rw [disarm_def, closeOwnItems_def])⟩

theorem erased_begun {l : List OccurrenceId} {m : TreeMap OccurrenceId Occurrence compare} {id : OccurrenceId} (free : id ∉ l) : (l.foldl (·.erase ·) m)[id]? = m[id]? := by
  induction l generalizing m with
  | nil => rfl
  | cons a rest ih =>
    rw [List.foldl_cons, ih fun inside => free (.tail _ inside), Std.ExtTreeMap.getElem?_erase, ite_eq_right fun same => free (by have at_ : a = id := Std.LawfulEqCmp.eq_of_compare same; rw [at_]; exact .head _)]

/-- A withdrawal keeps what has begun. -/
theorem withdrawn_begun (u : State) (host : OccurrenceId) {id : OccurrenceId} {o : Occurrence} (found : u.occurrenceMap[id]? = some o) (begun : o.begun = true) : (u.withdrawOccurrence host).occurrenceMap[id]? = some o := by
  have folds : ∀ (l : List ScopeOccurrence) (u : State), (l.foldl (fun u e => u.withdrawInside e.id) u).occurrenceMap = u.occurrenceMap := fun l => by
    induction l with
    | nil => exact fun _ => rfl
    | cons e rest ih => exact fun u => (ih _).trans (by dsimp only; rw [withdrawInside_eq])
  rw [withdrawOccurrence_def, folds, disarm_def]
  dsimp only
  rw [erased_begun]
  · rw [closeOwnItems_def]; exact found
  · intro inside
    obtain ⟨item, _, same⟩ := List.mem_filterMap.mp inside
    obtain ⟨r, kept, rfl⟩ := Option.map_eq_some_iff.mp same
    obtain ⟨found', unbegun⟩ := Option.filter_eq_some_iff.mp kept
    rw [closeOwnItems_def] at found'
    cases found.symm.trans found'
    rw [begun] at unbegun; cases unbegun

theorem left_begun {item : OpenItem} {host : OccurrenceId} {boundary : Boundary} (u : State) {id : OccurrenceId} {o : Occurrence} (found : u.occurrenceMap[id]? = some o) (begun : o.begun = true) : (left item host boundary u).occurrenceMap[id]? = some o := by
  have held : ∀ u : State, (u.withdrawHeldOf host).occurrenceMap = u.occurrenceMap := fun u =>
    withdrawHeldOf_induction (fun t => t.occurrenceMap = u.occurrenceMap) (fun t scope same => by rw [withdrawHeld_eq]; exact same) u host rfl
  simp only [left, signal_eq, interrupted]
  rw [held]
  exact withdrawn_begun (u.closeItem item.id) host found begun

theorem left_steady {item : OpenItem} {host : OccurrenceId} {boundary : Boundary} (u : State) : (left item host boundary u).queuedSignals = u.queuedSignals ∧ (left item host boundary u).interrupted = u.interrupted := by
  obtain ⟨one, two⟩ := withdrawn_steady (u.closeItem item.id) host
  have held : ∀ u : State, (u.withdrawHeldOf host).queuedSignals = u.queuedSignals ∧ (u.withdrawHeldOf host).interrupted = u.interrupted := fun u =>
    withdrawHeldOf_induction (fun t => t.queuedSignals = u.queuedSignals ∧ t.interrupted = u.interrupted) (fun t scope same => by unfold State.withdrawHeld; exact same) u host ⟨rfl, rfl⟩
  simp only [left, signal_eq, interrupted]
  exact ⟨(held _).1.trans one, (held _).2.trans two⟩

/-- A firing's own part leaves the slots of parked arrivals and of what is retained. -/
theorem left_slots {item : OpenItem} {host : OccurrenceId} {boundary : Boundary} (u : State) : (left item host boundary u).slots.parkedMap = u.slots.parkedMap ∧ (left item host boundary u).slots.compensation = u.slots.compensation := by
  have folds : ∀ (l : List ScopeOccurrence) (u : State), (l.foldl (fun u e => u.withdrawInside e.id) u).slots = u.slots := fun l => by
    induction l with
    | nil => exact fun _ => rfl
    | cons e rest ih => exact fun u => (ih _).trans (by dsimp only; rw [withdrawInside_eq])
  have one : ((u.closeItem item.id).withdrawOccurrence host).slots = u.slots := by
    rw [withdrawOccurrence_def, folds, disarm_def, closeOwnItems_def]; rfl
  have held : ∀ w : State, (w.withdrawHeldOf host).slots.parkedMap = w.slots.parkedMap ∧ (w.withdrawHeldOf host).slots.compensation = w.slots.compensation := fun w =>
    withdrawHeldOf_induction (fun t => t.slots.parkedMap = w.slots.parkedMap ∧ t.slots.compensation = w.slots.compensation) (fun t scope same => by rw [withdrawHeld_def, dropHeld_eq]; exact same) w host ⟨rfl, rfl⟩
  simp only [left, signal_eq, interrupted]
  exact ⟨(held _).1.trans (congrArg _ one), (held _).2.trans (congrArg _ one)⟩

/-- What a firing leaves queued. -/
theorem fire_queued (wired : Wired ctx) {item : OpenItem} {fired : Fired} {host : OccurrenceId} (known : (Kind.fire item fired host).Known ctx v s) (ran : act ctx v (.fire item.id fired) s = .ok t) :
    (∃ flows, t.queuedSignals = ((s.queuedSignals.erase v).insert (v.signalUnit 0) (.cancel host)).insert (v.signalUnit 1) (.complete item.id.occurrence (.flows flows) (.values []) .outward) ∧
      ∃ owner boundary, ctx.program.boundary? item.element = some (owner, boundary) ∧ boundary.outgoing = flows) ∧ t.interrupted = s.interrupted ∧ ∀ (id : OccurrenceId) (o : Occurrence), s.occurrenceMap[id]? = some o → o.begun = true → t.occurrenceMap[id]? = some o := by
  obtain ⟨firing, ready⟩ := known
  have start := ready.start
  obtain ⟨owner, boundary, found, interrupts⟩ := firing.found
  have works := fire_works (v := v) wired firing.queued firing.site firing.hangs found interrupts firing.evented (taken v s)
  obtain ⟨made, dispatched, batched, rfl⟩ := act_ended wired firing.unseeded works start.site start.body ran
  obtain rfl := fire_left wired firing.queued firing.site firing.hangs found interrupts firing.evented start.body dispatched
  refine ⟨⟨boundary.outgoing, ?_, owner, boundary, found, rfl⟩, ?_, fun id o found begun => ?_⟩
  · rw [K5bGeneral.ended_two (v := v) (next := .fire item.id fired) batched.signals, (left_steady _).1]; rfl
  · rw [ended_marks, (left_steady _).2]; rfl
  · rw [ended_same.2.2.2.2.1]; exact left_begun (taken v s) found begun

/-- What is queued after a firing. -/
theorem fired_queue {m : TreeMap UnitKey Signal compare} {a b : Signal} {key : UnitKey} {signal : Signal} (found : (((m.erase v).insert (v.signalUnit 0) a).insert (v.signalUnit 1) b)[key]? = some signal) :
    (key ≠ v ∧ m[key]? = some signal) ∨ key = v.signalUnit 0 ∧ signal = a ∨ key = v.signalUnit 1 ∧ signal = b := by
  rw [Std.ExtTreeMap.getElem?_insert] at found
  split at found
  · rename_i same; exact .inr (.inr ⟨(Std.LawfulEqCmp.eq_of_compare same).symm, (Option.some.inj found).symm⟩)
  · rw [Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · rename_i same; exact .inr (.inl ⟨(Std.LawfulEqCmp.eq_of_compare same).symm, (Option.some.inj found).symm⟩)
    · exact .inl (K5bLanes.erased_back found)

/-- **A firing only takes away**, but for its two heirs. -/
theorem fire_shrinks (wired : Wired ctx) {item : OpenItem} {fired : Fired} {host : OccurrenceId} (known : (Kind.fire item fired host).Known ctx v s) (hung : item.id.occurrence.scope = host.scope)
    (mine : Mine_ ⟨host.scope, some host, false⟩ s item.id.occurrence) (ran : act ctx v (.fire item.id fired) s = .ok t) : Shrinks v ⟨host.scope, some host, false⟩ s t := by
  obtain ⟨⟨flows, signals, _⟩, marks, _⟩ := fire_queued wired known ran
  obtain ⟨firing, ready⟩ := known
  obtain ⟨fewer, _, _, bodies, tokens⟩ := fire_leaves wired firing ready.start ran
  have start := ready.start
  have slots : t.slots.parkedMap = s.slots.parkedMap ∧ t.slots.compensation.retained = s.slots.compensation.retained := by
    obtain ⟨owner, boundary, found, interrupts⟩ := firing.found
    have works := fire_works (v := v) wired firing.queued firing.site firing.hangs found interrupts firing.evented (taken v s)
    obtain ⟨made, dispatched, batched, rfl⟩ := act_ended wired firing.unseeded works start.site start.body ran
    obtain rfl := fire_left wired firing.queued firing.site firing.hangs found interrupts firing.evented start.body dispatched
    rw [ended_same.2.2.2.2.2.1]
    exact ⟨(left_slots _).1, congrArg (·.retained) (left_slots (taken v s)).2⟩
  have queued : ∀ (key : UnitKey) signal, t.queuedSignals[key]? = some signal → (key ≠ v ∧ s.queuedSignals[key]? = some signal) ∨ key = v.signalUnit 0 ∧ signal = .cancel host ∨ key = v.signalUnit 1 ∧ signal = .complete item.id.occurrence (.flows flows) (.values []) .outward :=
    fun key signal found => fired_queue (signals ▸ found)
  refine ⟨?_, fun key token found => .inl (tokens ▸ found), fun key signal found => ?_, fewer.records, fun z r found => fewer.scopes ▸ found, fewer.items, fun i flow found => slots.1 ▸ found, fewer.held, fun i run found => bodies ▸ found, fun i r found => slots.2 ▸ found,
    fun z => .inr (by rw [marks])⟩
  · cases found : t.queuedSignals[v]? with
    | none => rfl
    | some signal =>
      rcases queued v signal found with ⟨no, _⟩ | ⟨same, _⟩ | ⟨same, _⟩
      · exact (no rfl).elim
      · exact (K5bStands.signalUnit_ne v 0 same.symm).elim
      · exact (K5bStands.signalUnit_ne v 1 same.symm).elim
  · rcases queued key signal found with ⟨_, was⟩ | ⟨same, rfl⟩ | ⟨same, rfl⟩
    · exact .inl was
    · exact .inr ⟨⟨0, same⟩, fun id named => .inl named, fun y at_ => .at (Option.some.inj at_).symm⟩
    · exact .inr ⟨⟨1, same⟩, fun id named => Option.some.inj named ▸ mine, fun y at_ => .at ((Option.some.inj at_).symm.trans hung)⟩

end K5bAlways

#print axioms K5bAlways.cancel_shrinks
#print axioms K5bAlways.pass_shrinks
#print axioms K5bAlways.fire_queued
#print axioms K5bAlways.cancel_queues
#print axioms K5bAlways.fire_shrinks
