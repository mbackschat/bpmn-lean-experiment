module

public import Acting
public import Stilled
public import Freely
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

/-!
# Spike (K5b, fifteenth pilot): what a unit that ends scope occurrences does to what waits

`spoiled_moved` is `Moved` for every told unit that opens nothing, from its footprint alone: what it leaves alone is `Tells`'s, so no clause is proved per kind.
-/

@[expose] public section

namespace K5bAlways

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.State (atOrBelow below)
open K5bGeneral K5bClosers K5bDue K5bTies K5bExchange K5bUnit
open K5bAccuracy (Wired)

local instance waitsRemoving : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t : State} {v w : UnitKey} {Loose : ElementId → Prop} {Cls : State → Thing → Prop} {e : Enabled}
variable {q : K5bGeneral.Own} {effect : Effect} {F W : Foot} {run : State → Outcome} {Holds : State → Prop}

/-- What such a unit accounts for: what it goes on with, and of what stands all it may end. -/
def Mine_ (q : K5bGeneral.Own) (s : State) (id : OccurrenceId) : Prop := q.acts = some id ∨ Hit q s id ∧ ∃ o, s.occurrenceMap[id]? = some o

/-- What a step that opens nothing leaves was there, but what it queued. -/
structure Shrinks (v : UnitKey) (q : K5bGeneral.Own) (s t : State) : Prop where
  drained : t.queuedSignals[v]? = none
  tokens : ∀ (key : UnitKey) token, t.queuedTokens[key]? = some token → s.queuedTokens[key]? = some token ∨ token.busyScope = q.home ∧ ∃ i, key = v.tokenUnit i
  signals : ∀ (key : UnitKey) signal, t.queuedSignals[key]? = some signal → s.queuedSignals[key]? = some signal ∨ (∃ i, key = v.signalUnit i) ∧ (∀ id, names signal = some id → Mine_ q s id) ∧ home signal = some q.home
  records : ∀ (id : OccurrenceId) o, t.occurrenceMap[id]? = some o → s.occurrenceMap[id]? = some o
  scopes : ∀ (z : ScopeOccurrenceId) r, t.scopeMap[z]? = some r → s.scopeMap[z]? = some r
  items : ∀ (key : ItemKey) item, t.openItems[key]? = some item → s.openItems[key]? = some item
  parked : ∀ (id : OccurrenceId) flow, t.slots.parkedMap[id]? = some flow → s.slots.parkedMap[id]? = some flow
  waiting : ∀ (id : OccurrenceId) r, t.slots.heldMap[id]? = some r → s.slots.heldMap[id]? = some r
  bodies : ∀ (id : OccurrenceId) run, t.slots.multiInstanceMap[id]? = some run → s.slots.multiInstanceMap[id]? = some run
  retained : ∀ (issue : Issue) record, t.slots.compensation.retained[issue]? = some record → s.slots.compensation.retained[issue]? = some record
  marks : ∀ z : ScopeOccurrenceId, t.interrupted[z]? = none ∨ t.interrupted[z]? = s.interrupted[z]?

/-- What such a unit takes: its own thing, and the scope occurrences it may end. -/
def Takes_ (q : K5bGeneral.Own) (s : State) (one th : Thing) : Prop := th = one ∨ ∃ y entry, th = .room y entry ∧ Within q s y

/-- **What is beside such a unit**: nothing that waits is in what it may end, or rests on what it may end. -/
structure Spares_ (q : K5bGeneral.Own) (s : State) (one : Thing) : Prop where
  sits : ∀ th, There s th → th ≠ one → ∀ z, sits th = some z → (z ∈ s.scopeMap ∨ ∀ key signal, th ≠ .signal key signal) → ¬ Within q s z
  rests : ∀ th, There s th → ¬ Takes_ q s one th → ∀ id, on s th = some id → ¬ Mine_ q s id
  unmarked : ∀ z, Within q s z → s.interrupted[z]? = none

theorem Neighbour.beside (b : Neighbour ctx v q effect F W run Holds s) (ran : run s = .ok t) {c : Cell} (unwritten : ¬ W.writes c) : c.Agree s t := b.still ran fun written => unwritten (b.writes _ written)

theorem Neighbour.untabled (always : Always ctx s) (b : Neighbour ctx v q effect F W run Holds s) : Untabled v s := by
  have run := always.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  exact untabled_of always.rest.formed run.1 b.tells.unrun b.tells.unseeded

/-- **What it leaves alone.** -/
theorem spoiled_keeps (always : Always ctx s) (b : Neighbour ctx v q effect F W run Holds s) (ran : run s = .ok t) {signal : Signal} (waits : s.queuedSignals[v]? = some signal) (spares : Spares_ q s (.signal v signal))
    (th : Thing) (there : There s th) (other : ¬ Takes_ q s (.signal v signal) th) : There t th := by
  have formed := always.rest.formed
  have told := b.tells
  have untabled := Neighbour.untabled always b
  have childless := always.childless told.unrun told.unseeded
  have apart : th ≠ .signal v signal := fun same => other (.inl same)
  have no : ¬ KeyOf v th := fun one => apart (always.alone there (show There s (.signal v signal) from waits) one rfl)
  cases th with
  | token k token =>
    have := Neighbour.beside b ran (c := .token k) fun written => by
      obtain ⟨_, found, inside⟩ := told.token formed written no fun i same => by have at_ := there; subst same; exact nomatch (childless.1 i).symm.trans at_
      cases (show s.queuedTokens[k]? = some token from there).symm.trans found
      exact spares.sits _ there apart _ rfl (.inr fun _ _ => Thing.noConfusion) inside
    exact Eq.trans this there
  | signal k one =>
    exact Eq.trans (Neighbour.beside b ran (c := .signal k) fun written => told.signal formed written no fun i same => by have at_ := there; subst same; exact nomatch (childless.2 i).symm.trans at_) there
  | room y entry =>
    exact ⟨Eq.trans (Neighbour.beside b ran (c := .scope y) fun written => other (.inr ⟨y, entry, rfl, told.scope formed untabled written (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [there.1]; rfl))⟩)) there.1, there.2⟩
  | arrival id flow =>
    exact Eq.trans (Neighbour.beside b ran (c := .parked id) fun written => spares.sits _ there apart _ rfl (.inr fun _ _ => Thing.noConfusion) (told.parked formed untabled written fun own => unissued untabled own (formed.settled.parked ⟨id, flow⟩ (Laws.State.mem_parkedList.mpr there)).1)) there

theorem Shrinks.back {signal : Signal} (shrinks : Shrinks v q s t)
    (bornT : ∀ i token, t.queuedTokens[v.tokenUnit i]? = some token → Cls t (.token (v.tokenUnit i) token)) (bornS : ∀ i one, t.queuedSignals[v.signalUnit i]? = some one → Cls t (.signal (v.signalUnit i) one))
    (bornR : ∀ y entry, t.scopeMap[y]? = some entry → Within q s y → Cls t (.room y entry)) (th : Thing) (there : There t th) : There s th ∧ ¬ Takes_ q s (.signal v signal) th ∨ Cls t th := by
  cases th with
  | token k token =>
    rcases shrinks.tokens k token there with was | ⟨_, i, rfl⟩
    · exact .inl ⟨was, fun same => same.elim (fun same => nomatch same) fun ⟨_, _, same, _⟩ => nomatch same⟩
    · exact .inr (bornT i token there)
  | signal k one =>
    rcases shrinks.signals k one there with was | ⟨⟨i, rfl⟩, _⟩
    · refine .inl ⟨was, fun same => same.elim (fun same => ?_) fun ⟨_, _, same, _⟩ => nomatch same⟩
      cases same; exact nomatch shrinks.drained.symm.trans there
    · exact .inr (bornS i one there)
  | room y entry =>
    by_cases inside : Within q s y
    · exact .inr (bornR y entry there.1 inside)
    · exact .inl ⟨⟨shrinks.scopes y entry there.1, there.2⟩, fun same => same.elim (fun same => nomatch same) fun ⟨_, _, same, within⟩ => inside (by cases same; exact within)⟩
  | arrival id flow => exact .inl ⟨shrinks.parked id flow there, fun same => same.elim (fun same => nomatch same) fun ⟨_, _, same, _⟩ => nomatch same⟩

/-- **What a told unit that opens nothing does to what waits.** -/
theorem spoiled_moved (always : Always ctx s) (b : Neighbour ctx v q effect F W run Holds s) (ran : run s = .ok t) {signal : Signal} (waits : s.queuedSignals[v]? = some signal) (seat : home signal = some q.home) (shrinks : Shrinks v q s t) (spares : Spares_ q s (.signal v signal))
    (bornT : ∀ i token, t.queuedTokens[v.tokenUnit i]? = some token → Cls t (.token (v.tokenUnit i) token)) (bornS : ∀ i one, t.queuedSignals[v.signalUnit i]? = some one → Cls t (.signal (v.signalUnit i) one))
    (bornR : ∀ y entry, t.scopeMap[y]? = some entry → Within q s y → Cls t (.room y entry)) : Moved Loose Cls (Takes_ q s (.signal v signal)) (Mine_ q s) v q.home s t where
  ran w other := Neighbour.beside b ran (c := .transition w) fun written => other (b.tells.transition always.rest.formed written)
  status := Neighbour.beside b ran (c := .status) (b.tells.status always.rest.formed)
  keeps := spoiled_keeps always b ran waits spares
  back := shrinks.back bornT bornS bornR
  away entry idle _ same := idle.2 v signal waits (same ▸ seat)
  others th there other := ⟨fun one => other (.inl (always.alone there (show There s (.signal v signal) from waits) one rfl)), spares.rests th there other⟩
  housed th y entry there other at_ there' taken := by
    rcases taken with same | ⟨_, _, same, within⟩
    · cases same
    · cases same; exact spares.sits th there (fun same => other (.inl same)) y at_ (.inl (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [there'.1]; rfl))) within
  tokens := shrinks.tokens
  signals key one found := (shrinks.signals key one found).imp (fun h => h) fun ⟨new, named, at_⟩ => ⟨new, fun id is_ => .inl (named id is_), fun y is_ => .inl (Option.some.inj (is_.symm.trans at_))⟩
  held id o found other := Eq.trans (Neighbour.beside b ran (c := .record id) fun written => other (.inr ⟨b.tells.record always.rest.formed (Neighbour.untabled always b) written found, o, found⟩)) found
  records id o found := .inl (shrinks.records id o found)
  scopes z r found := .inl (shrinks.scopes z r found)
  items key item found := .inl (shrinks.items key item found)
  parked id flow found := .inl (shrinks.parked id flow found)
  waiting id r found := .inl (shrinks.waiting id r found)
  bodies id run found := .inl ⟨run, shrinks.bodies id run found⟩
  marks z := by
    by_cases inside : Within q s z
    · exact .inl ((shrinks.marks z).elim id fun same => same.trans (spares.unmarked z inside))
    · refine (shrinks.marks z).elim .inl fun same => .inr ⟨same, fun entry taken => ?_⟩
      rcases taken with same | ⟨_, _, same, within⟩
      · cases same
      · cases same; exact inside within
  tidies z tidy := .inl (tidy.fewer (fun id r found => .inl (shrinks.records id r found)) (fun key item found => .inl (shrinks.items key item found)) shrinks.retained)

end K5bAlways

#print axioms K5bAlways.spoiled_moved
