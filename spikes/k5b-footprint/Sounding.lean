module

public import Neighbours
public import Growing
public import Broods
public import Queueing
public import Occurring
import all Neighbours
import all Growing
import all Broods
import all Heirs
import all Raised
import all Queues
import all Kinds
import all Taken
import all Kernel.Feature.Propagation
import all Blending
import all Hearing
import all Overheard
import all Crossing
import all Mixing
import all Waking
import all Offered
import all Offer
import all Bounded
import all Ends
import all Accuracy
import all AccuracyLaws
import all Stands
import all Kernel.Feature.Subscriptions.Conditions
import all Closers
import all Scribes
import all Exits
import all Batch
import all Survive
import all Bound
import all Needs
import all Tells
import all Stretch
import all EqualLeave
import all EqualBound
import all EqualIndex
import all Kernel.Proofs.Concurrency.Absence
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
import all Signalled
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
import all Bared
import all Standing
import all Arrived
import all Hosts
import all Guarded
import all Pair
import all Batches
import all Grid
import all Begun
import all Stays
import all Exchange
import all Kernel.State.MultiInstanceRun
import all Kernel.Feature.MultiInstance
import all Kernel.Laws.Step.Finish
import all Kernel.Laws.State.Issue
import all Disarms
import all Breaks
import all Wipes
import all Kernel.Laws.State
import all Queueing
import all Occurring
import all Rising
import all Fires
import all Tapping

/-! # Spike (K5b, sixth pilot): a write that fires a boundary beside its host

The pair of writers admission accepts beside conditions fires boundaries that do not interrupt: the write queues the firing (`Taps`), the firing the
boundary's occurrence (`Occurs`). Both are born known, and the three pass any `Neighbour` of another branch. -/

@[expose] public section

namespace K5bClosers

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bGeneral K5bOffered K5bExchange K5bUnit K5bPlain K5bWipes K5bBreaks K5bFires K5bDisarms K5bFired K5bSignalled
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.State (atOrBelow below)
open K5bWaking (conditionReads)
open K5bTallied (tally Bare)
open K5bSignalled (Rim Brim)
open K5bAccuracy (Wired)
open K5bPasses (Passer)

local instance waitsSounding : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t : State} {v w : UnitKey} {x : ScopeOccurrenceId} {entry : ScopeOccurrence} {o : Occurrence} {header : Header} {payload : ScopePayload} {type_ : String}
  {writes : List (String × Value)} {flows : List FlowId} {item : OpenItem} {fired : Fired} {host : OccurrenceId} {owner : Element} {boundary : Boundary}

/-- **The firing a write queued beside its host is one the exchange knows.** -/
theorem Perch.taps [Std.TransCmp ctx.issuerOrder] (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (frame : Frame ctx o header payload type_ writes flows) (c : Listened ctx v x entry o s) (perch : Perch ctx o item host s)
    (found : ctx.program.boundary? item.element = some (owner, boundary)) (stays : boundary.interrupting = false) (ran : tally ctx v x entry s = .ok t) (draftless : t.draft = {}) {i : Nat} {write : Option WriteEvent}
    (queued : t.queuedSignals[v.signalUnit i]? = some (.fire item.id (.condition write))) {now : OpenItem} (stands : t.openItems[item.id]? = some now) : Taps ctx (v.signalUnit i) now (.condition write) host owner boundary t := by
  have left := heard_left wired frame c.pends.closes c.pends.found c.attuned whole.mixed.rests.sorts ran draftless
  have formed := whole.mixed.placed.1
  have formedT := (closer_whole wired asked whole c.pends c.untokened left.bound ran).mixed.placed.1
  obtain ⟨_, _, kept⟩ := (heard_held wired frame (c.tuned whole)).located s (c.tuned whole) (fun c _ => .refl c s) t () (lift_ok.mpr ran)
  obtain ⟨unrun, untokened, _⟩ := childless whole.mixed c.pends.closes.idles.unseeded c.pends.closes.idles.unrun i
  obtain ⟨kind, was, _⟩ := heard_kinds wired whole frame c ran stands
  obtain rfl : item = { now with kind } := Option.some.inj (perch.stood.symm.trans was)
  have unrunT : t.transitions.contains (v.signalUnit i) = false := by
    obtain ⟨raw, step, rfl⟩ := tally_step c.pends ran
    obtain ⟨ran, -⟩ := K5bMixed.ran_mixed asked whole.mixed (.fired step)
    refine Bool.eq_false_iff.mpr fun found => ((ran.journal _).mp (.inl found)).elim (fun old => old.elim (fun old => by rw [unrun] at old; cases old) (child_unseeded i)) fun same => ?_
    have := congrArg (·.path.length) same
    simp at this
  refine ⟨⟨child_unseeded i, trivial, perch.site, perch.hangs, found, stays, perch.evented⟩, ⟨⟨⟨formedT, left.compact, left.quiet, left.running⟩, queued, unrunT⟩, stands⟩, ?_, perch.after wired whole frame c ran draftless,
    interior_beside formed formedT left.adds perch.seized.record (fun same => perch.other (Option.some.inj same).symm) perch.interior⟩
  have same := ((kept (.token (v.signalUnit i))).2 fun written => by
    obtain ⟨j, same⟩ := heard_touches written
    have := congrArg (·.path) same
    simp [UnitKey.signalUnit, UnitKey.tokenUnit] at this).1
  simp only [Cell.Agree] at same
  exact same.trans untokened

/-- **The occurrence that firing queued is one too.** -/
theorem Taps.occurs (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (known : Taps ctx v item fired host owner boundary s) {sort : String} (passer : Passer ctx (arisen (v.signalUnit 0) boundary.id item.scope) sort)
    (ran : act ctx v (.fire item.id fired) s = .ok t) : Occurs ctx (v.signalUnit 0) boundary.id item.scope boundary.outgoing sort t := by
  have wholeT := (known.neighbour wired asked whole).whole t ran
  have rest := (known.neighbour wired asked whole).rested ran
  have unrunT := journals_own asked whole.mixed known.tapped.site.queued ran (key := v.signalUnit 0) (fun same => by have := congrArg (·.path.length) same; simp at this) (child_unseeded 0)
    (childless whole.mixed known.tap.unseeded known.tapped.site.unrun 0).1
  have untokened := (childless whole.mixed known.tap.unseeded known.tapped.site.unrun 0).2.1
  have still := fun {c : Cell} (unwritten : ¬ (tapCells v item).writes c) => (known.neighbour wired asked whole).still ran unwritten
  obtain ⟨made, dispatched, -, same⟩ := act_ended wired known.tap.unseeded (tap_works wired known.tap) known.tapped.site known.tapped.body ran
  obtain rfl := tap_left wired known.tap known.tapped.body dispatched
  have run := known.tapped.site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  refine ⟨child_unseeded 0, passer, ⟨⟨rest, ?_, unrunT⟩, ?_⟩, ?_⟩
  · rw [same]
    have batch : ((taken v s).signal (beside item boundary)).batchSignals = [beside item boundary] := by simp [signal_eq, taken, run.2.2.2.1]
    simp only [K5bSignalled.ended, queueBatch_grouped_eq, Kernel.Laws.Step.journalDraft_eq, batch]
    simp [batchKey, beside, signalPlace]
  · have seat := scopeMap_of_ids whole.mixed.placed.1.distinct (whole.mixed.placed.1.owned.itemScopes item (mem_itemList.mpr ⟨_, known.tapped.stands⟩))
    have agree := still (c := .scope item.scope) fun written => by rcases written with rim | no <;> first | cases rim | cases no
    simp only [Cell.Agree] at agree
    exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [agree]; exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mp seat)
  · have agree := still (c := .token (v.signalUnit 0)) fun written => by rcases written with rim | no <;> first | cases rim | cases no
    simp only [Cell.Agree] at agree
    exact agree.trans untokened

/-! ## Rows of units that write nothing, and the writes they follow -/

/-- A unit by its key and what it runs, whatever kind it is of. -/
abbrev Mate := UnitKey × (State → Outcome)

/-- Mates run in a row. -/
def mates : K5bExchange.Sys State Mate := ⟨fun _ _ => True, fun a s => (a.2 s).toOption⟩

theorem mate_iff {a : Mate} : mates.run a s = some t ↔ a.2 s = .ok t := by
  unfold mates; dsimp only; cases a.2 s <;> simp [Except.toOption]

/-- The exchange knows the mate at `s`, working as `q` says with the effect `e`. -/
def Stands (ctx : Ctx) (a : Mate) (q : Own) (e : Effect) (s : State) : Prop := ∃ F W Holds, Neighbour ctx a.1 q e F W a.2 Holds s

/-- **What two rows need, state by state**: wherever the one row's next and the other's next are both to run, the exchange knows both and they lie apart. -/
def Crossable (ctx : Ctx) : List Mate → List Mate → State → Prop
  | a :: as, b :: bs, s => (Whole ctx s ∧ Rested ctx.program s ∧ Unrelated a.1 b.1 ∧ ∃ p e q e', Stands ctx a p e s ∧ Stands ctx b q e' s ∧ Sep s p q) ∧
      (∀ r, a.2 s = .ok r → Crossable ctx as (b :: bs) r) ∧ ∀ r, b.2 s = .ok r → Crossable ctx (a :: as) bs r
  | _, _, _ => True
termination_by as bs => as.length + bs.length

/-- **Two rows exchange.** -/
theorem rows_meet {as bs : List Mate} {z y : State} (at_ : Crossable ctx as bs s) (first : K5bExchange.Path mates s as z) (second : K5bExchange.Path mates z bs y) :
    ∃ n, K5bExchange.Path mates s bs n ∧ K5bExchange.Path mates n as y := by
  refine K5bExchange.grid (At := Crossable ctx) (fun {as x bs c a} at_ ran => ?_) (fun {as y bs c b} at_ ran => ?_) (fun {as x bs y c} at_ {a m} ran ran' => ?_) at_ first second
  · cases bs with
    | nil => cases as <;> simp [Crossable]
    | cons b bs => unfold Crossable at at_; exact at_.2.1 _ (mate_iff.mp ran)
  · cases as with
    | nil => simp [Crossable]
    | cons a as => unfold Crossable at at_; exact at_.2.2 _ (mate_iff.mp ran)
  · unfold Crossable at at_
    obtain ⟨⟨whole, rest, unrelated, _, _, _, _, ⟨_, _, _, one⟩, ⟨_, _, _, two⟩, sep⟩, _⟩ := at_
    obtain ⟨u, one, two⟩ := neighbours_meet whole rest one two sep unrelated (mate_iff.mp ran) (mate_iff.mp ran')
    exact ⟨u, mate_iff.mpr one, mate_iff.mpr two⟩

/-- What a waiting completion needs of a row, state by state. -/
def Attending (ctx : Ctx) (v : UnitKey) (x : ScopeOccurrenceId) (entry : ScopeOccurrence) (o : Occurrence) (writes : List (String × Value)) : List Mate → State → Prop
  | [], _ => True
  | a :: as, s => (Whole ctx s ∧ Listened ctx v x entry o s ∧ (∀ r, tally ctx v x entry s = .ok r → r.draft = {}) ∧ ∃ q e, Stands ctx a q e s ∧ Blended ctx v a.1 o writes q e s) ∧
      ∀ r, a.2 s = .ok r → Attuned ctx r ∧ Attending ctx v x entry o writes as r

section
variable [Std.TransCmp ctx.issuerOrder] (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (frame : Frame ctx o header payload type_ writes flows)
include wired asked frame

theorem heard_before_row {as : List Mate} : ∀ {s z y : State}, Attending ctx v x entry o writes as s → K5bExchange.Path mates s as z → tally ctx v x entry z = .ok y → ∃ r, tally ctx v x entry s = .ok r ∧ K5bExchange.Path mates r as y := by
  induction as with
  | nil => intro s z y _ path ran; cases path; exact ⟨y, ran, .nil⟩
  | cons a as ih =>
    intro s z y at_ path ran
    obtain ⟨⟨whole, c, draftless, _, _, ⟨_, _, _, b⟩, blends⟩, next⟩ := at_
    cases path with
    | cons one rest =>
      obtain ⟨attuned, at'⟩ := next _ (mate_iff.mp one)
      obtain ⟨r, ran, rest⟩ := ih at' rest ran
      obtain ⟨u, ran, one⟩ := neighbour_heard_meet wired asked whole frame c b blends draftless (mate_iff.mp one) attuned ran
      exact ⟨u, ran, .cons (mate_iff.mpr one) rest⟩

theorem heard_behind_row {as : List Mate} : ∀ {s r y : State}, Attending ctx v x entry o writes as s → tally ctx v x entry s = .ok r → K5bExchange.Path mates r as y → ∃ z, K5bExchange.Path mates s as z ∧ tally ctx v x entry z = .ok y := by
  induction as with
  | nil => intro s r y _ ran path; cases path; exact ⟨s, .nil, ran⟩
  | cons a as ih =>
    intro s r y at_ ran path
    obtain ⟨⟨whole, c, draftless, _, _, ⟨_, _, _, b⟩, blends⟩, next⟩ := at_
    cases path with
    | cons one rest =>
      obtain ⟨u, one, ran⟩ := heard_neighbour_meet wired asked whole frame c b blends draftless (fun r made => (next r made).1) ran (mate_iff.mp one)
      obtain ⟨z, rest, ran⟩ := ih (next u one).2 ran rest
      exact ⟨z, .cons (mate_iff.mpr one) rest, ran⟩

/-- **Two writes that conditions hear, each with the row that follows from it**, whatever those rows hold: firings beside their hosts and the occurrences
they make, interruptions, raises, begins. -/
theorem heard_rows_meet {o' : Occurrence} {header' : Header} {payload' : ScopePayload} {type' : String} {writes' : List (String × Value)} {flows' : List FlowId} {x' : ScopeOccurrenceId} {entry' : ScopeOccurrence}
    (whole : Whole ctx s) (frame' : Frame ctx o' header' payload' type' writes' flows') (a : Listened ctx v x entry o s) (b : Listened ctx w x' entry' o' s) (pair : Pair v w o o') (apart : Apart' (heardEffect ctx o writes s) (heardEffect ctx o' writes' s))
    (draftless : ∀ r, tally ctx v x entry s = .ok r → r.draft = {}) (draftless' : ∀ r, tally ctx w x' entry' s = .ok r → r.draft = {}) {one two : List Mate} {z y m : State}
    (ran : tally ctx v x entry s = .ok t) (left : Attending ctx w x' entry' o' writes' one t) (follows : K5bExchange.Path mates t one z)
    (ran' : tally ctx w x' entry' z = .ok y) (follows' : K5bExchange.Path mates y two m)
    (right : ∀ u, tally ctx w x' entry' s = .ok u → Attending ctx v x entry o writes two u) (across : ∀ r, tally ctx w x' entry' t = .ok r → Crossable ctx one two r) :
    ∃ u p q, tally ctx w x' entry' s = .ok u ∧ K5bExchange.Path mates u two p ∧ tally ctx v x entry p = .ok q ∧ K5bExchange.Path mates q one m := by
  obtain ⟨r, passed, first⟩ := heard_before_row wired asked frame' left follows ran'
  obtain ⟨u, two', one'⟩ := heard_meet wired asked whole frame frame' a b pair apart draftless draftless' ran passed
  obtain ⟨n, second, first⟩ := rows_meet (across r passed) first follows'
  obtain ⟨p, second, last⟩ := heard_behind_row wired asked frame (right u two') one' second
  exact ⟨u, p, n, two', second, last, first⟩
end

end K5bClosers

#print axioms K5bClosers.Perch.taps
#print axioms K5bClosers.Taps.occurs
#print axioms K5bClosers.rows_meet
#print axioms K5bClosers.heard_rows_meet
