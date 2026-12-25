module

public import Looping
import all Looping
import all Neighbours
import all Finishing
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

/-! # Spike (K5b, sixth pilot): the end of a loop's last instance beside a unit outside the loop

The last instance counts and queues the body's completion under the body's finish root. That root's ordinal is found by a search whose fuel is the size of the
queue and of the journal, which every unit changes. What the search finds is still the least free ordinal (`ordinal_seen`), so it asks for nothing but the
cells of the body's own finish roots, and the unit has a footprint: a count's, and those. -/

@[expose] public section

namespace K5bClosers

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bGeneral K5bOffered K5bExchange K5bUnit K5bPlain K5bWipes
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.State (atOrBelow below)
open K5bWaking (conditionReads)
open K5bTallied (tally Bare Tallying Alone Lone Kept tallyCells tally_held Idles Fits tallied tallied_held)
open K5bFinishing (Last ending tally_finishes)
open K5bSiblings (Ending)

open K5bSiblings (OfLoop)
open K5bSignalled (Rim Brim)
open K5bAccuracy (Wired)

local instance waitsLasting : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v w : UnitKey} {y : ScopeOccurrenceId} {entry : ScopeOccurrence} {o : Occurrence} {body : OccurrenceId} {loop : MultiInstance} {index : Nat} {record : MultiInstanceRecord} {header : Header} {payload : ScopePayload}
  {type_ : String} {q : Own} {e' : Effect} {F W : Foot} {run : State → Outcome} {Holds : State → Prop}

/-- What the search passes is taken. -/
private theorem least_passes (taken : Nat → Bool) : ∀ fuel ordinal p, ordinal ≤ p → p < freeOrdinal.least taken fuel ordinal → taken p = true
  | 0, ordinal, p, low, high => absurd high (Nat.not_lt.mpr (by simpa [freeOrdinal.least] using low))
  | fuel + 1, ordinal, p, low, high => by
    simp only [freeOrdinal.least] at high
    split at high
    · rename_i here
      rcases Nat.eq_or_lt_of_le low with rfl | later
      · exact here
      · exact least_passes taken fuel (ordinal + 1) p later high
    · exact absurd high (Nat.not_lt.mpr low)

/-- **The free ordinal is the least one, whatever else the closure ran**: two states that agree on the roots it numbers find the same. -/
theorem ordinal_seen {key : Nat → Option UnitKey} (apart : ∀ i j k, key i = some k → key j = some k → i = j)
    (same : ∀ n k, key n = some k → (s.queuedSignals.contains k || s.transitions.contains k) = (t.queuedSignals.contains k || t.transitions.contains k)) :
    freeOrdinal t key = freeOrdinal s key := by
  have alike : ∀ n, ((key n).any fun k => s.queuedSignals.contains k || s.transitions.contains k) = (key n).any fun k => t.queuedSignals.contains k || t.transitions.contains k := fun n => by
    cases found : key n with
    | none => rfl
    | some k => exact same n k found
  have freeS := Laws.Step.freeOrdinal_free (state := s) apart
  have freeT := Laws.Step.freeOrdinal_free (state := t) apart
  rcases Nat.lt_trichotomy (freeOrdinal t key) (freeOrdinal s key) with less | same | more
  · have := least_passes _ _ 0 _ (Nat.zero_le _) (show _ < freeOrdinal.least _ _ 0 from less)
    rw [alike, freeT] at this; cases this
  · exact same
  · have := least_passes _ _ 0 _ (Nat.zero_le _) (show _ < freeOrdinal.least _ _ 0 from more)
    rw [← alike, freeS] at this; cases this

/-- The finish roots of a body. -/
def Rooted (body : OccurrenceId) (record : MultiInstanceRecord) (k : UnitKey) : Prop := ∃ n, UnitKey.finishUnit? (record.asRun body).scope (record.asRun body).element n = some k

/-- Two states that agree on a body and its finish roots finish it under one key. -/
theorem finish_seen {writes : List (String × Value)} (stands : s.slots.multiInstanceMap[body]? = some record) (stands' : t.slots.multiInstanceMap[body]? = some record)
    (agree : ∀ k, Rooted body record k → Cell.Agree (.signal k) s t ∧ Cell.Agree (.transition k) s t) :
    finishKey? ctx t (signalWork Registry.hooks ctx (.complete body .outgoing (.values writes) .outward)) = finishKey? ctx s (signalWork Registry.hooks ctx (.complete body .outgoing (.values writes) .outward)) := by
  have ordinal : finishOrdinal t (record.asRun body).scope (record.asRun body).element = finishOrdinal s (record.asRun body).scope (record.asRun body).element :=
    ordinal_seen (fun _ _ _ one two => Laws.State.finishUnit_ordinal one two) fun n k named => by
      obtain ⟨one, two⟩ := agree k ⟨n, named⟩
      simp only [Cell.Agree] at one two
      simp only [Std.ExtTreeMap.contains_eq_isSome_getElem?, one, two]
  unfold finishKey? finishOf?
  simp only [signalWork, stands, stands']
  cases ctx.program.options.branchSchedule with
  | declarationDepthFirst => rfl
  | orderInvariant => simp only [Option.map_some, ordinal]

/-- One cell, once the same signal is queued in both. -/
theorem insert_agree {key : UnitKey} {signal : Signal} (c : Cell) (same : c.Agree s t) : c.Agree { s with queuedSignals := s.queuedSignals.insert key signal } { t with queuedSignals := t.queuedSignals.insert key signal } := by
  cases c with
  | signal k =>
    show (t.queuedSignals.insert key signal)[k]? = (s.queuedSignals.insert key signal)[k]?
    rw [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_insert]; split
    · rfl
    · exact same
  | _ => exact same

theorem insert_other {key : UnitKey} {signal : Signal} (c : Cell) (other : c ≠ .signal key) : c.Agree s { s with queuedSignals := s.queuedSignals.insert key signal } := by
  cases c with
  | signal k =>
    show (s.queuedSignals.insert key signal)[k]? = s.queuedSignals[k]?
    rw [Std.ExtTreeMap.getElem?_insert, if_neg fun same => other (by rw [Std.LawfulEqCmp.eq_of_compare same])]
  | _ => rfl

/-- A body that finishes does so under one of its roots. -/
theorem finishes_root (wired : Wired ctx) {writes : List (String × Value)} (stands : s.slots.multiInstanceMap[body]? = some record) (ran : K5bFinishing.finishes ctx (.complete body .outgoing (.values writes) .outward) s = .ok t) :
    ∃ k, Rooted body record k ∧ finishKey? ctx s (signalWork Registry.hooks ctx (.complete body .outgoing (.values writes) .outward)) = .ok (some k) ∧
      t = { s with queuedSignals := s.queuedSignals.insert k (.complete body .outgoing (.values writes) .outward) } := by
  unfold K5bFinishing.finishes at ran
  cases keyed : finishKey? ctx s (signalWork Registry.hooks ctx (.complete body .outgoing (.values writes) .outward)) with
  | error _ => rw [keyed] at ran; cases ran
  | ok key =>
    rw [keyed] at ran; cases ran
    unfold finishKey? finishOf? at keyed
    simp only [signalWork, stands, wired.stage.invariant, Option.map_some] at keyed
    split at keyed
    · rename_i k named; cases keyed; exact ⟨k, ⟨_, named⟩, rfl, rfl⟩
    · cases keyed

/-- What the last count touches: what any does, and the body's finish roots. -/
def lastCells (ctx : Ctx) (v : UnitKey) (y : ScopeOccurrenceId) (o : Occurrence) (body : OccurrenceId) (record : MultiInstanceRecord) (s : State) : Foot where
  reads c := (tallyCells ctx v y o body s).reads c ∨ ∃ k, Rooted body record k ∧ (c = .signal k ∨ c = .transition k)
  writes c := (tallyCells ctx v y o body s).writes c ∨ ∃ k, Rooted body record k ∧ c = .signal k

/-- **The unit that ends a loop has a footprint.** -/
theorem last_held (wired : Wired ctx) (counted : K5bTallied.Counted ctx o loop body header payload type_) (around : Above y o.scope) (last : Last ctx body o.scope loop index record) (at_ : Tallying ctx v y entry o body loop index record s s) :
    Runs (Tallying ctx v y entry o body loop index record s) (lift (tally ctx v y entry)) (lastCells ctx v y o body record s) s := by
  have seen : ∀ s', Tallying ctx v y entry o body loop index record s s' → (∀ c, (lastCells ctx v y o body record s).reads c → c.Agree s s') →
      (∀ c, ((tallyCells ctx v y o body s).writes c → (c.Scan → c.Agree s s') → c.Agree (tallied ctx v y entry o body index record s) (tallied ctx v y entry o body index record s')) ∧
        (¬ (tallyCells ctx v y o body s).writes c → c.Agree s (tallied ctx v y entry o body index record s) ∧ c.Agree s' (tallied ctx v y entry o body index record s'))) ∧
      ∀ k, Rooted body record k → Cell.Agree (.signal k) (tallied ctx v y entry o body index record s) (tallied ctx v y entry o body index record s') ∧ Cell.Agree (.transition k) (tallied ctx v y entry o body index record s) (tallied ctx v y entry o body index record s') := by
    intro s' held agree
    obtain ⟨_, ran, cells⟩ := (tallied_held around at_).located s' held (fun c read => agree c (.inl read)) _ () rfl
    cases ran
    have carry : ∀ c, (lastCells ctx v y o body record s).reads c → c.Agree (tallied ctx v y entry o body index record s) (tallied ctx v y entry o body index record s') := fun c read => by
      by_cases written : (tallyCells ctx v y o body s).writes c
      · exact (cells c).1 written fun _ => agree c read
      · obtain ⟨one, two⟩ := (cells c).2 written
        exact (one.symm.trans (agree c read)).trans two
    exact ⟨cells, fun k rooted => ⟨carry _ (.inr ⟨k, rooted, .inl rfl⟩), carry _ (.inr ⟨k, rooted, .inr rfl⟩)⟩⟩
  obtain ⟨place, ends⟩ := tally_finishes wired counted at_.idles last at_.stands at_.outside
  have stood := K5bFinishing.tallied_stands (ctx := ctx) (v := v) (y := y) (entry := entry) (o := o) (body := body) (index := index) record s
  refine ⟨fun s' held agree t a ran => ?_, fun s' held agree e failed => ?_⟩
  · obtain ⟨cells, roots⟩ := seen s' held agree
    obtain ⟨place', ends'⟩ := tally_finishes wired counted held.idles last held.stands held.outside
    have stood' := K5bFinishing.tallied_stands (ctx := ctx) (v := v) (y := y) (entry := entry) (o := o) (body := body) (index := index) record s'
    have ran := lift_ok.mp ran
    rw [ends] at ran
    generalize tallied ctx v y entry o body index record s = z at *
    generalize tallied ctx v y entry o body index record s' = z' at *
    cases finished : K5bFinishing.finishes ctx (ending ctx body loop ((Ending.completed none).on index record)) z with
    | error _ => rw [finished] at ran; cases ran
    | ok made =>
      rw [finished] at ran; cases ran
      obtain ⟨k, rooted, keyed, same⟩ := finishes_root wired stood finished
      have keyed' := (finish_seen stood stood' roots).trans keyed
      refine ⟨{ z' with queuedSignals := z'.queuedSignals.insert k (ending ctx body loop ((Ending.completed none).on index record)) }, lift_ok.mpr ?_, fun c => ⟨fun written scans => ?_, fun unwritten => ?_⟩⟩
      · rw [ends']; unfold K5bFinishing.finishes ending; rw [keyed']; rfl
      · rw [same]
        refine insert_agree c ?_
        rcases written with written | ⟨k', rooted', rfl⟩
        · exact (cells c).1 written scans
        · exact (roots k' rooted').1
      · have other : c ≠ .signal k := fun no => unwritten (.inr ⟨k, rooted, no⟩)
        obtain ⟨one, two⟩ := (cells c).2 fun no => unwritten (.inl no)
        rw [same]
        exact ⟨one.trans (insert_other c other), two.trans (insert_other c other)⟩
  · obtain ⟨_, roots⟩ := seen s' held agree
    obtain ⟨place', ends'⟩ := tally_finishes wired counted held.idles last held.stands held.outside
    have stood' := K5bFinishing.tallied_stands (ctx := ctx) (v := v) (y := y) (entry := entry) (o := o) (body := body) (index := index) record s'
    cases made : tally ctx v y entry s' with
    | error e' => exact ⟨e', by unfold lift; rw [made]; rfl⟩
    | ok t =>
      exfalso
      rw [ends'] at made
      unfold lift at failed; rw [ends] at failed
      generalize tallied ctx v y entry o body index record s = z at *
      generalize tallied ctx v y entry o body index record s' = z' at *
      cases finished : K5bFinishing.finishes ctx (ending ctx body loop ((Ending.completed none).on index record)) z' with
      | error _ => rw [finished] at made; cases made
      | ok made' =>
        obtain ⟨k, _, keyed, _⟩ := finishes_root wired stood' finished
        have keyed' := (finish_seen stood stood' roots).symm.trans keyed
        unfold K5bFinishing.finishes ending at failed; rw [keyed'] at failed; cases failed

/-! ## The exchange -/

/-- **The unit touches none of the roots a finish of the body may take.** It is no finish of that body itself, and a finish of another one has other roots. -/
def Unrooted (body : OccurrenceId) (record : MultiInstanceRecord) (W : Foot) : Prop :=
  ∀ k, Rooted body record k → ¬ W.reads (.signal k) ∧ ¬ W.writes (.signal k) ∧ ¬ W.writes (.transition k)

theorem last_leaves (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (counted : K5bTallied.Counted ctx o loop body header payload type_) (last : Last ctx body o.scope loop index record) (whole : Whole ctx s) (pends : Pends ctx v y entry o s) (untokened : s.queuedTokens[v]? = none)
    (at_ : Tallying ctx v y entry o body loop index record s s) (ran : tally ctx v y entry s = .ok t) : Adds (closerOwn o) s t ∧ Whole ctx t ∧ Rested ctx.program t := by
  have less := at_.less
  obtain ⟨place, ends⟩ := tally_finishes wired counted at_.idles last at_.stands at_.outside
  have stood := K5bFinishing.tallied_stands (ctx := ctx) (v := v) (y := y) (entry := entry) (o := o) (body := body) (index := index) record s
  have compact := tallied_compact (ctx := ctx) (v := v) (y := y) (entry := entry) (o := o) (body := body) (index := index) (record := record) pends.closes.rest.compact
  have bound := tallied_bound (ctx := ctx) (v := v) (y := y) (entry := entry) (o := o) (body := body) (index := index) (record := record) whole.bound whole.mixed.placed.1.distinct.scopesKeyed
  have quiet : (tallied ctx v y entry o body index record s).reporting = [] := rfl
  have running := K5bFinishing.tallied_running (ctx := ctx) (v := v) (y := y) (entry := entry) (o := o) (body := body) (index := index) record s
  have made := ran
  rw [ends] at made
  generalize tallied ctx v y entry o body index record s = z at *
  cases finished : K5bFinishing.finishes ctx (ending ctx body loop ((Ending.completed none).on index record)) z with
  | error _ => rw [finished] at made; cases made
  | ok made' =>
    rw [finished] at made; cases made
    obtain ⟨k, _, _, same⟩ := finishes_root wired stood finished
    have compact' : Compact t := same ▸ ⟨compact.1, compact.2, compact.3, compact.4, compact.5, compact.6⟩
    have bound' : VarsBound t := same ▸ bound.frame rfl rfl
    have quiet' : t.reporting = [] := same ▸ quiet
    have running' : runningOf t = (.ofRoot .seed, 0, [], [], [], [], {}) := same ▸ running
    have less' : K5bTallied.Less s t := same ▸ ⟨less.scopes, less.records, less.items, less.tokens, less.parked, less.held, less.retained, less.runs, less.bodies⟩
    have whole' := closer_whole wired asked whole pends untokened bound' ran
    exact ⟨{
      compact := compact', quiet := quiet', running := running', bound := fun _ => bound'
      runless := fun none_ => Std.ExtTreeMap.ext_getElem? fun key => by
        cases found : t.slots.compensation.runMap[key]? with
        | none => simp
        | some run => have := less'.runs key run found; rw [none_] at this; simp at this
      items := fun key item found => .inl ⟨_, less'.items _ _ found, rfl⟩
      records := fun id r found => .inl ⟨r, less'.records _ _ found⟩
      scopes := fun y e found => .inl (less'.scopes _ _ found)
      steady := fun y e found => .inl (less'.scopes _ _ found)
      held := fun id e found => .inl ⟨e, less'.held _ _ found⟩
      parked := fun id flow found => .inl ⟨flow, less'.parked _ _ found⟩
      tokens := fun unit token found => .inl (less'.tokens _ _ found)
      retained := fun issue r found => .inl ⟨r, less'.retained _ _ found, rfl⟩
      bodies := fun id run found => .inl (less'.bodies id run found) }, whole', ⟨whole'.mixed.placed.1, compact', quiet', running'⟩⟩

section
variable (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (rest : Rested ctx.program s) (counted : K5bTallied.Counted ctx o loop body header payload type_) (last : Last ctx body o.scope loop index record) (a : Ends' ctx v y entry o body loop index record s)
  (b : Neighbour ctx w q e' F W run Holds s) (outside : Outside s o body q W) (unrelated : Unrelated v w) (unrooted : Unrooted body record W)
include wired asked whole rest counted last a b outside unrelated unrooted

theorem lasting_parts : ((∀ c, (lastCells ctx v y o body record s).writes c → c ≠ .running → ¬ W.reads c ∧ (¬ c.Scan → ¬ W.writes c)) ∧ ∀ c, W.writes c → c ≠ .running → ¬ (lastCells ctx v y o body record s).reads c) ∧
    (∀ t, tally ctx v y entry s = .ok t → Rested ctx.program t ∧ Holds t ∧ ∀ z, run t = .ok z → Rested ctx.program z) ∧
      ∀ u, run s = .ok u → Rested ctx.program u ∧ Tallying ctx v y entry o body loop index record s u ∧ ∀ z, tally ctx v y entry u = .ok z → Rested ctx.program z := by
  obtain ⟨counts, counts'⟩ := tally_apart asked whole rest a outside b.tells unrelated
  have cells : (∀ c, (lastCells ctx v y o body record s).writes c → c ≠ .running → ¬ W.reads c ∧ (¬ c.Scan → ¬ W.writes c)) ∧ ∀ c, W.writes c → c ≠ .running → ¬ (lastCells ctx v y o body record s).reads c := by
    refine ⟨fun c written own => ?_, fun c written own read => ?_⟩
    · rcases written with written | ⟨k, rooted, rfl⟩
      · exact counts c written own
      · exact ⟨(unrooted k rooted).1, fun _ => (unrooted k rooted).2.1⟩
    · rcases read with read | ⟨k, rooted, rfl | rfl⟩
      · exact counts' c written own read
      · exact (unrooted k rooted).2.1 written
      · exact (unrooted k rooted).2.2 written
  have closes := a.closes rest whole.bound
  have waits : ∀ item : OpenItem, s.openItems[item.id]? = some item → (closerOwn o).acts = some item.id.occurrence → item.attachedTo = none := fun item stood acts => absurd (Option.some.inj acts).symm (closes.waits _ item stood).1
  refine ⟨cells, fun t ran => ?_, fun u ran => ?_⟩
  · obtain ⟨adds, whole', rest'⟩ := last_leaves wired asked counted last whole (a.pends rest whole.bound) a.untokened a.tallying ran
    obtain ⟨_, _, agree⟩ := (last_held wired counted a.around last a.tallying).located s a.tallying (fun c _ => .refl c s) t () (lift_ok.mpr ran)
    exact ⟨rest', b.lasts (closerOwn o) t outside.sep waits adds whole' fun c read own => ((agree c).2 fun written => (cells.1 c written own).1 read).1⟩
  · have rest' := b.rested ran
    have apart : Apart' (closerEffect o []) e' := closer_calm b.tells outside.sep
    obtain ⟨_, two⟩ := mixed_apart closes b.tells outside.sep unrelated whole.called (free_of asked whole) a.unheld a.untokened apart
    obtain ⟨_, two'⟩ := count_apart rest a outside b.tells unrelated
    obtain ⟨pends, untokened, held, own⟩ := a.lasts asked whole rest outside b.tells (b.adds u ran) (b.whole u ran) rest'
      (fun {c} read own => b.still ran fun written => two c (b.writes c written) own read)
      (fun {c} read => b.still ran fun written => two' c (b.writes c written) (fun no => by subst no; rcases read with kept | no | no <;> first | cases kept | cases no) read)
    exact ⟨rest', held, fun z ran' => (last_leaves wired asked counted last (b.whole u ran) pends untokened own ran').2.2⟩

/-- **The end of a loop's last instance, then a unit outside the loop.** -/
theorem last_neighbour_meet {z : State} (ran : tally ctx v y entry s = .ok t) (ran' : run t = .ok z) : ∃ u, run s = .ok u ∧ tally ctx v y entry u = .ok z := by
  obtain ⟨⟨cells, cells'⟩, afterA, afterB⟩ := lasting_parts wired asked whole rest counted last a b outside unrelated unrooted
  obtain ⟨u, one, two⟩ := units_meet (a := ()) (b := ()) (lift_ok.mpr ran) (lift_ok.mpr ran') (last_held wired counted a.around last a.tallying) b.runs a.tallying b.holds (afterA t ran).2.1 (fun u _ made => (afterB u (lift_ok.mp made)).2.1)
    rest (afterA t ran).1 (fun u _ made => (afterB u (lift_ok.mp made)).1) (fun z _ made => (afterA t ran).2.2 z (lift_ok.mp made)) (fun u _ z _ made then_ => (afterB u (lift_ok.mp made)).2.2 z (lift_ok.mp then_))
    (fun c written own => ⟨fun read => (cells c written own).1 (b.reads c read), fun keyed written' => (cells c written own).2 keyed (b.writes c written')⟩) fun c written own => cells' c (b.writes c written) own
  exact ⟨u, (lift_ok (a := ())).mp one, (lift_ok (a := ())).mp two⟩

/-- **The unit, then the end of the last instance.** -/
theorem neighbour_last_meet {z : State} (ran : run s = .ok t) (ran' : tally ctx v y entry t = .ok z) : ∃ u, tally ctx v y entry s = .ok u ∧ run u = .ok z := by
  obtain ⟨⟨cells, cells'⟩, afterA, afterB⟩ := lasting_parts wired asked whole rest counted last a b outside unrelated unrooted
  obtain ⟨u, one, two⟩ := units_meet (a := ()) (b := ()) (lift_ok.mpr ran) (lift_ok.mpr ran') b.runs (last_held wired counted a.around last a.tallying) b.holds a.tallying (afterB t ran).2.1 (fun u _ made => (afterA u (lift_ok.mp made)).2.1)
    rest (afterB t ran).1 (fun u _ made => (afterA u (lift_ok.mp made)).1) (fun z _ made => (afterB t ran).2.2 z (lift_ok.mp made)) (fun u _ z _ made then_ => (afterA u (lift_ok.mp made)).2.2 z (lift_ok.mp then_))
    (fun c written own => ⟨cells' c (b.writes c written) own, fun keyed written' => (cells c written' own).2 keyed (b.writes c written)⟩) fun c written own read => (cells c written own).1 (b.reads c read)
  exact ⟨u, (lift_ok (a := ())).mp one, (lift_ok (a := ())).mp two⟩
end

end K5bClosers

#print axioms K5bClosers.finish_seen
#print axioms K5bClosers.last_held
#print axioms K5bClosers.last_neighbour_meet
#print axioms K5bClosers.neighbour_last_meet
