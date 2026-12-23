module
public import Kernel.Proofs.Concurrency.Schedules
public import Kernel.Laws.Subscriptions
import all Kernel.Proofs.Concurrency.Schedules

/-! Row Q3, first step: the accuracy invariant for the schedule the proof runs on. `AccurateBeside` (`Accuracy.lean`) says
where the fire that withdraws a stale item stands, and rules out a second unit of `enabledUnits`; the general schedule
also offers a group root that is the breadth minimum, beside a draining batch, which it does not rule out. The clause
that no group root is queued does. -/

@[expose] public section
namespace K5bAlong
open Kernel Kernel.Laws.State Kernel.Step Kernel.Laws.Step Kernel.Proofs.Concurrency.Schedules

variable {s : State}

/-- Where stale items may stand for the general schedule: the withdrawing fire's batch drains or is the only one queued, and
no group root is queued. `Fine` is an item's accuracy, `dooms key item` that the signal under `key` withdraws it. -/
def Beside (s : State) (d : Option UnitKey) (Fine : OpenItem → Prop) (dooms : UnitKey → OpenItem → Prop) : Prop :=
  ∀ item ∈ itemList s.openItems, Fine item ∨ ((∀ (key : UnitKey) signal, s.queuedSignals[key]? = some signal → groupRoot key = false) ∧
    ∃ (key : UnitKey) (signal : Signal), s.queuedSignals[key]? = some signal ∧ dooms key item ∧
      (d = some (batchOf key) ∨ ∀ other signal, s.queuedSignals[other]? = some signal → batchOf other = batchOf key))

/-- Without a queued group root the general schedule offers what `enabledUnits` offers. -/
theorem fixed_plain {d : Option UnitKey} {idle : List ScopeOccurrence}
    (none_ : ∀ (key : UnitKey) signal, s.queuedSignals[key]? = some signal → groupRoot key = false) :
    enabledFixed s d idle = enabledUnits s d idle := by
  unfold enabledFixed rootFirst
  split
  · rename_i found
    rw [none_ _ _ (firstBreadth_mem found)]; simp
  · simp

/-- With no group root queued, and one batch draining or alone, the general schedule offers one unit at most. -/
theorem single {d : Option UnitKey} {idle : List ScopeOccurrence}
    (none_ : ∀ (key : UnitKey) signal, s.queuedSignals[key]? = some signal → groupRoot key = false) {key : UnitKey} {signal : Signal}
    (queued : s.queuedSignals[key]? = some signal)
    (where_ : d = some (batchOf key) ∨ ∀ other signal, s.queuedSignals[other]? = some signal → batchOf other = batchOf key) {a b : Enabled}
    (one : a ∈ enabledFixed s d idle) (two : b ∈ enabledFixed s d idle) : a = b := by
  rw [fixed_plain none_] at one two
  obtain ⟨heads, -, drained⟩ := enabled_heads (d := d) (idle := idle) queued
  have batch : ∀ e ∈ enabledUnits s d idle, ∃ p ∈ headsOf s, e = .signal p.1 p.2 (batchOf p.1) ∧ batchOf p.1 = batchOf key := by
    intro e member
    rcases where_ with drains | only
    · exact drained drains e member
    · obtain ⟨p, head, rfl⟩ := heads e member
      exact ⟨p, head, rfl, only _ _ (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp ((headsOf_spec s).within _ head))⟩
  obtain ⟨p, pIn, rfl, pBatch⟩ := batch a one
  obtain ⟨q, qIn, rfl, qBatch⟩ := batch b two
  have spec := headsOf_spec s
  have pq : p.1 = q.1 := Classical.byContradiction fun apart => by
    rcases Laws.State.UnitKey.breadth_total apart with lt | lt
    · exact spec.least q qIn p (spec.within _ pIn) (pBatch.trans qBatch.symm) lt
    · exact spec.least p pIn q (spec.within _ qIn) (qBatch.trans pBatch.symm) lt
  have p' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (spec.within _ pIn)
  have q' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (spec.within _ qIn)
  rw [pq, q'] at p'
  rw [Prod.ext pq (Option.some.inj p').symm]

/-- **Where the general schedule offers two different units, every item is accurate.** -/
theorem fine_beside {d : Option UnitKey} {idle : List ScopeOccurrence} {Fine : OpenItem → Prop}
    {dooms : UnitKey → OpenItem → Prop} (invariant : Beside s d Fine dooms) {a b : Enabled}
    (one : a ∈ enabledFixed s d idle) (two : b ∈ enabledFixed s d idle) (differ : a ≠ b) :
    ∀ item ∈ itemList s.openItems, Fine item := fun item inside =>
  (invariant item inside).resolve_right fun ⟨none_, _, _, queued, _, where_⟩ => differ (single none_ queued where_ one two)

end K5bAlong
#print axioms K5bAlong.fine_beside
