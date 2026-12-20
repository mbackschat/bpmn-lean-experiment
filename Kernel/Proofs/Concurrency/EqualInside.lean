module

public import Kernel.Proofs.Concurrency.EqualWriter
public import Kernel.Laws.State.Removal
import all Kernel.State
import all Kernel.State.Tree
import all Kernel.State.Busy
import all Kernel.State.Slots
import all Kernel.State.Removal

/-! # Spike: clearing a scope occurrence is local

What lies within a scope occurrence is one key range of each map (`SameInside`), and clearing it reads that and its own cells.
One fact for every unit that clears: no construct is named. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Laws.State
open Kernel.State (atOrBelow below)

variable {le : Issue → Issue → Bool}

/-! ## What lies within -/

/-- `t` holds within `base` what `s` holds there. -/
structure SameInside (base : ScopeOccurrenceId) (s t : State) : Prop where
  scopes : ∀ x, atOrBelow base x = true → t.scopeMap[x]? = s.scopeMap[x]?
  records : ∀ id : OccurrenceId, atOrBelow base id.scope = true → t.occurrenceMap[id]? = s.occurrenceMap[id]?
  items : ∀ key : ItemKey, atOrBelow base key.occurrence.scope = true → t.openItems[key]? = s.openItems[key]?
  tokens : ∀ (unit : UnitKey) (token : Token), atOrBelow base token.busyScope = true →
    (t.queuedTokens[unit]? = some token ↔ s.queuedTokens[unit]? = some token)
  parked : ∀ id : OccurrenceId, atOrBelow base id.scope = true → t.slots.parkedMap[id]? = s.slots.parkedMap[id]?
  held : ∀ id : OccurrenceId, atOrBelow base id.scope = true → t.slots.heldMap[id]? = s.slots.heldMap[id]?
  runs : ∀ key : RunKey, atOrBelow base key.scope = true → t.slots.compensation.runMap[key]? = s.slots.compensation.runMap[key]?
  retained : ∀ (issue : Issue) (record : Compensable), atOrBelow base record.scope = true →
    (t.slots.compensation.retained[issue]? = some record ↔ s.slots.compensation.retained[issue]? = some record)
  bodies : ∀ (id : OccurrenceId) (run : MultiInstanceRecord), atOrBelow base run.scope = true →
    (t.slots.multiInstanceMap[id]? = some run ↔ s.slots.multiInstanceMap[id]? = some run)

theorem SameInside.refl (base : ScopeOccurrenceId) (s : State) : SameInside base s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => .rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => .rfl, fun _ _ _ => .rfl⟩

theorem SameInside.trans {base : ScopeOccurrenceId} {s t u : State} (one : SameInside base s t) (two : SameInside base t u) : SameInside base s u :=
  ⟨fun x h => (two.scopes x h).trans (one.scopes x h), fun x h => (two.records x h).trans (one.records x h),
    fun x h => (two.items x h).trans (one.items x h), fun u x h => (two.tokens u x h).trans (one.tokens u x h),
    fun x h => (two.parked x h).trans (one.parked x h), fun x h => (two.held x h).trans (one.held x h),
    fun x h => (two.runs x h).trans (one.runs x h), fun u x h => (two.retained u x h).trans (one.retained u x h),
    fun u x h => (two.bodies u x h).trans (one.bodies u x h)⟩

section Ranges

variable {κ ν : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ]

theorem range_list {m m' : TreeMap κ ν compare} {p : κ → Bool} (same : ∀ k, p k = true → m'[k]? = m[k]?) :
    m'.toList.filter (fun e => p e.1) = m.toList.filter (fun e => p e.1) := by
  have maps : (m'.filter fun k _ => p k) = m.filter fun k _ => p k := Std.ExtTreeMap.ext_getElem? fun k => by
    rw [Std.ExtTreeMap.getElem?_filter', Std.ExtTreeMap.getElem?_filter']
    by_cases h : p k = true
    · rw [same k h]
    · cases m'[k]? <;> cases m[k]? <;> simp [h]
  have lists : ∀ m : TreeMap κ ν compare, (m.filter fun k _ => p k).toList = m.toList.filter (fun e => p e.1) := fun m => Std.ExtTreeMap.toList_filter
  rw [← lists, ← lists, maps]

theorem rangeKeys_same {m m' : TreeMap κ ν compare} {anchor : κ} {p : κ → Bool} (interval : Range.Interval anchor p)
    (same : ∀ k, p k = true → m'[k]? = m[k]?) : rangeKeys m' anchor p = rangeKeys m anchor p := by
  rw [Range.rangeKeys_eq_filter _ interval, Range.rangeKeys_eq_filter _ interval, List.filter_map, List.filter_map]
  exact congrArg _ (range_list same)

theorem rangeValues_same {m m' : TreeMap κ ν compare} {anchor : κ} {p : κ → Bool} (interval : Range.Interval anchor p)
    (same : ∀ k, p k = true → m'[k]? = m[k]?) : rangeValues m' anchor p = rangeValues m anchor p := by
  rw [Range.rangeValues_eq_filter _ interval, Range.rangeValues_eq_filter _ interval]
  exact congrArg _ (range_list same)

theorem mem_rangeKeys {m : TreeMap κ ν compare} {anchor : κ} {p : κ → Bool} (interval : Range.Interval anchor p) {k : κ}
    (inside : k ∈ rangeKeys m anchor p) : p k = true := by
  rw [Range.rangeKeys_eq_filter _ interval] at inside
  exact (List.mem_filter.mp inside).2

end Ranges

theorem atOrBelow_below {base x : ScopeOccurrenceId} (inside : below base.segments x.segments = true) : atOrBelow base x = true := by
  simp [atOrBelow_def, inside]

theorem atOrBelow_suffix {base x : ScopeOccurrenceId} : atOrBelow base x = true ↔ base.segments <:+ x.segments := by
  rw [atOrBelow_iff, RangeScopes.InRange, List.reverse_prefix]

section Same

variable {base : ScopeOccurrenceId} {s t : State} (same : SameInside base s t)
include same

theorem SameInside.nestedKeys : t.nestedKeys base = s.nestedKeys base := by
  rw [nestedKeys_eq, nestedKeys_eq]
  exact rangeKeys_same (RangeScopes.below_interval base) fun x inside => same.scopes x (atOrBelow_below inside)

theorem SameInside.ranks : ∀ inner, base.segments <:+ inner → t.ranks base.segments inner = s.ranks base.segments inner
  | [], _ => by simp [State.ranks]
  | segment :: rest, suffix => by
    unfold State.ranks
    split
    · rfl
    · rename_i apart
      have inner : base.segments <:+ rest := by
        rcases List.suffix_cons_iff.mp suffix with equal | inner
        · exact absurd (by simp [equal]) apart
        · exact inner
      have found := same.scopes (.ofSegments (segment :: rest)) (atOrBelow_suffix.mpr (by rw [ScopeOccurrenceId.ofSegments_segments]; exact suffix))
      rw [SameInside.ranks rest inner]
      simp only [State.scopeOf?, found]

theorem SameInside.subtree : t.subtree le base = s.subtree le base := by
  have pairs : (t.nestedKeys base).map (fun key => (t.ranks base.segments key.segments, key)) =
      (s.nestedKeys base).map fun key => (s.ranks base.segments key.segments, key) := by
    rw [same.nestedKeys]
    refine List.map_congr_left fun x inside => ?_
    rw [same.ranks _ ((RangeScopes.below_iff _ _).mp ((mem_nestedKeys s base x).mp inside).2).1]
  simp only [State.subtree, pairs]

theorem SameInside.insideHas : t.insideHas base = s.insideHas base := by
  rw [insideHas_fun t (fun _ _ => true) base, insideHas_fun s (fun _ _ => true) base, same.subtree]

theorem SameInside.scopesBelow : t.scopesBelow base = s.scopesBelow base := by
  rw [scopesBelow_def, scopesBelow_def]
  exact rangeValues_same (RangeScopes.below_interval base) fun x inside => same.scopes x (atOrBelow_below inside)

theorem SameInside.calledBelow : t.calledBelow base = s.calledBelow base := by
  simp only [State.calledBelow, same.scopesBelow]

theorem SameInside.occurrencesWithin : t.occurrencesWithin base = s.occurrencesWithin base := by
  rw [occurrencesWithin_def, occurrencesWithin_def]
  exact rangeValues_same (occurrenceWithin_interval base) fun x inside => same.records x inside

theorem SameInside.clearedOccurrences (keep : List OccurrenceId) : t.clearedOccurrences le base keep = s.clearedOccurrences le base keep := by
  rw [clearedOccurrences_def, clearedOccurrences_def, same.subtree]
  refine flatMap_same _ fun current inside => ?_
  have within := subtree_atOrBelow (List.mem_reverse.mp inside)
  rw [occurrencesAt_def, occurrencesAt_def, rangeValues_same (occurrenceAt_interval current) fun x here => same.records x (by
    rw [show x.scope = current by simpa using here]; exact within)]

theorem SameInside.clearedItems (keep : List OccurrenceId) : t.clearedItems base keep = s.clearedItems base keep := by
  rw [clearedItems_def, clearedItems_def, itemsWithin_def, itemsWithin_def, same.insideHas,
    rangeValues_same (itemWithin_interval base) fun x inside => same.items x inside]

theorem SameInside.parkedWithin : t.parkedWithin base = s.parkedWithin base := by
  rw [parkedWithin_def, parkedWithin_def, rangeKeys_same (occurrenceWithin_interval base) fun x inside => same.parked x inside]
  exact filterMap_same _ fun x inside => by rw [same.parked x (mem_rangeKeys (occurrenceWithin_interval base) inside)]

theorem SameInside.heldWithin : t.heldWithin base = s.heldWithin base := by
  rw [heldWithin_def, heldWithin_def, rangeKeys_same (occurrenceWithin_interval base) fun x inside => same.held x inside]
  exact filterMap_same _ fun x inside => by rw [same.held x (mem_rangeKeys (occurrenceWithin_interval base) inside)]

end Same

end Kernel.Proofs.Concurrency.Equal
