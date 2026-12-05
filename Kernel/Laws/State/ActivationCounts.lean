module

public import Kernel.State

/-! # Laws of the kernel state: the activation counters

The activation counters (R8, DC24) are a map keyed by process instance, element and role (`State.activations`), so one
instance's counters form one key range. The counter laws read them as records in key order (`State.counts`), as the
invariant's clauses on them do (`ActivationsKeyed`, `Counted`, `Kernel.Laws.State.Invariant`). Nothing executable imports
this module.
-/

@[expose] public section

namespace Kernel.Laws.State

open Kernel

/-- One activation counter as a record (R8: per process instance, element and role), as the counter laws read it. -/
structure _root_.Kernel.ActivationCount where
  processInstance : InstanceName
  element : ElementId
  role : ActivationRole
  count : Nat

/-- The activation counters as records, in their slots' key order: the view the counter laws read (`State.activations`). -/
def _root_.Kernel.State.counts (s : State) : List ActivationCount :=
  s.activations.toList.map fun entry =>
    { processInstance := entry.1.processInstance, element := entry.1.element, role := entry.1.role, count := entry.2 }

/-- A counter record is in the view exactly when its slot holds its count. -/
theorem mem_counts {s : State} {count : ActivationCount} :
    count ∈ s.counts ↔
      s.activations[({ processInstance := count.processInstance, element := count.element, role := count.role } : ActivationSlot)]? =
        some count.count := by
  obtain ⟨processInstance, element, role, n⟩ := count
  simp only [State.counts, List.mem_map, Prod.exists]
  constructor
  · rintro ⟨slot, m, member, same⟩
    cases same
    exact Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp member
  · intro found
    exact ⟨_, _, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr found, rfl⟩

/-- Two counter records of the view with one slot are one. -/
theorem counts_keys (s : State) : (s.counts.map fun count => (count.processInstance, count.element, count.role)).Nodup := by
  simp only [State.counts, List.map_map]
  refine (List.pairwise_map.mpr ?_)
  refine (Std.ExtTreeMap.distinct_keys_toList (t := s.activations)).imp fun {a b} apart same => apart ?_
  obtain ⟨⟨pa, ea, ra⟩, _⟩ := a
  obtain ⟨⟨pb, eb, rb⟩, _⟩ := b
  simp only [Function.comp, Prod.mk.injEq] at same
  obtain ⟨rfl, rfl, rfl⟩ := same
  exact Std.ReflCmp.compare_self

/-- Each activation counter at least 1 once recorded (R8): one per process instance, element and role by its key. -/
structure ActivationsKeyed (s : State) : Prop where
  positive : ∀ count ∈ s.counts, 0 < count.count
  /-- Only a commit writes a counter, under the name it resolved (KD5). -/
  resolved : ∀ count ∈ s.counts, count.processInstance.unresolved = false

/-- The activation of `key` was issued: a committed one by its counter (the counter of its process instance, element
and role has reached it), a pending one in the issue table, under its key's slot (K12g). -/
def Counted (s : State) (key : OccurrenceKey) : Prop :=
  match key.activation with
  | .committed n => ∃ count ∈ s.counts, count.processInstance = key.processInstanceId ∧ count.element = key.element ∧
      count.role = key.role ∧ n ≤ count.count
  | .fresh unit index => s.issued[Issue.fresh unit index]? =
      some (.activation { processInstance := key.processInstanceId, element := key.element, role := key.role })

/-- The view of counters filtered by `f`: the records `f` keeps. -/
theorem mem_counts_filter {s t : State} {f : ActivationSlot → Nat → Bool} (same : t.activations = s.activations.filter f)
    {count : ActivationCount} :
    count ∈ t.counts ↔ count ∈ s.counts ∧ f ⟨count.processInstance, count.element, count.role⟩ count.count = true := by
  rw [mem_counts, mem_counts, same, Std.ExtTreeMap.getElem?_filter']
  cases s.activations[({ processInstance := count.processInstance, element := count.element, role := count.role } : ActivationSlot)]? with
  | none => simp
  | some n =>
    simp only [Option.filter, Option.some.injEq]
    split <;> rename_i kept <;> constructor
    · intro same; cases same; exact ⟨rfl, kept⟩
    · intro both; rw [both.1]
    · intro none; cases none
    · intro both; rw [← both.1] at both; exact absurd both.2 (by simp [kept])

/-- `ActivationsKeyed` read off the counter map: every slot's count is positive and its process instance resolved. -/
theorem ActivationsKeyed.iff {s : State} : ActivationsKeyed s ↔
    ∀ (slot : ActivationSlot) n, s.activations[slot]? = some n → 0 < n ∧ slot.processInstance.unresolved = false := by
  constructor
  · intro keyed slot n found
    have member : (⟨slot.processInstance, slot.element, slot.role, n⟩ : ActivationCount) ∈ s.counts := mem_counts.mpr found
    exact ⟨keyed.positive _ member, keyed.resolved _ member⟩
  · intro held
    exact ⟨fun _ member => (held _ _ (mem_counts.mp member)).1, fun _ member => (held _ _ (mem_counts.mp member)).2⟩

/-- Two states with one counter map have one counter view. -/
theorem counts_congr {s t : State} (same : t.activations = s.activations) : t.counts = s.counts := by
  simp [State.counts, same]

/-- `ActivationsKeyed` holds of a state with the counters of one that keeps it. -/
theorem ActivationsKeyed.congr {s t : State} (keyed : ActivationsKeyed s) (same : t.activations = s.activations) :
    ActivationsKeyed t := by
  exact ⟨counts_congr same ▸ keyed.positive, counts_congr same ▸ keyed.resolved⟩

end Kernel.Laws.State
