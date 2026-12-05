module

public import Kernel.Laws.Step.Commit
import Kernel.Laws.State

/-! # Laws of the step function: the commit's prune of the counters the closure left

The commit keeps the activation counters of every process instance the committed state still names and prunes those of
the instances the closure left (DC24): for each name a writer recorded leaving (`State.leftInstances`) that the state no
longer names (`Step.instanceLive`), its counters as the one key range they form (`Step.pruneLeft`). What the prune keeps
is some of the counters, each unchanged (`pruneLeft_sub`), and every counter of a live instance (`pruneLeft_live`).
Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.Step

open Kernel Kernel.Step Kernel.Laws.State

/-- The counters of one process instance form one key interval with the instance's least slot (`ActivationSlot`'s order
compares the process instance first), so the commit's prune cuts them by key range (`Step.pruneLeft`). -/
theorem instance_interval (name : InstanceName) :
    Range.Interval ({ processInstance := name, element := ⟨""⟩, role := .element } : ActivationSlot)
      (·.processInstance == name) := by
  have first : ∀ x y : ActivationSlot, compare x y ≠ .gt → compare x.processInstance y.processInstance ≠ .gt := by
    intro x y below over
    apply below
    show compareLex (compareOn (·.processInstance)) _ x y = .gt
    simp only [compareLex, compareOn, over]
    rfl
  intro a b c ina inc ab bc
  have named : ∀ x : ActivationSlot, (x = { processInstance := name, element := ⟨""⟩, role := .element } ∨
      (x.processInstance == name) = true) → x.processInstance = name := by
    rintro x (rfl | same)
    · rfl
    · simpa using same
  have lower := first a b ab
  have upper := first b c bc
  rw [named a ina] at lower
  rw [named c inc] at upper
  refine .inr (beq_iff_eq.mpr (Std.LawfulEqOrd.eq_of_compare ?_).symm)
  cases h : compare name b.processInstance with
  | lt =>
    exact absurd (by rw [Std.OrientedCmp.eq_swap (cmp := (compare : InstanceName → InstanceName → Ordering)), h]; rfl) upper
  | eq => rfl
  | gt => exact absurd h lower

/-- A counter the prune keeps is one the closure left, unchanged. -/
theorem pruneLeft_sub {state : State} {slot : ActivationSlot} {n : Nat} (found : (pruneLeft state)[slot]? = some n) :
    state.activations[slot]? = some n := by
  rw [pruneLeft_eq] at found
  suffices kept : ∀ (l : List (InstanceName × Unit)) (counters : TreeMap ActivationSlot Nat compare),
      (l.foldl (pruneStep state) counters)[slot]? = some n → counters[slot]? = some n from kept _ _ found
  intro l
  induction l with
  | nil => exact fun _ => id
  | cons left rest ih =>
    intro counters cut
    have step := ih _ cut
    unfold pruneStep at step
    split at step
    · exact step
    · rw [Range.eraseRange_getElem? _ (instance_interval left.1)] at step
      split at step
      · cases step
      · exact step

/-- The prune keeps every counter of a process instance the state still names. -/
theorem pruneLeft_live {state : State} {slot : ActivationSlot} (live : instanceLive state slot.processInstance = true) :
    (pruneLeft state)[slot]? = state.activations[slot]? := by
  rw [pruneLeft_eq]
  suffices kept : ∀ (l : List (InstanceName × Unit)) (counters : TreeMap ActivationSlot Nat compare),
      (l.foldl (pruneStep state) counters)[slot]? = counters[slot]? from kept _ _
  intro l
  induction l with
  | nil => exact fun _ => rfl
  | cons left rest ih =>
    intro counters
    rw [List.foldl_cons, ih]
    unfold pruneStep
    split
    · rfl
    · rename_i dead
      rw [Range.eraseRange_getElem? _ (instance_interval left.1)]
      split
      · rename_i hit
        have same : slot.processInstance = left.1 := beq_iff_eq.mp hit
        exact absurd (same ▸ live) dead
      · rfl

/-- The prune lowers no counter: each it keeps, it keeps unchanged. -/
theorem pruneLeft_activationCount (state : State) (slot : ActivationSlot) :
    (pruneLeft state).getD slot 0 ≤ state.activationCount slot := by
  simp only [Laws.State.activationCount_def, Std.ExtTreeMap.getD_eq_getD_getElem?]
  cases found : (pruneLeft state)[slot]? with
  | none => simp
  | some n => rw [pruneLeft_sub found]; simp

end Kernel.Laws.Step
