module

public import Kernel.Laws.State.Range
public import Kernel.Laws.State.Issue
public import Kernel.Laws.State.Tree

/-! # Laws of removal by key range: the scope tree

The keys within a scope occurrence `P` (those whose segments end in `P`'s: `InRange`) form one interval of the key order
of every scope-led family (KD1), in either orientation of that order (`Kernel.State.KeyOrder`): every lemma here cases on
`keyOrderOpposite` rather than reading its value (`range_convex`, `range_end`). Spike T66's characterization, ported to
the oriented orders. Over it, the scope tree's read of the keys below `P` (`State.nestedKeys`) is the filter of the keys
(`mem_nestedKeys`); `Kernel.Laws.State.Subtree` reads it, under the keyed invariant, as the standing scope occurrences
strictly below `P` (`mem_subtree_scopes`, `RangeScopes.nested_contains`), which `Kernel.Laws.State.Removal` reads as one
range removal anchored at `P`; the ordinal counters of one parent are one range as well (`slot_interval`). Nothing
executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State.RangeScopes

open Kernel Kernel.Laws.State.Range

/-! ## The range characterization (spike T66, oriented) -/

/-- `key` lies within `scope` (itself or below it): `scope`'s segments, outermost first, are a prefix of `key`'s. -/
def InRange (scope key : ScopeOccurrenceId) : Prop := scope.segments.reverse <+: key.segments.reverse

theorem compare_scope (a b : ScopeOccurrenceId) :
    compare a b = orientKeyOrder (compare a.segments.reverse b.segments.reverse) :=
  Laws.State.ScopeOccurrenceId.compare_oriented a b

/-- `State.below` is the proper-suffix relation of the innermost-first segments. -/
theorem below_iff (outer : List ScopeSegment) :
    ∀ inner, State.below outer inner = true ↔ outer <:+ inner ∧ outer.length < inner.length
  | [] => by simp [below_nil]
  | s :: rest => by
    simp only [below_cons, Bool.or_eq_true, beq_iff_eq, below_iff outer rest, List.suffix_cons_iff,
      List.length_cons]
    constructor
    · rintro (rfl | ⟨h, lt⟩)
      · exact ⟨Or.inr (List.suffix_refl _), by omega⟩
      · exact ⟨Or.inr h, by omega⟩
    · rintro ⟨rfl | h, lt⟩
      · simp at lt
      · by_cases e : rest = outer
        · exact Or.inl e
        · right
          refine ⟨h, ?_⟩
          rcases Nat.lt_or_eq_of_le h.length_le with l | l
          · exact l
          · exact absurd (h.eq_of_length l).symm e

/-- A key is the anchor or strictly below it exactly when it lies within it. -/
theorem region_iff (P x : ScopeOccurrenceId) :
    (x = P ∨ State.below P.segments x.segments = true) ↔ InRange P x := by
  unfold InRange
  rw [List.reverse_prefix, below_iff]
  constructor
  · rintro (rfl | ⟨h, _⟩)
    · exact List.suffix_refl _
    · exact h
  · intro h
    rcases Nat.lt_or_eq_of_le h.length_le with l | l
    · exact Or.inr ⟨h, l⟩
    · exact Or.inl (Laws.State.ScopeOccurrenceId.ext (h.eq_of_length l).symm)

/-- Two elements neither above the other are equal. -/
theorem eq_of_le_le {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] {x y : α}
    (hxy : compare x y ≠ .gt) (hyx : compare y x ≠ .gt) : x = y := by
  apply Std.LawfulEqCmp.eq_of_compare (cmp := compare)
  rw [Std.OrientedCmp.eq_swap (cmp := compare) (a := y) (b := x)] at hyx
  cases h : compare x y <;> simp_all [Ordering.swap]

/-- Lexicographic order: a list between two lists that share a prefix shares it. -/
theorem prefix_between {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] :
    ∀ (p a b c : List α), p <+: a → p <+: c → compare a b ≠ .gt → compare b c ≠ .gt → p <+: b
  | [], _, _, _, _, _, _, _ => List.nil_prefix
  | x :: p, a, b, c, ha, hc, hab, hbc => by
    obtain ⟨ta, rfl⟩ := ha
    obtain ⟨tc, rfl⟩ := hc
    cases b with
    | nil => simp at hab
    | cons y b =>
      rw [List.cons_append, List.compare_cons_cons] at hab hbc
      have hxy : compare x y ≠ .gt := fun h => hab (by rw [h]; rfl)
      have hyx : compare y x ≠ .gt := fun h => hbc (by rw [h]; rfl)
      obtain rfl := eq_of_le_le hxy hyx
      rw [Std.ReflCmp.compare_self (cmp := compare) (a := x), Ordering.eq_then] at hab hbc
      exact List.prefix_cons_inj x |>.mpr
        (prefix_between p (p ++ ta) b (p ++ tc) (List.prefix_append _ _) (List.prefix_append _ _) hab hbc)

/-- Lexicographic order: a prefix comes no later than the list. -/
theorem prefix_le {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] :
    ∀ (p a : List α), p <+: a → compare p a ≠ .gt
  | [], a, _ => by cases a <;> simp
  | x :: p, _, ⟨t, rfl⟩ => by
    rw [List.cons_append, List.compare_cons_cons, Std.ReflCmp.compare_self (cmp := compare) (a := x), Ordering.eq_then]
    exact prefix_le p (p ++ t) (List.prefix_append _ _)

/-- **The range ends at the scope occurrence's own key**: it opens the range in the written orientation and closes it
in the opposite one. -/
theorem range_end (scope key : ScopeOccurrenceId) (h : InRange scope key) :
    (keyOrderOpposite = false → compare scope key ≠ .gt) ∧ (keyOrderOpposite = true → compare key scope ≠ .gt) := by
  have le := prefix_le _ _ h
  refine ⟨fun o => ?_, fun o => ?_⟩
  · rw [compare_scope, orientKeyOrder_eq]; simpa [o] using le
  · rw [compare_scope, orientKeyOrder_eq, o, Bool.cond_true, ← Std.OrientedCmp.eq_swap]
    exact le

/-- **The range is an interval of the key order**, in either orientation: a key between two keys within `scope` is
within it. -/
theorem range_convex (scope a b c : ScopeOccurrenceId) (ha : InRange scope a) (hc : InRange scope c)
    (hab : compare a b ≠ .gt) (hbc : compare b c ≠ .gt) : InRange scope b := by
  rw [compare_scope, orientKeyOrder_eq] at hab hbc
  cases o : keyOrderOpposite <;> simp only [o, Bool.cond_true, Bool.cond_false] at hab hbc
  · exact prefix_between _ _ _ _ ha hc hab hbc
  · rw [← Std.OrientedCmp.eq_swap] at hab hbc
    exact prefix_between _ _ _ _ hc ha hbc hab

theorem then_ne_gt {o o' : Ordering} (h : o.then o' ≠ .gt) : o ≠ .gt := fun e => h (by rw [e]; rfl)

/-- The keys led by a scope occurrence: an occurrence key between two whose scope occurrence lies within `scope` has
its scope occurrence within it too, so the occurrences and parked arrivals inside a subtree are one range of their
maps as well. -/
theorem occurrence_convex (scope : ScopeOccurrenceId) (a b c : OccurrenceId) (ha : InRange scope a.scope)
    (hc : InRange scope c.scope) (hab : compare a b ≠ .gt) (hbc : compare b c ≠ .gt) : InRange scope b.scope :=
  range_convex scope a.scope b.scope c.scope ha hc (then_ne_gt hab) (then_ne_gt hbc)

theorem item_convex (scope : ScopeOccurrenceId) (a b c : ItemKey) (ha : InRange scope a.occurrence.scope)
    (hc : InRange scope c.occurrence.scope) (hab : compare a b ≠ .gt) (hbc : compare b c ≠ .gt) :
    InRange scope b.occurrence.scope :=
  occurrence_convex scope a.occurrence b.occurrence c.occurrence ha hc (then_ne_gt hab) (then_ne_gt hbc)

/-- **The ordinal counters of one parent are one interval** with any slot of that parent, in either orientation: a
slot's key leads with its parent's (`Ord ScopeSlot`), so a slot between two of the parent's has its parent too. -/
theorem slot_interval (parent : ScopeOccurrenceId) (element : ElementId) :
    Range.Interval (⟨parent, element⟩ : ScopeSlot) (·.parent == parent) := by
  intro a b c ha hc hab hbc
  have pa : a.parent = parent := by rcases ha with rfl | named <;> simp_all
  have pc : c.parent = parent := by rcases hc with rfl | named <;> simp_all
  have hab : compare a.parent b.parent ≠ .gt := then_ne_gt hab
  have hbc : compare b.parent c.parent ≠ .gt := then_ne_gt hbc
  rw [pa] at hab
  rw [pc] at hbc
  exact .inr (by simp [← eq_of_le_le hab hbc])

/-- The item keys of one occurrence form one interval with any key of it, in either orientation: an item key leads with
its occurrence's (`State.closeOwnItems`). -/
theorem own_interval (id : OccurrenceId) (role : ItemRole) (ordinal : Issue) :
    Range.Interval (⟨id, role, ordinal⟩ : ItemKey) (·.occurrence == id) := by
  intro a b c ha hc hab hbc
  have pa : a.occurrence = id := by rcases ha with rfl | named <;> simp_all
  have pc : c.occurrence = id := by rcases hc with rfl | named <;> simp_all
  have hab : compare a.occurrence b.occurrence ≠ .gt := then_ne_gt hab
  have hbc : compare b.occurrence c.occurrence ≠ .gt := then_ne_gt hbc
  rw [pa] at hab
  rw [pc] at hbc
  exact .inr (by simp [← eq_of_le_le hab hbc])

/-! ## The scope occurrences a clearing removes -/

/-- The scope occurrences strictly below `P` form one interval with `P`, in either orientation. -/
theorem below_interval (P : ScopeOccurrenceId) :
    Range.Interval P (fun key => State.below P.segments key.segments) := by
  intro a b c ha hc hab hbc
  exact (region_iff P b).mpr
    (range_convex P a b c ((region_iff P a).mp ha) ((region_iff P c).mp hc) hab hbc)

end Kernel.Laws.State.RangeScopes

namespace Kernel.Laws.State

open Kernel

/-- **The keys below `P` the scope tree reads by key range** (`State.nestedKeys`) are the keys of the map strictly below
`P`, in key order. -/
theorem nestedKeys_eq_filter (s : State) (P : ScopeOccurrenceId) :
    s.nestedKeys P = (s.scopeMap.toList.map (·.1)).filter fun key => State.below P.segments key.segments := by
  rw [nestedKeys_eq, Range.rangeKeys_eq_filter _ (RangeScopes.below_interval P)]

theorem mem_nestedKeys (s : State) (P x : ScopeOccurrenceId) :
    x ∈ s.nestedKeys P ↔ (s.scopeMap[x]?).isSome = true ∧ State.below P.segments x.segments = true := by
  rw [nestedKeys_eq_filter, List.mem_filter, Range.mem_keys]

/-- The keys below `P` meet each scope occurrence once, and lie below `P`. -/
theorem nestedKeys_nodup (s : State) (P : ScopeOccurrenceId) : (s.nestedKeys P).Nodup := by
  rw [nestedKeys_eq_filter]
  exact (List.Pairwise.imp (fun h same => by subst same; simp [Std.ReflCmp.compare_self] at h)
    (Range.keys_sorted s.scopeMap)).filter _

/-- `State.subtree` meets each scope occurrence once. -/
theorem subtree_nodup (s : State) (le : Issue → Issue → Bool) (scope : ScopeOccurrenceId) : (s.subtree le scope).Nodup :=
  subtree_nodup_of s le scope (nestedKeys_nodup s scope) fun x member => ((mem_nestedKeys s scope x).mp member).2

/-- The occurrence keys of one scope occurrence are one interval with its anchor. -/
theorem occurrenceAt_interval (scope : ScopeOccurrenceId) :
    Range.Interval (OccurrenceId.anchor scope) (·.scope == scope) := by
  intro a b c ha hc hab hbc
  have pa : a.scope = scope := by rcases ha with rfl | named <;> simp_all [OccurrenceId.anchor_scope]
  have pc : c.scope = scope := by rcases hc with rfl | named <;> simp_all [OccurrenceId.anchor_scope]
  have hab : compare a.scope b.scope ≠ .gt := RangeScopes.then_ne_gt hab
  have hbc : compare b.scope c.scope ≠ .gt := RangeScopes.then_ne_gt hbc
  rw [pa] at hab
  rw [pc] at hbc
  exact .inr (by simp [← RangeScopes.eq_of_le_le hab hbc])

end Kernel.Laws.State
