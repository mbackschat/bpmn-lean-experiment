module

public import Kernel.State.Tree
import all Kernel.State.Tree

/-! # Laws of the kernel state: the scope tree

What `Kernel.State.Tree`'s readers do, read from their bodies; this is the one module that sees them. What the subtree
of a present scope occurrence is in a well-formed state (`subtree_iff`) needs the root's value and is proved in
`Kernel.Laws.State`. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

open Kernel

/-- A key lies strictly below a proper tail of itself only. -/
theorem below_length {outer : List ScopeSegment} :
    ∀ {inner : List ScopeSegment}, State.below outer inner = true → outer.length < inner.length
  | [], below => by simp [State.below] at below
  | _ :: rest, below => by
    simp only [State.below, Bool.or_eq_true, beq_iff_eq] at below
    rcases below with rfl | deeper
    · simp
    · have := below_length deeper
      simp; omega

/-- A key lies strictly below its parent's key, and below whatever its parent's key lies below. -/
theorem below_cons (outer rest : List ScopeSegment) (segment : ScopeSegment) :
    State.below outer (segment :: rest) = (rest == outer || State.below outer rest) := by
  simp only [State.below]

/-- No key lies below another as the root's empty key. -/
theorem below_nil (outer : List ScopeSegment) : State.below outer [] = false := by
  simp only [State.below]

/-- `State.nestedKeys` is the key range below `scope` (`rangeKeys`); `Kernel.Laws.State.RangeScopes` reads it as the
filter of the keys. -/
theorem nestedKeys_eq (s : State) (scope : ScopeOccurrenceId) :
    s.nestedKeys scope = rangeKeys s.scopeMap scope fun key => State.below scope.segments key.segments := by
  simp only [State.nestedKeys]

/-- `State.inside` holds `scope` and the keys below it (`State.nestedKeys`). -/
theorem mem_inside (s : State) (scope x : ScopeOccurrenceId) : x ∈ s.inside scope ↔ x = scope ∨ x ∈ s.nestedKeys scope := by
  simp only [State.inside, List.mem_cons]

/-- `State.subtree` holds `scope` and the keys below it (`State.nestedKeys`), under every position order. -/
theorem mem_subtree (s : State) (le : Issue → Issue → Bool) (scope x : ScopeOccurrenceId) : x ∈ s.subtree le scope ↔
    x = scope ∨ x ∈ s.nestedKeys scope := by
  simp only [State.subtree, List.mem_cons, List.mem_map, List.mem_mergeSort, Prod.exists]
  constructor
  · rintro (same | ⟨_, _, ⟨key, member, pair⟩, named⟩)
    · exact .inl same
    · simp only [Prod.mk.injEq] at pair
      obtain ⟨_, rfl⟩ := pair
      exact .inr (named ▸ member)
  · rintro (same | member)
    · exact .inl same
    · exact .inr ⟨_, x, ⟨x, member, rfl⟩, rfl⟩

/-- `State.subtree` and `State.inside` hold the same scope occurrences. -/
theorem mem_subtree_inside (s : State) (le : Issue → Issue → Bool) (scope x : ScopeOccurrenceId) :
    x ∈ s.subtree le scope ↔ x ∈ s.inside scope := by
  rw [mem_subtree, mem_inside]

/-- A membership test of `State.subtree` is one of `State.inside`. -/
@[simp] theorem subtree_contains (s : State) (le : Issue → Issue → Bool) (scope x : ScopeOccurrenceId) :
    (s.subtree le scope).contains x = (s.inside scope).contains x := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, mem_subtree_inside]

/-- `State.subtree` meets each scope occurrence once, given that the keys below meet each once. -/
theorem subtree_nodup_of (s : State) (le : Issue → Issue → Bool) (scope : ScopeOccurrenceId)
    (nested : (s.nestedKeys scope).Nodup) (beneath : ∀ x ∈ s.nestedKeys scope, State.below scope.segments x.segments = true) :
    (s.subtree le scope).Nodup := by
  simp only [State.subtree]
  refine List.nodup_cons.mpr ⟨fun inside => ?_, ?_⟩
  · obtain ⟨_, member, named⟩ := List.mem_map.mp inside
    obtain ⟨key, listed, pair⟩ := List.mem_map.mp ((List.mem_mergeSort).mp member)
    have := below_length (beneath key listed)
    subst pair
    simp only at named
    rw [← named] at this
    omega
  · refine ((List.mergeSort_perm _ _).map Prod.snd).nodup_iff.mpr ?_
    rw [List.map_map]
    simpa [Function.comp_def] using nested

/-- `State.inside` reads only the scope occurrences. -/
theorem inside_congr {s t : State} (scopes : t.scopeMap = s.scopeMap) (scope : ScopeOccurrenceId) :
    t.inside scope = s.inside scope := by
  simp only [State.inside, State.nestedKeys, scopes]

/-- `State.subtree` reads only the scope occurrences. -/
theorem subtree_congr {s t : State} (scopes : t.scopeMap = s.scopeMap) (le : Issue → Issue → Bool) (scope : ScopeOccurrenceId) :
    t.subtree le scope = s.subtree le scope := by
  have ranks : ∀ outer inner, t.ranks outer inner = s.ranks outer inner := by
    intro outer inner
    induction inner with
    | nil => simp [State.ranks]
    | cons segment rest ih => simp [State.ranks, ih, State.scopeOf?, scopes]
  simp [State.subtree, State.nestedKeys, ranks, scopes]

/-! ## Reads within a scope occurrence, as key ranges (DC21)

Their bodies as equations; `Kernel.Laws.State.Subtree` reads each as the filter it replaces. -/

theorem atOrBelow_def (scope key : ScopeOccurrenceId) :
    State.atOrBelow scope key = (key == scope || State.below scope.segments key.segments) := by
  simp only [State.atOrBelow]

@[simp] theorem occurrenceAnchor_scope (scope : ScopeOccurrenceId) : (State.occurrenceAnchor scope).scope = scope := by
  simp only [State.occurrenceAnchor]

theorem occurrencesAt_def (s : State) (scope : ScopeOccurrenceId) :
    s.occurrencesAt scope = rangeValues s.occurrenceMap (State.occurrenceAnchor scope) (·.scope == scope) := by
  simp only [State.occurrencesAt]

theorem occurrencesWithin_def (s : State) (scope : ScopeOccurrenceId) :
    s.occurrencesWithin scope = rangeValues s.occurrenceMap (State.occurrenceAnchor scope) (State.atOrBelow scope ·.scope) := by
  simp only [State.occurrencesWithin]

theorem itemsWithin_def (s : State) (scope : ScopeOccurrenceId) :
    s.itemsWithin scope =
      rangeValues s.openItems ⟨State.occurrenceAnchor scope, .wait, default⟩ (State.atOrBelow scope ·.occurrence.scope) := by
  simp only [State.itemsWithin]

theorem itemsInside_def (s : State) (scope : ScopeOccurrenceId) :
    s.itemsInside scope = (s.itemsWithin scope).filter fun item => (s.inside scope).contains item.scope := by
  simp only [State.itemsInside]

theorem scopesBelow_def (s : State) (scope : ScopeOccurrenceId) :
    s.scopesBelow scope = rangeValues s.scopeMap scope fun key => State.below scope.segments key.segments := by
  simp only [State.scopesBelow]

theorem clearedOccurrences_def (s : State) (le : Issue → Issue → Bool) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    s.clearedOccurrences le scope keep = (s.subtree le scope).reverse.flatMap fun current =>
      ((s.occurrencesAt current).filter fun occurrence => occurrence.scope == current && !keep.contains occurrence.id).mergeSort
        fun a b => le a.position b.position := by
  simp only [State.clearedOccurrences]

theorem clearedItems_def (s : State) (le : Issue → Issue → Bool) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    s.clearedItems le scope keep = (s.itemsWithin scope).filter fun item =>
      (s.subtree le scope).contains item.scope && !keep.contains item.id.occurrence := by
  simp only [State.clearedItems]

end Kernel.Laws.State
