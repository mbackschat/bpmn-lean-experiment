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

/-- `State.below` holds of the proper tails: the tail of `inner` as long as `outer` is `outer` exactly when `outer` is
a tail of it (`List.suffix_iff_eq_drop`). `below_length` and `below_cons` read the definition through this. -/
private theorem below_eq_true (outer inner : List ScopeSegment) :
    State.below outer inner = true ↔ outer <:+ inner ∧ outer.length < inner.length := by
  simp only [State.below, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.suffix_iff_eq_drop (l₁ := outer)]
  exact ⟨fun ⟨lt, tail⟩ => ⟨tail.symm, lt⟩, fun ⟨tail, lt⟩ => ⟨lt, tail.symm⟩⟩

theorem placeArrival?_def (state : State) (place : ParkedPlace) : state.placeArrival? place =
    if place.live state.slots.parkedMap then some { occurrence := place.occurrence, flow := place.flow } else none := by
  unfold State.placeArrival?; rfl

/-- A key lies strictly below a proper tail of itself only. -/
theorem below_length {outer inner : List ScopeSegment} (below : State.below outer inner = true) :
    outer.length < inner.length :=
  ((below_eq_true outer inner).mp below).2

/-- A key lies strictly below its parent's key, and below whatever its parent's key lies below. -/
theorem below_cons (outer rest : List ScopeSegment) (segment : ScopeSegment) :
    State.below outer (segment :: rest) = (rest == outer || State.below outer rest) := by
  rw [Bool.eq_iff_iff, Bool.or_eq_true, beq_iff_eq, below_eq_true, below_eq_true, List.suffix_cons_iff, List.length_cons]
  constructor
  · rintro ⟨rfl | tail, lt⟩
    · simp at lt
    · by_cases same : rest = outer
      · exact .inl same
      · exact .inr ⟨tail, Nat.lt_of_le_of_ne tail.length_le fun length => same (tail.eq_of_length length).symm⟩
  · rintro (rfl | ⟨tail, lt⟩)
    · exact ⟨.inr (List.suffix_refl _), by omega⟩
    · exact ⟨.inr tail, by omega⟩

/-- No key lies below another as the root's empty key. -/
theorem below_nil (outer : List ScopeSegment) : State.below outer [] = false := by
  simp only [State.below, List.length_nil, Nat.not_lt_zero, decide_false, Bool.false_and]

/-- `State.nestedKeys` is the key range below `scope` (`rangeKeys`); `Kernel.Laws.State.RangeScopes` reads it as the
filter of the keys. -/
theorem nestedKeys_eq (s : State) (scope : ScopeOccurrenceId) :
    s.nestedKeys scope = rangeKeys s.scopeMap scope fun key => State.below scope.segments key.segments := by
  simp only [State.nestedKeys]

/-- `State.insideHas` asks for `scope` or a standing key below it. -/
theorem insideHas_def (s : State) (scope x : ScopeOccurrenceId) :
    s.insideHas scope x = (x == scope || (State.below scope.segments x.segments && s.scopeMap.contains x)) := by
  simp only [State.insideHas]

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

/-- `State.subtree` reads only the scope occurrences and their lookups (`Laws.State.subtree_congr`). -/
theorem subtree_congr_of {s t : State} (scopes : t.scopeMap = s.scopeMap) (found : ∀ x, t.scopeOf? x = s.scopeOf? x)
    (le : Issue → Issue → Bool) (scope : ScopeOccurrenceId) : t.subtree le scope = s.subtree le scope := by
  have ranks : ∀ outer inner, t.ranks outer inner = s.ranks outer inner := by
    intro outer inner
    induction inner with
    | nil => simp [State.ranks]
    | cons segment rest ih => simp [State.ranks, ih, found]
  simp [State.subtree, State.nestedKeys, ranks, scopes]

/-! ## Reads within a scope occurrence, as key ranges (DC21)

Their bodies as equations; `Kernel.Laws.State.Subtree` reads each as the filter it replaces. -/

theorem atOrBelow_def (scope key : ScopeOccurrenceId) :
    State.atOrBelow scope key = (key == scope || State.below scope.segments key.segments) := by
  simp only [State.atOrBelow]

theorem occurrencesAt_def (s : State) (scope : ScopeOccurrenceId) :
    s.occurrencesAt scope = rangeValues s.occurrenceMap (OccurrenceId.anchor scope) (·.scope == scope) := by
  simp only [State.occurrencesAt]

theorem occurrencesWithin_def (s : State) (scope : ScopeOccurrenceId) :
    s.occurrencesWithin scope = rangeValues s.occurrenceMap (OccurrenceId.anchor scope) (State.atOrBelow scope ·.scope) := by
  simp only [State.occurrencesWithin]

theorem heldWithin_def (s : State) (scope : ScopeOccurrenceId) :
    s.heldWithin scope =
      (rangeKeys s.slots.heldMap (OccurrenceId.anchor scope) (State.atOrBelow scope ·.scope)).filterMap fun occurrence =>
        (s.slots.heldMap[occurrence]?).map fun held => { occurrence, scope := held.scope } := by
  simp only [State.heldWithin]

theorem parkedWithin_def (s : State) (scope : ScopeOccurrenceId) :
    s.parkedWithin scope =
      (rangeKeys s.slots.parkedMap (OccurrenceId.anchor scope) (State.atOrBelow scope ·.scope)).filterMap fun occurrence =>
        (s.slots.parkedMap[occurrence]?).map fun flow => { occurrence, flow } := by
  simp only [State.parkedWithin]

theorem itemsWithin_def (s : State) (scope : ScopeOccurrenceId) :
    s.itemsWithin scope =
      rangeValues s.openItems ⟨OccurrenceId.anchor scope, .wait, default⟩ (State.atOrBelow scope ·.occurrence.scope) := by
  simp only [State.itemsWithin]

theorem itemsInside_def (s : State) (scope : ScopeOccurrenceId) :
    s.itemsInside scope = (s.itemsWithin scope).filter fun item => s.insideHas scope item.scope := by
  simp only [State.itemsInside]

theorem scopesBelow_def (s : State) (scope : ScopeOccurrenceId) :
    s.scopesBelow scope = rangeValues s.scopeMap scope fun key => State.below scope.segments key.segments := by
  simp only [State.scopesBelow]

theorem clearedOccurrences_def (s : State) (le : Issue → Issue → Bool) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    s.clearedOccurrences le scope keep = (s.subtree le scope).reverse.flatMap fun current =>
      ((s.occurrencesAt current).filter fun occurrence => occurrence.scope == current && !keep.contains occurrence.id).mergeSort
        fun a b => le a.position b.position := by
  simp only [State.clearedOccurrences]

theorem clearedItems_def (s : State) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    s.clearedItems scope keep = (s.itemsWithin scope).filter fun item =>
      s.insideHas scope item.scope && !keep.contains item.id.occurrence := by
  simp only [State.clearedItems]

theorem leastParked_def (s : State) (scope : ScopeOccurrenceId) (element : ElementId) (flow : FlowId) :
    s.leastParked scope element flow = ((s.slots.parkedIndex.first? scope element flow).filter (·.live s.slots.parkedMap)).map
      fun place => { occurrence := place.occurrence, flow := place.flow } := by
  simp only [State.leastParked]

theorem committedParked_def (s : State) (scope : ScopeOccurrenceId) (element : ElementId) (flow : FlowId) :
    s.committedParked scope element flow = ((s.slots.parkedIndex.first? scope element flow).filter fun place =>
      place.tie.tag == 1 && place.live s.slots.parkedMap).map
      fun place => { occurrence := place.occurrence, flow := place.flow } := by
  simp only [State.committedParked]

theorem freshParked_def (s : State) (runs : ParkedIndex) (le : Issue → Issue → Bool) (scope : ScopeOccurrenceId)
    (element : ElementId) (flow : FlowId) :
    s.freshParked runs le scope element flow =
      ((s.slots.parkedBy.getD s.issuing []).filter fun waiting => waiting.flow == flow &&
        waiting.occurrence.scope == scope && s.slots.parkedMap[waiting.occurrence]? == some flow).foldl (Parked.pickStep le)
        ((runs.firstLive s.slots.parkedMap scope element flow runs.size (.bucketEdge 0 scope element flow)).map
          fun place => { occurrence := place.occurrence, flow := place.flow }) := by
  simp only [State.freshParked]

/-- An occurrence's items are one key range of the open items (`State.ownItems`). -/
theorem ownItems_def (state : State) (id : OccurrenceId) :
    state.ownItems id = rangeValues state.openItems ⟨id, .wait, default⟩ (·.occurrence == id) := by
  unfold State.ownItems; rfl

/-! ## The subtree walk (`State.inSubtree`), as equations -/

theorem climbsTo_zero (s : State) (owner current : ScopeOccurrenceId) : s.climbsTo owner 0 current = false := by
  simp only [State.climbsTo]

theorem climbsTo_succ (s : State) (owner current : ScopeOccurrenceId) (fuel : Nat) :
    s.climbsTo owner (fuel + 1) current =
      if current == owner then true
      else if s.calledRoot current then false
      else match (s.scopeOf? current).bind (·.parent) with
        | some parent => s.climbsTo owner fuel parent
        | none => false := by
  rw [State.climbsTo]; rfl

theorem inSubtree_def (s : State) (owner scope : ScopeOccurrenceId) :
    s.inSubtree owner scope = s.climbsTo owner (s.scopeMap.size + 1) scope := by
  simp only [State.inSubtree]

end Kernel.Laws.State
