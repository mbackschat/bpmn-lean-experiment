module

public import Kernel.Laws.State.Range
public import Kernel.State
import Kernel.Laws.State.Busy

/-! # Laws of the kernel state: the owner index's upkeep

The index-level laws of `State.owners` (`OwnersIndexedBy`, DC21), below every writer's laws: entering a scope
occurrence puts it under its owner in place of the entry it replaces (`OwnersIndexedBy.enter`), leaving one drops it
(`OwnersIndexedBy.leave`), a change that keeps every entry's owner keeps the index (`OwnersIndexedBy.owners`), cutting
the entries a key predicate selects drops the entries listed (`OwnersIndexedBy.cut`), and the index built in one pass
indexes its map (`ownersOf_indexed`). No owner keeps an empty set (`OwnersCompact`), so a map has one index
(`OwnersIndexedBy.unique`) and a rebuild restores the index it replaces. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

open Kernel

/-- The owner (`ScopeOccurrence.occurrence`) of the scope occurrence keyed `scope` in `scopes`, if it stands and has one. -/
def ownerIn (scopes : ScopeMap) (scope : ScopeOccurrenceId) : Option OccurrenceId := (scopes[scope]?).bind (·.occurrence)

/-- Every owner the index keeps holds a scope occurrence: no owner keeps an empty set (`ownersDrop` erases it). -/
def OwnersCompact (index : OwnerIndex) : Prop := ∀ owner, owner ∈ index → ∃ scope, scope ∈ index.getD owner ∅

/-- The owner index (DC21) holds each scope occurrence of `scopes` that has an owner under that owner, and nothing else,
stated over the two fields so a writer of neither keeps it by definition. -/
structure OwnersIndexedBy (index : OwnerIndex) (scopes : ScopeMap) : Prop where
  members : ∀ owner scope, scope ∈ index.getD owner ∅ ↔ ownerIn scopes scope = some owner
  compact : OwnersCompact index

theorem owner_eq_of_compare {x y : OccurrenceId} (h : compare x y = .eq) : x = y := Std.LawfulEqCmp.eq_of_compare h

theorem mem_ownersGetD_insert {index : OwnerIndex} {owner owner' : OccurrenceId} {inner : TreeMap ScopeOccurrenceId Unit compare}
    {scope : ScopeOccurrenceId} : scope ∈ (index.insert owner inner).getD owner' ∅ ↔
      (owner = owner' ∧ scope ∈ inner) ∨ (owner ≠ owner' ∧ scope ∈ index.getD owner' ∅) := by
  rw [Std.ExtTreeMap.getD_insert]
  by_cases same : owner = owner'
  · subst same; simp
  · have apart : ¬ compare owner owner' = .eq := fun h => same (owner_eq_of_compare h)
    simp [apart, same]

theorem mem_ownersGetD_erase {index : OwnerIndex} {owner owner' : OccurrenceId} {scope : ScopeOccurrenceId} :
    scope ∈ (index.erase owner).getD owner' ∅ ↔ owner ≠ owner' ∧ scope ∈ index.getD owner' ∅ := by
  rw [Std.ExtTreeMap.getD_erase]
  by_cases same : owner = owner'
  · subst same; simp
  · have apart : ¬ compare owner owner' = .eq := fun h => same (owner_eq_of_compare h)
    simp [apart, same]

theorem mem_ownersPut {index : OwnerIndex} {scope scope' : ScopeOccurrenceId} {owner : Option OccurrenceId}
    {owner' : OccurrenceId} :
    scope' ∈ (ownersPut index scope owner).getD owner' ∅ ↔ (owner = some owner' ∧ scope' = scope) ∨ scope' ∈ index.getD owner' ∅ := by
  cases owner with
  | none => simp [Laws.State.ownersPut_some, Laws.State.ownersPut_none]
  | some owner =>
    simp only [Laws.State.ownersPut_some, Laws.State.ownersPut_none, Option.some.injEq]
    rw [mem_ownersGetD_insert, Std.ExtTreeMap.mem_insert]
    by_cases same : owner = owner'
    · subst same
      constructor
      · rintro (⟨-, h | h⟩ | ⟨h, -⟩)
        · exact .inl ⟨rfl, (Std.LawfulEqCmp.eq_of_compare h).symm⟩
        · exact .inr h
        · exact absurd rfl h
      · rintro (⟨-, rfl⟩ | h)
        · exact .inl ⟨rfl, .inl Std.ReflCmp.compare_self⟩
        · exact .inl ⟨rfl, .inr h⟩
    · simp [same]

theorem mem_ownersDrop {index : OwnerIndex} {scope scope' : ScopeOccurrenceId} {owner : Option OccurrenceId}
    {owner' : OccurrenceId} :
    scope' ∈ (ownersDrop index scope owner).getD owner' ∅ ↔ ¬ (owner = some owner' ∧ scope' = scope) ∧ scope' ∈ index.getD owner' ∅ := by
  cases owner with
  | none => simp [Laws.State.ownersDrop_some, Laws.State.ownersDrop_none]
  | some owner =>
    simp only [Laws.State.ownersDrop_some, Laws.State.ownersDrop_none, Option.some.injEq]
    split
    · next empty =>
      rw [mem_ownersGetD_erase]
      by_cases same : owner = owner'
      · subst same
        simp only [ne_eq, not_true_eq_false, false_and, true_and, false_iff, not_and]
        intro apart inside
        have : scope' ∈ (index.getD owner ∅).erase scope :=
          Std.ExtTreeMap.mem_erase.mpr ⟨fun h => apart (Std.LawfulEqCmp.eq_of_compare h).symm, inside⟩
        rw [Std.ExtTreeMap.isEmpty_iff.mp empty] at this
        simp at this
      · simp [same]
    · rw [mem_ownersGetD_insert]
      by_cases same : owner = owner'
      · subst same
        simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false, Std.ExtTreeMap.mem_erase]
        constructor
        · rintro ⟨apart, inside⟩; exact ⟨fun eq => apart (eq ▸ Std.ReflCmp.compare_self), inside⟩
        · rintro ⟨apart, inside⟩; exact ⟨fun h => apart (Std.LawfulEqCmp.eq_of_compare h).symm, inside⟩
      · simp [same]

theorem OwnersCompact.empty : OwnersCompact ∅ := fun _ member => absurd member (Std.ExtTreeMap.not_mem_empty)

theorem OwnersCompact.put {index : OwnerIndex} (compact : OwnersCompact index) (scope : ScopeOccurrenceId)
    (owner : Option OccurrenceId) : OwnersCompact (ownersPut index scope owner) := by
  cases owner with
  | none => rw [Laws.State.ownersPut_none]; exact compact
  | some owner =>
    intro owner' member
    by_cases same : owner = owner'
    · subst same; exact ⟨scope, mem_ownersPut.mpr (.inl ⟨rfl, rfl⟩)⟩
    · have kept : owner' ∈ index := by
        simp only [Laws.State.ownersPut_some, Laws.State.ownersPut_none, Std.ExtTreeMap.mem_insert] at member
        exact member.resolve_left fun h => same (owner_eq_of_compare h)
      obtain ⟨inside, held⟩ := compact owner' kept
      exact ⟨inside, mem_ownersPut.mpr (.inr held)⟩

theorem OwnersCompact.drop {index : OwnerIndex} (compact : OwnersCompact index) (scope : ScopeOccurrenceId)
    (owner : Option OccurrenceId) : OwnersCompact (ownersDrop index scope owner) := by
  cases owner with
  | none => rw [Laws.State.ownersDrop_none]; exact compact
  | some owner =>
    intro owner' member
    simp only [Laws.State.ownersDrop_some, Laws.State.ownersDrop_none] at member ⊢
    split at member
    · next empty =>
      simp only [empty, ↓reduceIte]
      obtain ⟨apart, kept⟩ := Std.ExtTreeMap.mem_erase.mp member
      obtain ⟨inside, held⟩ := compact owner' kept
      exact ⟨inside, mem_ownersGetD_erase.mpr ⟨fun h => apart (h ▸ Std.ReflCmp.compare_self), held⟩⟩
    · next full =>
      simp only [full]
      by_cases same : owner = owner'
      · subst same
        have : ¬ (index.getD owner ∅).erase scope = ∅ := fun h => full (Std.ExtTreeMap.isEmpty_iff.mpr h)
        obtain ⟨inside, held⟩ := Classical.not_forall_not.mp (fun none => this (Std.ExtTreeMap.eq_empty_iff_forall_not_mem.mpr none))
        exact ⟨inside, mem_ownersGetD_insert.mpr (.inl ⟨rfl, held⟩)⟩
      · have kept : owner' ∈ index :=
          (Std.ExtTreeMap.mem_insert.mp member).resolve_left fun h => same (owner_eq_of_compare h)
        obtain ⟨inside, held⟩ := compact owner' kept
        exact ⟨inside, mem_ownersGetD_insert.mpr (.inr ⟨same, held⟩)⟩

theorem ownerIn_insert {scopes : ScopeMap} {id scope : ScopeOccurrenceId} {entry : ScopeOccurrence} :
    ownerIn (scopes.insert id entry) scope = if id = scope then entry.occurrence else ownerIn scopes scope := by
  unfold ownerIn
  rw [Std.ExtTreeMap.getElem?_insert]
  by_cases same : id = scope
  · subst same; simp [Std.ReflCmp.compare_self]
  · have apart : ¬ compare id scope = .eq := fun h => same (Std.LawfulEqCmp.eq_of_compare h)
    simp [apart, same]

theorem ownerIn_erase {scopes : ScopeMap} {id scope : ScopeOccurrenceId} :
    ownerIn (scopes.erase id) scope = if id = scope then none else ownerIn scopes scope := by
  unfold ownerIn
  rw [Std.ExtTreeMap.getElem?_erase]
  by_cases same : id = scope
  · subst same; simp [Std.ReflCmp.compare_self]
  · have apart : ¬ compare id scope = .eq := fun h => same (Std.LawfulEqCmp.eq_of_compare h)
    simp [apart, same]

/-- The empty index indexes scope occurrences none of which has an owner (`State.initial`). -/
theorem OwnersIndexedBy.empty {scopes : ScopeMap}
    (ownerless : ∀ (scope : ScopeOccurrenceId) (entry : ScopeOccurrence), scopes[scope]? = some entry → entry.occurrence = none) :
    OwnersIndexedBy ∅ scopes := by
  refine ⟨fun owner scope => ?_, .empty⟩
  simp only [Std.ExtTreeMap.getD_empty, Std.ExtTreeMap.not_mem_empty, false_iff, ownerIn]
  cases found : scopes[scope]? with
  | none => simp
  | some entry => simp [ownerless _ _ found]

/-- Entering the scope occurrence `entry` under `id` puts it under its owner in place of the entry it replaces, if any
(`State.enterScope`). -/
theorem OwnersIndexedBy.enter {index : OwnerIndex} {scopes : ScopeMap} (indexed : OwnersIndexedBy index scopes)
    (id : ScopeOccurrenceId) (entry : ScopeOccurrence) :
    OwnersIndexedBy (ownersPut (ownersDrop index id (ownerIn scopes id)) id entry.occurrence) (scopes.insert id entry) := by
  refine ⟨fun owner scope => ?_, (indexed.compact.drop _ _).put _ _⟩
  rw [mem_ownersPut, mem_ownersDrop, indexed.members owner scope, ownerIn_insert]
  by_cases same : id = scope
  · subst same
    simp only [ite_true, and_true]
    constructor
    · rintro (h | ⟨apart, h⟩)
      · exact h
      · exact absurd h apart
    · intro h; exact .inl h
  · have apart : scope ≠ id := fun h => same h.symm
    simp [same, apart]

/-- Leaving the scope occurrence under `id` drops it from under its owner (`State.leaveScope`). -/
theorem OwnersIndexedBy.leave {index : OwnerIndex} {scopes : ScopeMap} (indexed : OwnersIndexedBy index scopes)
    (id : ScopeOccurrenceId) : OwnersIndexedBy (ownersDrop index id (ownerIn scopes id)) (scopes.erase id) := by
  refine ⟨fun owner scope => ?_, indexed.compact.drop _ _⟩
  rw [mem_ownersDrop, indexed.members owner scope, ownerIn_erase]
  by_cases same : id = scope
  · subst same; simp
  · have apart : scope ≠ id := fun h => same h.symm
    simp [same, apart]

/-- A change of the scope occurrences that keeps the owner of every one keeps the index. -/
theorem OwnersIndexedBy.owners {index : OwnerIndex} {scopes scopes' : ScopeMap} (indexed : OwnersIndexedBy index scopes)
    (same : ∀ scope, ownerIn scopes' scope = ownerIn scopes scope) : OwnersIndexedBy index scopes' :=
  ⟨fun owner scope => by rw [indexed.members owner scope, same], indexed.compact⟩

/-- What is left under `owner` after dropping each of `entries` from under its owner. -/
theorem mem_foldl_ownersDrop {owner : OccurrenceId} {scope : ScopeOccurrenceId} :
    ∀ (entries : List ScopeOccurrence) (index : OwnerIndex),
      scope ∈ (entries.foldl (fun index entry => ownersDrop index entry.id entry.occurrence) index).getD owner ∅ ↔
        scope ∈ index.getD owner ∅ ∧ ∀ entry ∈ entries, ¬ (entry.occurrence = some owner ∧ scope = entry.id)
  | [], _ => by simp
  | entry :: rest, index => by
    rw [List.foldl_cons, mem_foldl_ownersDrop rest, mem_ownersDrop]
    simp only [List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨⟨apart, h⟩, others⟩; exact ⟨h, apart, others⟩
    · rintro ⟨h, apart, others⟩; exact ⟨⟨apart, h⟩, others⟩

theorem OwnersCompact.dropAll : ∀ (entries : List ScopeOccurrence) {index : OwnerIndex}, OwnersCompact index →
    OwnersCompact (entries.foldl (fun index entry => ownersDrop index entry.id entry.occurrence) index)
  | [], _, compact => compact
  | entry :: rest, _, compact => OwnersCompact.dropAll rest (compact.drop entry.id entry.occurrence)

/-- Cutting the scope occurrences whose keys `cut` selects keeps the index when each entry cut is dropped from under its
owner: `entries` lists, under its own key, every entry cut, and nothing it lists is kept (`State.clearInside`). -/
theorem OwnersIndexedBy.cut {index : OwnerIndex} {scopes : ScopeMap} (indexed : OwnersIndexedBy index scopes)
    {cut : ScopeOccurrenceId → Bool} {entries : List ScopeOccurrence}
    (listed : ∀ entry ∈ entries, cut entry.id = true)
    (complete : ∀ scope entry, scopes[scope]? = some entry → cut scope = true → entry ∈ entries ∧ entry.id = scope) :
    OwnersIndexedBy (entries.foldl (fun index entry => ownersDrop index entry.id entry.occurrence) index)
      (scopes.filter fun scope _ => !cut scope) := by
  refine ⟨fun owner scope => ?_, .dropAll entries indexed.compact⟩
  rw [mem_foldl_ownersDrop, indexed.members owner scope]
  unfold ownerIn
  rw [Std.ExtTreeMap.getElem?_filter']
  constructor
  · rintro ⟨owned, others⟩
    cases found : scopes[scope]? with
    | none => simp [found] at owned
    | some entry =>
      rw [found] at owned
      cases cutHere : cut scope
      · simpa [Option.filter, cutHere] using owned
      · obtain ⟨member, named⟩ := complete scope entry found cutHere
        exact absurd ⟨by simpa using owned, named.symm⟩ (others entry member)
  · intro kept
    cases found : scopes[scope]? with
    | none => simp [found, Option.filter] at kept
    | some entry =>
      rw [found] at kept
      cases cutHere : cut scope
      · simp only [Option.filter, cutHere, Bool.not_false, ite_true] at kept
        refine ⟨kept, fun other member ⟨_, named⟩ => ?_⟩
        have := listed other member
        rw [← named, cutHere] at this
        exact Bool.false_ne_true this
      · simp [Option.filter, cutHere] at kept

/-- A map has one index: two indexes of `scopes` hold the same scope occurrences under each owner, and neither keeps an
owner with none. -/
theorem OwnersIndexedBy.unique {first second : OwnerIndex} {scopes : ScopeMap} (left : OwnersIndexedBy first scopes)
    (right : OwnersIndexedBy second scopes) : first = second := by
  have same : ∀ owner scope, scope ∈ first.getD owner ∅ ↔ scope ∈ second.getD owner ∅ := fun owner scope =>
    (left.members owner scope).trans (right.members owner scope).symm
  have absent : ∀ {one other : OwnerIndex} (owner : OccurrenceId), OwnersCompact other →
      (∀ scope, scope ∈ one.getD owner ∅ ↔ scope ∈ other.getD owner ∅) → one[owner]? = none → other[owner]? = none :=
    fun {one other} owner compact both missing => by
      cases held : other[owner]? with
      | none => rfl
      | some inner =>
        obtain ⟨scope, inside⟩ := compact owner (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by simp [held]))
        have := (both scope).mpr inside
        rw [Std.ExtTreeMap.getD_eq_getD_getElem?, missing] at this
        simp at this
  apply Std.ExtTreeMap.ext_getElem?
  intro owner
  cases found : first[owner]? with
  | none => exact (absent owner right.compact (same owner) found).symm
  | some inner =>
    cases found' : second[owner]? with
    | none => rw [absent owner left.compact (fun scope => (same owner scope).symm) found'] at found; cases found
    | some inner' =>
      congr 1
      apply Std.ExtTreeMap.ext_mem_unit
      intro scope
      have := same owner scope
      rw [Std.ExtTreeMap.getD_eq_getD_getElem?, Std.ExtTreeMap.getD_eq_getD_getElem?, found, found'] at this
      exact this

/-- The index built in one pass from `scopes` indexes it. -/
theorem ownersOf_indexed (scopes : ScopeMap) : OwnersIndexedBy (ownersOf scopes) scopes := by
  suffices built : ∀ (entries : List (ScopeOccurrenceId × ScopeOccurrence)) (index : OwnerIndex) (owner : OccurrenceId)
      (scope : ScopeOccurrenceId),
      scope ∈ (entries.foldl (fun index entry => ownersPut index entry.1 entry.2.occurrence) index).getD owner ∅ ↔
        scope ∈ index.getD owner ∅ ∨ ∃ entry ∈ entries, entry.2.occurrence = some owner ∧ scope = entry.1 by
    have compact : ∀ (entries : List (ScopeOccurrenceId × ScopeOccurrence)) (index : OwnerIndex), OwnersCompact index →
        OwnersCompact (entries.foldl (fun index entry => ownersPut index entry.1 entry.2.occurrence) index) := by
      intro entries
      induction entries with
      | nil => exact fun _ compact => compact
      | cons entry rest ih => exact fun _ compact => ih _ (compact.put _ _)
    refine ⟨fun owner scope => ?_, by rw [Laws.State.ownersOf_def, Std.ExtTreeMap.foldl_eq_foldl_toList]; exact compact _ _ .empty⟩
    rw [Laws.State.ownersOf_def, Std.ExtTreeMap.foldl_eq_foldl_toList, built, ownerIn]
    simp only [Std.ExtTreeMap.getD_empty, Std.ExtTreeMap.not_mem_empty, false_or]
    constructor
    · rintro ⟨⟨key, entry⟩, member, owner, named⟩
      simp only at named owner
      subst named
      rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp member]
      exact owner
    · intro owned
      cases found : scopes[scope]? with
      | none => simp [found] at owned
      | some entry =>
        rw [found] at owned
        exact ⟨(scope, entry), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr found, owned, rfl⟩
  intro entries
  induction entries with
  | nil => intro index owner scope; simp
  | cons entry rest ih =>
    intro index owner scope
    rw [List.foldl_cons, ih, mem_ownersPut]
    simp only [List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro ((h | h) | h)
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h)
    · rintro (h | h | h)
      · exact .inl (.inr h)
      · exact .inl (.inl h)
      · exact .inr h

/-! ## Reading an owner's scope occurrences -/

/-- Two lists strictly sorted by a lawful order that hold the same members are one list. -/
theorem eq_of_sorted_mem {κ : Type} [Ord κ] [Std.TransOrd κ] :
    ∀ {l₁ l₂ : List κ}, l₁.Pairwise (fun a b => compare a b = .lt) → l₂.Pairwise (fun a b => compare a b = .lt) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, mem => absurd ((mem b).mpr (List.mem_cons_self ..)) List.not_mem_nil
  | a :: _, [], _, _, mem => absurd ((mem a).mp (List.mem_cons_self ..)) List.not_mem_nil
  | a :: as, b :: bs, h₁, h₂, mem => by
    have irrefl : ∀ x : κ, compare x x ≠ .lt := fun x h => by rw [Std.ReflCmp.compare_self (cmp := compare)] at h; cases h
    have heads : a = b := by
      apply Classical.byContradiction
      intro apart
      have ab : compare a b = .lt := by
        rcases List.mem_cons.mp ((mem b).mpr (List.mem_cons_self ..)) with same | later
        · exact absurd same.symm apart
        · exact List.rel_of_pairwise_cons h₁ later
      have ba : compare b a = .lt := by
        rcases List.mem_cons.mp ((mem a).mp (List.mem_cons_self ..)) with same | later
        · exact absurd same apart
        · exact List.rel_of_pairwise_cons h₂ later
      rw [Std.OrientedCmp.eq_swap (cmp := compare) (a := b) (b := a), ab] at ba
      cases ba
    subst heads
    congr 1
    refine eq_of_sorted_mem h₁.of_cons h₂.of_cons fun x => ⟨fun inside => ?_, fun inside => ?_⟩
    · rcases List.mem_cons.mp ((mem x).mp (List.mem_cons_of_mem _ inside)) with same | later
      · subst same; exact absurd (List.rel_of_pairwise_cons h₁ inside) (irrefl _)
      · exact later
    · rcases List.mem_cons.mp ((mem x).mpr (List.mem_cons_of_mem _ inside)) with same | later
      · subst same; exact absurd (List.rel_of_pairwise_cons h₂ inside) (irrefl _)
      · exact later

/-- Reading, by key, the values a predicate selects of the keys whose values it selects is the filter of the entries. -/
theorem keys_filterMap {κ ν : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] (m : Std.ExtTreeMap κ ν compare)
    (p : ν → Bool) :
    ((m.toList.map (·.1)).filter fun k => (m[k]?).any p).filterMap (fun k => (m[k]?).filter p) =
      (m.toList.filter (p ·.2)).map (·.2) := by
  suffices read : ∀ l : List (κ × ν), (∀ e ∈ l, e ∈ m.toList) →
      ((l.map (·.1)).filter fun k => (m[k]?).any p).filterMap (fun k => (m[k]?).filter p) = (l.filter (p ·.2)).map (·.2) from
    read _ fun _ h => h
  intro l
  induction l with
  | nil => intro _; rfl
  | cons e rest ih =>
    intro listed
    have here : m[e.1]? = some e.2 := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (listed e (List.mem_cons_self ..))
    have tail := ih fun x h => listed x (List.mem_cons_of_mem _ h)
    simp only [Option.filter] at tail
    cases selected : p e.2 <;> simp [here, selected, tail, Option.filter]

/-- What `ownedIn` reads stands in `scopes` under its own key and names `owner`, whatever the index. -/
theorem mem_ownedIn {index : OwnerIndex} {scopes : ScopeMap} {owner : OccurrenceId} {entry : ScopeOccurrence}
    (member : entry ∈ ownedIn index scopes owner) :
    (∃ scope : ScopeOccurrenceId, scopes[scope]? = some entry) ∧ entry.occurrence = some owner := by
  rw [Laws.State.ownedIn_def] at member
  obtain ⟨scope, -, found⟩ := List.mem_filterMap.mp member
  cases at_ : scopes[scope]? with
  | none => simp [at_] at found
  | some value =>
    rw [at_] at found
    simp only [Option.filter] at found
    split at found
    · cases found
      exact ⟨⟨scope, at_⟩, beq_iff_eq.mp (by assumption)⟩
    · cases found

/-- **An owner's scope occurrences read off the owner index** (`ownedIn`) are the filter of the scope occurrences by
owner, in the same order, in every state the index indexes: both are the owner's scope occurrences in key order. -/
theorem ownedIn_eq {index : OwnerIndex} {scopes : ScopeMap} (indexed : OwnersIndexedBy index scopes) (owner : OccurrenceId) :
    ownedIn index scopes owner = (scopes.toList.map (·.2)).filter (·.occurrence == some owner) := by
  have rewrite : (scopes.toList.map (·.2)).filter (·.occurrence == some owner) =
      ((scopes.toList.map (·.1)).filter fun k => (scopes[k]?).any (·.occurrence == some owner)).filterMap
        (fun k => (scopes[k]?).filter (·.occurrence == some owner)) := by
    rw [keys_filterMap, List.filter_map]
    rfl
  rw [rewrite, Laws.State.ownedIn_def]
  congr 1
  apply eq_of_sorted_mem
  · exact Std.ExtTreeMap.ordered_keys
  · exact (Range.keys_sorted scopes).filter _
  · intro x
    rw [Std.ExtTreeMap.mem_keys, indexed.members, List.mem_filter, Range.mem_keys]
    unfold ownerIn
    cases found : scopes[x]? with
    | none => simp
    | some entry => simp

end Kernel.Laws.State
