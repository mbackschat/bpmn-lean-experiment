module

public import Kernel.Laws.State.Issue
public import Kernel.State

/-! # Laws of the kernel state: the token index's upkeep

The index-level laws of `State.tokensIn` (`TokensIndexedBy`, DC21, DC29), below every writer's laws: queueing a token
moves the index by the token it replaces and the token itself (`TokensIndexedBy.put`, `TokensIndexedBy.queue`), taking
one by it (`TokensIndexedBy.take`), and the keys `tokensTake` reads off for a set of scope occurrences are those of the
queued tokens that keep one of them busy (`TokensIndexedBy.taken`), so erasing them is the filter of the queue by the
scope occurrence each token keeps busy (`TokensIndexedBy.erase_taken`). Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

open Kernel

/-- The token index (DC21, DC29) holds under each scope occurrence the keys of exactly the queued tokens that keep it
busy, stated over the two fields so a writer of neither keeps it by definition (`Narrows.tokensIn`). -/
def TokensIndexedBy (index : TokenIndex) (queued : TreeMap UnitKey Token compare) : Prop :=
  ∀ scope unit, unit ∈ index.getD scope ∅ ↔ ∃ token, queued[unit]? = some token ∧ token.busyScope = scope

theorem foldl_erase_getElem? {α : Type} : ∀ (l : List UnitKey) (queued : TreeMap UnitKey α compare) (unit : UnitKey),
    (l.foldl (·.erase ·) queued)[unit]? = if unit ∈ l then none else queued[unit]?
  | [], _, _ => by simp
  | key :: rest, queued, unit => by
    simp only [List.foldl_cons, foldl_erase_getElem? rest, Std.ExtTreeMap.getElem?_erase, List.mem_cons]
    by_cases same : unit = key
    · subst same; simp
    · have apart : ¬ compare key unit = .eq := fun h => same (Std.LawfulEqCmp.eq_of_compare h).symm
      by_cases inside : unit ∈ rest <;> simp [apart, same, inside]

/-- Erasing the keys of a list is the filter of the map by the keys it leaves. -/
theorem foldl_erase_eq_filter {α : Type} (l : List UnitKey) (queued : TreeMap UnitKey α compare) :
    l.foldl (·.erase ·) queued = queued.filter fun key _ => !l.contains key := by
  refine Std.ExtTreeMap.ext_getElem? fun unit => ?_
  rw [foldl_erase_getElem?, Std.ExtTreeMap.getElem?_filter']
  by_cases inside : unit ∈ l <;> cases queued[unit]? <;> simp [inside, Option.filter_some]

theorem scope_eq_of_compare {x y : ScopeOccurrenceId} (h : compare x y = .eq) : x = y := Std.LawfulEqCmp.eq_of_compare h

theorem unit_eq_of_compare {x y : UnitKey} (h : compare x y = .eq) : x = y := Std.LawfulEqCmp.eq_of_compare h

theorem mem_getD_insert {index : TokenIndex} {scope scope' : ScopeOccurrenceId} {inner : TreeMap UnitKey Unit compare}
    {unit : UnitKey} : unit ∈ (index.insert scope inner).getD scope' ∅ ↔
      (scope = scope' ∧ unit ∈ inner) ∨ (scope ≠ scope' ∧ unit ∈ index.getD scope' ∅) := by
  rw [Std.ExtTreeMap.getD_insert]
  by_cases same : scope = scope'
  · subst same; simp
  · have apart : ¬ compare scope scope' = .eq := fun h => same (scope_eq_of_compare h)
    simp [apart, same]

theorem mem_getD_erase {index : TokenIndex} {scope scope' : ScopeOccurrenceId} {unit : UnitKey} :
    unit ∈ (index.erase scope).getD scope' ∅ ↔ scope ≠ scope' ∧ unit ∈ index.getD scope' ∅ := by
  rw [Std.ExtTreeMap.getD_erase]
  by_cases same : scope = scope'
  · subst same; simp
  · have apart : ¬ compare scope scope' = .eq := fun h => same (scope_eq_of_compare h)
    simp [apart, same]

theorem mem_tokensAdd {index : TokenIndex} {scope scope' : ScopeOccurrenceId} {unit unit' : UnitKey} :
    unit' ∈ (tokensAdd index scope unit).getD scope' ∅ ↔ (scope = scope' ∧ unit' = unit) ∨ unit' ∈ index.getD scope' ∅ := by
  unfold tokensAdd
  rw [mem_getD_insert, Std.ExtTreeMap.mem_insert]
  by_cases same : scope = scope'
  · subst same
    constructor
    · rintro (⟨-, h | h⟩ | ⟨h, -⟩)
      · exact .inl ⟨rfl, (unit_eq_of_compare h).symm⟩
      · exact .inr h
      · exact absurd rfl h
    · rintro (⟨-, rfl⟩ | h)
      · exact .inl ⟨rfl, .inl Std.ReflCmp.compare_self⟩
      · exact .inl ⟨rfl, .inr h⟩
  · simp [same]

theorem mem_tokensDrop {index : TokenIndex} {scope scope' : ScopeOccurrenceId} {unit unit' : UnitKey} :
    unit' ∈ (tokensDrop index scope unit).getD scope' ∅ ↔ unit' ∈ index.getD scope' ∅ ∧ ¬ (scope = scope' ∧ unit' = unit) := by
  unfold tokensDrop
  dsimp only
  split
  · next empty =>
    rw [mem_getD_erase]
    by_cases same : scope = scope'
    · subst same
      simp only [ne_eq, not_true_eq_false, false_and, true_and, false_iff, not_and, Classical.not_not]
      intro inside
      by_cases eq : unit' = unit
      · exact eq
      · have : unit' ∈ (index.getD scope ∅).erase unit :=
          Std.ExtTreeMap.mem_erase.mpr ⟨fun h => eq (unit_eq_of_compare h).symm, inside⟩
        rw [Std.ExtTreeMap.isEmpty_iff.mp empty] at this
        simp at this
    · simp [same]
  · rw [mem_getD_insert]
    by_cases same : scope = scope'
    · subst same
      simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false, Std.ExtTreeMap.mem_erase]
      constructor
      · rintro ⟨apart, inside⟩; exact ⟨inside, fun eq => apart (eq ▸ Std.ReflCmp.compare_self)⟩
      · rintro ⟨inside, apart⟩; exact ⟨fun h => apart (unit_eq_of_compare h).symm, inside⟩
    · simp [same]

/-- `index` once the token queued under `unit` in `queued`, if any, is taken off it. -/
abbrev tokensUnqueue (index : TokenIndex) (queued : TreeMap UnitKey Token compare) (unit : UnitKey) : TokenIndex :=
  tokensReplaced index ((queued[unit]?).map (·.busyScope)) unit

theorem mem_tokensUnqueue {index : TokenIndex} {queued : TreeMap UnitKey Token compare} {unit unit' : UnitKey}
    {scope : ScopeOccurrenceId} (indexed : TokensIndexedBy index queued) :
    unit' ∈ (tokensUnqueue index queued unit).getD scope ∅ ↔ unit' ≠ unit ∧ unit' ∈ index.getD scope ∅ := by
  unfold tokensUnqueue tokensReplaced
  cases found : queued[unit]? with
  | none =>
    simp only [Option.map_none]
    constructor
    · intro inside
      refine ⟨fun eq => ?_, inside⟩
      obtain ⟨token, at', -⟩ := (indexed scope unit').mp inside
      rw [eq, found] at at'
      cases at'
    · exact fun h => h.2
  | some old =>
    simp only [Option.map_some, mem_tokensDrop]
    constructor
    · rintro ⟨inside, other⟩
      refine ⟨fun eq => other ⟨?_, eq⟩, inside⟩
      obtain ⟨token, at', busy⟩ := (indexed scope unit').mp inside
      rw [eq, found] at at'
      cases at'
      exact busy
    · rintro ⟨apart, inside⟩; exact ⟨inside, fun h => apart h.2⟩

/-- Queueing `token` under `unit` moves the index by the token it replaces, if any, and the token itself. -/
theorem TokensIndexedBy.put {index : TokenIndex} {queued : TreeMap UnitKey Token compare} (indexed : TokensIndexedBy index queued)
    (unit : UnitKey) (token : Token) :
    TokensIndexedBy (tokensAdd (tokensUnqueue index queued unit) token.busyScope unit) (queued.insert unit token) := by
  intro scope unit'
  rw [mem_tokensAdd, mem_tokensUnqueue indexed, Std.ExtTreeMap.getElem?_insert]
  by_cases eq : unit' = unit
  · subst eq
    simp only [Std.ReflCmp.compare_self, ↓reduceIte, Option.some.injEq, exists_eq_left', and_true, ne_eq,
      not_true_eq_false, false_and, or_false]
  · have apart : ¬ compare unit unit' = .eq := fun h => eq (unit_eq_of_compare h).symm
    simp only [apart, ↓reduceIte, eq, and_false, false_or, ne_eq, not_false_eq_true, true_and]
    exact indexed scope unit'

/-- Taking the token under `unit` off the queue moves the index by it. -/
theorem TokensIndexedBy.take {index : TokenIndex} {queued : TreeMap UnitKey Token compare} (indexed : TokensIndexedBy index queued)
    (unit : UnitKey) : TokensIndexedBy (tokensUnqueue index queued unit) (queued.erase unit) := by
  intro scope unit'
  rw [mem_tokensUnqueue indexed, Std.ExtTreeMap.getElem?_erase]
  by_cases eq : unit' = unit
  · subst eq; simp
  · have apart : ¬ compare unit unit' = .eq := fun h => eq (unit_eq_of_compare h).symm
    simp only [apart, ↓reduceIte, ne_eq, eq, not_false_eq_true, true_and]
    exact indexed scope unit'

/-- Queueing a batch moves the index token by token: each key the batch queues under is its own
(`Laws.State.UnitKey.tokenUnit_inj`), so the token each replaces is the one `orig`, the queue before the batch, holds. -/
theorem TokensIndexedBy.queue {unit : UnitKey} {orig : TreeMap UnitKey Token compare} :
    ∀ (l : List (Token × Nat)) (index : TokenIndex) (queued : TreeMap UnitKey Token compare),
      TokensIndexedBy index queued → (∀ p ∈ l, queued[unit.tokenUnit p.2]? = orig[unit.tokenUnit p.2]?) →
      (l.map (·.2)).Nodup →
      TokensIndexedBy (l.foldl (fun tokens (token, index) =>
          tokensAdd (tokensReplaced tokens ((orig[unit.tokenUnit index]?).map (·.busyScope)) (unit.tokenUnit index))
            token.busyScope (unit.tokenUnit index)) index)
        (l.foldl (fun queued (token, index) => queued.insert (unit.tokenUnit index) token) queued)
  | [], _, _, indexed, _, _ => indexed
  | (token, i) :: rest, index, queued, indexed, agree, nodup => by
    simp only [List.foldl_cons]
    rw [← agree (token, i) List.mem_cons_self]
    obtain ⟨outside, nodup⟩ := List.nodup_cons.mp nodup
    refine TokensIndexedBy.queue rest _ _ (indexed.put (unit.tokenUnit i) token) (fun p member => ?_) nodup
    rw [Std.ExtTreeMap.getElem?_insert, ite_eq_right_iff.mpr fun same => ?_]
    · exact agree p (List.mem_cons_of_mem _ member)
    · have eq := (UnitKey.tokenUnit_inj.mp (unit_eq_of_compare same)).2
      have mapped := List.mem_map_of_mem (f := fun q : Token × Nat => q.2) member
      exact absurd (by rw [eq]; exact mapped) outside

/-! ## Taking the tokens of scope occurrences -/

theorem mem_keys_getD {index : TokenIndex} {scope : ScopeOccurrenceId} {unit : UnitKey} :
    unit ∈ (index.getD scope ∅).keys ↔ unit ∈ index.getD scope ∅ := Std.ExtTreeMap.mem_keys

/-- What `tokensTake` leaves and takes, from any start: the index without the scope occurrences it read, the keys under
them beside those it started with, and, for each scope occurrence, as many entries as it held keys, however often
`scopes` names it. -/
theorem tokensTake_fold : ∀ (scopes : List ScopeOccurrenceId) (acc : TokenIndex × List UnitKey × List ScopeOccurrenceId),
    (∀ scope unit, unit ∈ (scopes.foldl tokensTakeOne acc).1.getD scope ∅ ↔ scope ∉ scopes ∧ unit ∈ acc.1.getD scope ∅) ∧
    (∀ unit, unit ∈ (scopes.foldl tokensTakeOne acc).2.1 ↔ unit ∈ acc.2.1 ∨ ∃ scope ∈ scopes, unit ∈ acc.1.getD scope ∅) ∧
    (∀ x, (scopes.foldl tokensTakeOne acc).2.2.count x =
      acc.2.2.count x + if x ∈ scopes then (acc.1.getD x ∅).size else 0)
  | [], acc => ⟨fun _ _ => by simp, fun _ => by simp, fun _ => by simp⟩
  | sc :: rest, acc => by
    obtain ⟨left, keys, counts⟩ := tokensTake_fold rest (tokensTakeOne acc sc)
    simp only [List.foldl_cons]
    refine ⟨fun scope unit => ?_, fun unit => ?_, fun x => ?_⟩
    · rw [left, tokensTakeOne, mem_getD_erase, List.mem_cons]
      constructor
      · rintro ⟨out, apart, inside⟩; exact ⟨fun h => h.elim (fun eq => apart eq.symm) out, inside⟩
      · rintro ⟨out, inside⟩; exact ⟨fun h => out (.inr h), fun eq => out (.inl eq.symm), inside⟩
    · rw [keys, tokensTakeOne]
      simp only [List.mem_append, mem_keys_getD, List.mem_cons, exists_eq_or_imp, mem_getD_erase]
      constructor
      · rintro ((held | old) | ⟨scope, member, -, inside⟩)
        · exact .inr (.inl held)
        · exact .inl old
        · exact .inr (.inr ⟨scope, member, inside⟩)
      · rintro (old | held | ⟨scope, member, inside⟩)
        · exact .inl (.inr old)
        · exact .inl (.inl held)
        · by_cases same : sc = scope
          · subst same; exact .inl (.inl inside)
          · exact .inr ⟨scope, member, same, inside⟩
    · rw [counts, tokensTakeOne]
      simp only [List.count_append, List.map_const', List.count_replicate, Std.ExtTreeMap.length_keys, List.mem_cons,
        Std.ExtTreeMap.getD_erase]
      by_cases same : sc = x
      · subst same
        simp [Std.ReflCmp.compare_self]
        omega
      · have apart : ¬ compare sc x = .eq := fun h => same (scope_eq_of_compare h)
        have other : ¬ x = sc := fun h => same h.symm
        simp [apart, same, other]

theorem tokensTake_index {index : TokenIndex} {scopes : List ScopeOccurrenceId} {scope : ScopeOccurrenceId} {unit : UnitKey} :
    unit ∈ (tokensTake index scopes).1.getD scope ∅ ↔ scope ∉ scopes ∧ unit ∈ index.getD scope ∅ :=
  (tokensTake_fold scopes (index, [], [])).1 scope unit

theorem tokensTake_keys {index : TokenIndex} {scopes : List ScopeOccurrenceId} {unit : UnitKey} :
    unit ∈ (tokensTake index scopes).2.1 ↔ ∃ scope ∈ scopes, unit ∈ index.getD scope ∅ := by
  have := (tokensTake_fold scopes (index, [], [])).2.1 unit
  simpa [tokensTake] using this

theorem tokensTake_count {index : TokenIndex} {scopes : List ScopeOccurrenceId} (x : ScopeOccurrenceId) :
    (tokensTake index scopes).2.2.count x = if x ∈ scopes then (index.getD x ∅).size else 0 := by
  have := (tokensTake_fold scopes (index, [], [])).2.2 x
  simpa [tokensTake] using this

/-- The keys the index holds under `scopes` are those of the queued tokens that keep one of them busy. -/
theorem TokensIndexedBy.taken {index : TokenIndex} {queued : TreeMap UnitKey Token compare}
    (indexed : TokensIndexedBy index queued) (scopes : List ScopeOccurrenceId) (unit : UnitKey) :
    unit ∈ (tokensTake index scopes).2.1 ↔ ∃ token, queued[unit]? = some token ∧ token.busyScope ∈ scopes := by
  rw [tokensTake_keys]
  constructor
  · rintro ⟨scope, member, inside⟩
    obtain ⟨token, at', busy⟩ := (indexed scope unit).mp inside
    exact ⟨token, at', busy ▸ member⟩
  · rintro ⟨token, at', member⟩
    exact ⟨token.busyScope, member, (indexed _ unit).mpr ⟨token, at', rfl⟩⟩

/-- Erasing the keys the index holds under `scopes` is the filter of the queue by the scope occurrence each token keeps
busy: the clearing's token part read off the index (DC21). -/
theorem TokensIndexedBy.erase_taken {index : TokenIndex} {queued : TreeMap UnitKey Token compare}
    (indexed : TokensIndexedBy index queued) (scopes : List ScopeOccurrenceId) :
    (tokensTake index scopes).2.1.foldl (·.erase ·) queued = queued.filter fun _ token => !scopes.contains token.busyScope := by
  refine Std.ExtTreeMap.ext_getElem? fun unit => ?_
  rw [foldl_erase_getElem?, Std.ExtTreeMap.getElem?_filter']
  cases found : queued[unit]? with
  | none => simp
  | some token =>
    by_cases inside : token.busyScope ∈ scopes
    · have taken := (indexed.taken scopes unit).mpr ⟨token, found, inside⟩
      simp [taken, inside, Option.filter_some]
    · have untaken : unit ∉ (tokensTake index scopes).2.1 := fun taken => by
        obtain ⟨other, at', member⟩ := (indexed.taken scopes unit).mp taken
        rw [found] at at'
        cases at'
        exact inside member
      simp [untaken, inside, Option.filter_some]

/-- What clearing leaves of the index indexes what it leaves of the queue. -/
theorem TokensIndexedBy.cleared {index : TokenIndex} {queued : TreeMap UnitKey Token compare}
    (indexed : TokensIndexedBy index queued) (scopes : List ScopeOccurrenceId) :
    TokensIndexedBy (tokensTake index scopes).1 ((tokensTake index scopes).2.1.foldl (·.erase ·) queued) := by
  rw [indexed.erase_taken]
  intro scope unit
  rw [tokensTake_index, (indexed scope unit), Std.ExtTreeMap.getElem?_filter']
  constructor
  · rintro ⟨out, token, at', rfl⟩
    exact ⟨token, by simp [at', out], rfl⟩
  · rintro ⟨token, at', rfl⟩
    cases found : queued[unit]? with
    | none => simp [found] at at'
    | some other =>
      simp only [found, Option.filter_some] at at'
      split at at'
      · next keep =>
        cases at'
        exact ⟨by simpa using keep, token, rfl, rfl⟩
      · cases at'

/-- The index holds under a scope occurrence as many keys as the queue holds tokens that keep it busy. -/
theorem TokensIndexedBy.size {index : TokenIndex} {queued : TreeMap UnitKey Token compare}
    (indexed : TokensIndexedBy index queued) (scope : ScopeOccurrenceId) :
    (index.getD scope ∅).size = ((queued.toList.map (·.2)).filter (·.busyScope == scope)).length := by
  have perm : (index.getD scope ∅).keys.Perm ((queued.toList.filter (·.2.busyScope == scope)).map (·.1)) := by
    refine (List.perm_ext_iff_of_nodup Std.ExtTreeMap.nodup_keys ?_).mpr fun unit => ?_
    · exact (List.pairwise_map.mpr ((Std.ExtTreeMap.distinct_keys_toList).sublist List.filter_sublist)).imp
        Std.ReflCmp.ne_of_cmp_ne_eq
    · rw [mem_keys_getD, indexed scope unit]
      simp only [List.mem_map, List.mem_filter, beq_iff_eq, Prod.exists, exists_and_right, exists_eq_right,
        Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some]
  rw [← Std.ExtTreeMap.length_keys, perm.length_eq, List.length_map, List.filter_map, List.length_map]
  rfl

/-! ## The writers that start and end a closure -/

/-- The scope occurrences `tokensTake` reads off name each queued token that keeps one of them busy once, as the busy
index counts it. -/
theorem TokensIndexedBy.taken_count {index : TokenIndex} {queued : TreeMap UnitKey Token compare}
    (indexed : TokensIndexedBy index queued) (scopes : List ScopeOccurrenceId) (x : ScopeOccurrenceId) :
    (tokensTake index scopes).2.2.count x =
      (((queued.toList.map (·.2)).filter (scopes.contains ·.busyScope)).map (·.busyScope)).count x := by
  rw [tokensTake_count]
  split
  · next inside =>
    rw [indexed.size]
    generalize queued.toList.map (·.2) = l
    induction l with
    | nil => rfl
    | cons t rest ih =>
      by_cases same : t.busyScope = x
      · subst same; simp [inside, ih]
      · by_cases held : t.busyScope ∈ scopes <;> simp [same, held, ih]
  · next outside =>
    refine (List.count_eq_zero.mpr ?_).symm
    simp only [List.mem_map, List.mem_filter, List.contains_iff_mem]
    rintro ⟨t, ⟨_, held⟩, rfl⟩
    exact outside held

theorem TokensIndexedBy.empty : TokensIndexedBy ∅ ∅ := fun _ _ => by simp

end Kernel.Laws.State
