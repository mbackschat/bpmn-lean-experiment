module

public import Kernel.Laws.State.ParkedOrder

/-! # Laws of the order the parked joins are offered in (DC14, DC16, DC21)

A stable sort of a list already in a strict secondary order is the lexicographic order of the sort key and the
secondary order (`mergeSort_lex`), and two lists in one strict order holding the same members are one (`eq_of_sorted`),
so a queue keyed by offer places reads the order `Step.offerKeys` sorts in. Nothing executable imports this module.
-/

@[expose] public section

/-! ## Laws of the parking order index's bucket walks (DC21)

What `ParkedIndex.bucketsAbove` reads: with fuel for the places above its cursor it reads past every bucket it enters
(`bucketsAbove_fuel`), finds a bucket for every place its predicate admits up to it (`bucketsAbove_complete`), lists only
places of the index, in strictly increasing order (`bucketsAbove_sorted`), and reads of the index only the places its
predicate admits (`bucketsAbove_congr`). So the join slots (`Step.joinSlots`) and those of a scope occurrence
(`Step.scopeSlots`) are the slots of the index's places, in key order, and a scope occurrence's buckets depend only on its
own places.
-/

namespace Kernel.Laws.State

open Kernel

/-- How many places of `m` lie above `c`: the measure a walk above `c` spends its fuel against. -/
def placesAbove (m : ParkedIndex) (c : ParkedPlace) : Nat :=
  ((m.toList.map (·.1)).filter fun x => compare c x == .lt).length

theorem filter_length_le {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, q x = true → p x = true) → (l.filter q).length ≤ (l.filter p).length
  | [], _ => by simp only [List.filter_nil, List.length_nil, Std.le_refl]
  | x :: rest, imp => by
    have ih := filter_length_le (l := rest) fun y member => imp y (.tail _ member)
    by_cases hq : q x = true
    · have hp := imp x (.head _) hq
      simp only [List.filter_cons, hq, hp, ite_true, List.length_cons]
      omega
    · by_cases hp : p x = true <;> simp only [List.filter_cons, hq, hp, ite_true, ite_false, Bool.false_eq_true,
        List.length_cons] <;> omega

theorem filter_length_lt {α : Type} {p q : α → Bool} {k : α} (pk : p k = true) (qk : q k = false) :
    ∀ {l : List α}, (∀ x ∈ l, q x = true → p x = true) → k ∈ l → (l.filter q).length < (l.filter p).length
  | [], _, member => by cases member
  | x :: rest, imp, member => by
    have restImp : ∀ y ∈ rest, q y = true → p y = true := fun y inside => imp y (.tail _ inside)
    rcases List.mem_cons.mp member with rfl | later
    · have le := filter_length_le restImp
      simp only [List.filter_cons, qk, pk, ite_true, Bool.false_eq_true, ite_false, List.length_cons]
      omega
    · have lt := filter_length_lt pk qk restImp later
      by_cases hq : q x = true
      · have hp := imp x (.head _) hq
        simp only [List.filter_cons, hq, hp, ite_true, List.length_cons]
        omega
      · by_cases hp : p x = true <;> simp only [List.filter_cons, hq, hp, ite_true, ite_false, Bool.false_eq_true,
          List.length_cons] <;> omega

/-- A walk step past the bucket of a place `k` above `c` leaves fewer places above it. -/
theorem placesAbove_lt {m : ParkedIndex} {c k : ParkedPlace} (member : (m[k]?).isSome = true) (above : compare c k = .lt)
    (tag : k.tie.tag < 3) : placesAbove m (ParkedPlace.bucketEdge 3 k.scope k.element k.flow) < placesAbove m c := by
  have top := lt_top (p := k) ⟨rfl, rfl, rfl⟩ tag
  refine filter_length_lt (k := k) (by simpa only [beq_iff_eq] using above) ?_ (fun x _ ex => ?_) (Range.mem_keys.mpr member)
  · simp only [Std.OrientedCmp.gt_of_lt top, Ordering.gt_beq_lt]
  · simpa only [beq_iff_eq] using Std.TransCmp.lt_trans (Std.TransCmp.lt_trans above top) (by simpa only [beq_iff_eq] using ex)

/-- With no place above it, a walk reads nothing. -/
theorem getKeyGT?_none_of_placesAbove {m : ParkedIndex} {c : ParkedPlace} (none : placesAbove m c = 0) :
    m.getKeyGT? c = Option.none := by
  rw [Range.getKeyGT?_eq]
  apply List.find?_eq_none.mpr
  intro x member found
  have : x ∈ (m.toList.map (·.1)).filter fun x => compare c x == .lt := List.mem_filter.mpr ⟨member, found⟩
  rw [List.eq_nil_of_length_eq_zero none] at this
  cases this

/-- Every place of the index is no bound: its tie's tag is 1 or 2. -/
abbrev Tagged (m : ParkedIndex) : Prop := ∀ k : ParkedPlace, (m[k]?).isSome = true → k.tie.tag ≠ 0 ∧ k.tie.tag < 3

/-- **A walk with fuel for the places above its cursor reads as with any more.** -/
theorem bucketsAbove_fuel {m : ParkedIndex} {inside : ParkedPlace → Bool} (tagged : Tagged m) :
    ∀ (n n' : Nat) (c : ParkedPlace), placesAbove m c ≤ n → placesAbove m c ≤ n' →
      m.bucketsAbove inside n c = m.bucketsAbove inside n' c := by
  intro n
  induction n with
  | zero =>
    intro n' c size _
    have none := getKeyGT?_none_of_placesAbove (Nat.le_zero.mp size)
    cases n' with
    | zero => rfl
    | succ n' => simp only [Laws.State.bucketsAbove_zero, Laws.State.bucketsAbove_succ, none]
  | succ n ih =>
    intro n' c size size'
    cases n' with
    | zero =>
      have none := getKeyGT?_none_of_placesAbove (Nat.le_zero.mp size')
      simp only [Laws.State.bucketsAbove_zero, Laws.State.bucketsAbove_succ, none]
    | succ n' =>
      simp only [Laws.State.bucketsAbove_succ]
      cases got : m.getKeyGT? c with
      | none => rfl
      | some k =>
        obtain ⟨member, above, _⟩ := Range.getKeyGT?_some got
        have fewer := placesAbove_lt member above (tagged k member).2
        simp only
        split
        · rw [ih n' _ (by omega) (by omega)]
        · rfl

/-- **A walk lists places of the index above its cursor, in strictly increasing order, each admitted.** -/
theorem bucketsAbove_sorted {m : ParkedIndex} {inside : ParkedPlace → Bool} (tagged : Tagged m) :
    ∀ (n : Nat) (c : ParkedPlace), (m.bucketsAbove inside n c).Pairwise (fun a b => compare a b = .lt) ∧
      ∀ p ∈ m.bucketsAbove inside n c, (m[p]?).isSome = true ∧ compare c p = .lt ∧ inside p = true := by
  intro n
  induction n with
  | zero => intro c; simp only [Laws.State.bucketsAbove_zero, List.Pairwise.nil, List.not_mem_nil,
      Std.ExtTreeMap.isSome_getElem?_eq_contains, Std.ExtTreeMap.contains_iff_mem, false_implies, implies_true, and_self]
  | succ n ih =>
    intro c
    simp only [Laws.State.bucketsAbove_succ]
    cases got : m.getKeyGT? c with
    | none => simp only [List.Pairwise.nil, List.not_mem_nil, Std.ExtTreeMap.isSome_getElem?_eq_contains,
        Std.ExtTreeMap.contains_iff_mem, false_implies, implies_true, and_self]
    | some k =>
      obtain ⟨member, above, _⟩ := Range.getKeyGT?_some got
      simp only
      split
      · rename_i admitted
        obtain ⟨sorted, later⟩ := ih (ParkedPlace.bucketEdge 3 k.scope k.element k.flow)
        have top := lt_top (p := k) ⟨rfl, rfl, rfl⟩ (tagged k member).2
        refine ⟨List.pairwise_cons.mpr ⟨fun p inside => Std.TransCmp.lt_trans top (later p inside).2.1, sorted⟩, ?_⟩
        intro p inside
        rcases List.mem_cons.mp inside with rfl | rest
        · exact ⟨member, above, admitted⟩
        · obtain ⟨m', a', i'⟩ := later p rest
          exact ⟨m', Std.TransCmp.lt_trans (Std.TransCmp.lt_trans above top) a', i'⟩
      · simp only [List.Pairwise.nil, List.not_mem_nil, Std.ExtTreeMap.isSome_getElem?_eq_contains,
          Std.ExtTreeMap.contains_iff_mem, false_implies, implies_true, and_self]

/-- **A walk from a bucket's bound lists each bucket's first place.** -/
theorem bucketsAbove_first {m : ParkedIndex} {inside : ParkedPlace → Bool} (tagged : Tagged m) :
    ∀ (n tag : Nat) (scope : ScopeOccurrenceId) (element : ElementId) (flow : FlowId), tag = 0 ∨ tag = 3 →
      ∀ p ∈ m.bucketsAbove inside n (ParkedPlace.bucketEdge tag scope element flow), ∀ q, (m[q]?).isSome = true →
        InBucket q p.scope p.element p.flow → compare p q ≠ .gt := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ p listed; rw [Laws.State.bucketsAbove_zero] at listed; cases listed
  | succ n ih =>
    intro tag scope element flow edge p listed q member bucket
    simp only [Laws.State.bucketsAbove_succ] at listed
    cases got : m.getKeyGT? (ParkedPlace.bucketEdge tag scope element flow) with
    | none => rw [got] at listed; cases listed
    | some k =>
      obtain ⟨kMember, above, nearest⟩ := Range.getKeyGT?_some got
      rw [got] at listed
      simp only at listed
      split at listed
      · rcases List.mem_cons.mp listed with rfl | later
        · cases order : compare (ParkedPlace.bucketEdge tag scope element flow) q with
          | lt => exact nearest q member order
          | eq | gt =>
            exfalso
            have low : compare q (ParkedPlace.bucketEdge tag scope element flow) ≠ .gt := by
              rw [Std.OrientedCmp.eq_swap (cmp := compare), order]; simp [Ordering.swap]
            have own := sandwich bucket ⟨rfl, rfl, rfl⟩ low (by rw [above]; simp)
            obtain ⟨scopes, elements, flows⟩ := own
            rw [bucketEdge_scope] at scopes
            rw [bucketEdge_element] at elements
            rw [bucketEdge_flow] at flows
            rw [scopes, elements, flows] at order above
            rcases edge with rfl | rfl
            · rw [bound_lt bucket (tagged q member).1] at order
              cases order
            · rw [Std.OrientedCmp.eq_swap (cmp := compare), lt_top (p := p) ⟨rfl, rfl, rfl⟩ (tagged p kMember).2] at above
              cases above
        · exact ih 3 _ _ _ (.inr rfl) p later q member bucket
      · cases listed

/-- **A walk with fuel for the places above its cursor finds the bucket of every place it admits up to it.** -/
theorem bucketsAbove_complete {m : ParkedIndex} {inside : ParkedPlace → Bool} (tagged : Tagged m) :
    ∀ (n : Nat) (c : ParkedPlace), placesAbove m c ≤ n → ∀ k, (m[k]?).isSome = true → compare c k = .lt →
      (∀ x, (m[x]?).isSome = true → compare c x = .lt → compare x k ≠ .gt → inside x = true) →
      ∃ p ∈ m.bucketsAbove inside n c, InBucket k p.scope p.element p.flow := by
  intro n
  induction n with
  | zero =>
    intro c size k member above _
    have none := getKeyGT?_none_of_placesAbove (Nat.le_zero.mp size)
    exact absurd (Range.getKeyGT?_none none k member) (by simp only [above, ne_eq, not_true_eq_false, not_false_eq_true])
  | succ n ih =>
    intro c size k member above admits
    simp only [Laws.State.bucketsAbove_succ]
    cases got : m.getKeyGT? c with
    | none => exact absurd (Range.getKeyGT?_none got k member) (by simp only [above, ne_eq, not_true_eq_false,
        not_false_eq_true])
    | some p =>
      obtain ⟨pMember, pAbove, nearest⟩ := Range.getKeyGT?_some got
      have pk := nearest k member above
      have admitted := admits p pMember pAbove pk
      simp only [admitted, ite_true]
      by_cases same : InBucket k p.scope p.element p.flow
      · exact ⟨p, .head _, same⟩
      · have pk : compare p k = .lt := by
          cases h : compare p k with
          | lt => rfl
          | gt => exact absurd h pk
          | eq => exact absurd (by rw [Std.LawfulEqOrd.eq_of_compare h]; exact ⟨rfl, rfl, rfl⟩) same
        have edge := edge_lt_of_apart pk same
        have fewer := placesAbove_lt pMember pAbove (tagged p pMember).2
        obtain ⟨q, found, bucket⟩ := ih _ (by omega) k member edge fun x xMember ex xk =>
          admits x xMember (Std.TransCmp.lt_trans (Std.TransCmp.lt_trans pAbove
            (lt_top (p := p) ⟨rfl, rfl, rfl⟩ (tagged p pMember).2)) ex) xk
        exact ⟨q, .tail _ found, bucket⟩

/-- The successor lookup, cut to the places a predicate admits, reads only those places, when the predicate admits every
place between the cursor and an admitted one. -/
theorem getKeyGT?_filter_congr {m m' : ParkedIndex} {P : ParkedPlace → Bool} {c : ParkedPlace}
    (agree : ∀ k, P k = true → ((m[k]?).isSome = true ↔ (m'[k]?).isSome = true))
    (convex : ∀ k k', compare c k = .lt → compare k k' ≠ .gt → P k' = true → P k = true) :
    (m.getKeyGT? c).filter P = (m'.getKeyGT? c).filter P := by
  have one : ∀ {m m' : ParkedIndex}, (∀ k, P k = true → ((m[k]?).isSome = true ↔ (m'[k]?).isSome = true)) →
      ∀ {k}, m.getKeyGT? c = some k → P k = true → m'.getKeyGT? c = some k := by
    intro m m' agree k got admitted
    obtain ⟨member, above, nearest⟩ := Range.getKeyGT?_some got
    have member' := (agree k admitted).mp member
    cases got' : m'.getKeyGT? c with
    | none => exact absurd (Range.getKeyGT?_none got' k member') (by simp only [above, ne_eq, not_true_eq_false,
        not_false_eq_true])
    | some k' =>
      obtain ⟨kMember', above', nearest'⟩ := Range.getKeyGT?_some got'
      have le' := nearest' k member' above
      have admitted' := convex k' k above' le' admitted
      have le := nearest k' ((agree k' admitted').mpr kMember') above'
      rw [RangeScopes.eq_of_le_le le le']
  cases got : m.getKeyGT? c with
  | none =>
    cases got' : m'.getKeyGT? c with
    | none => rfl
    | some k' =>
      cases admitted : P k'
      · simp only [Option.filter, admitted, Bool.false_eq_true, ↓reduceIte]
      · have := one (fun k a => (agree k a).symm) got' admitted
        rw [got] at this; cases this
  | some k =>
    cases admitted : P k
    · cases got' : m'.getKeyGT? c with
      | none => simp only [Option.filter, admitted, Bool.false_eq_true, ↓reduceIte]
      | some k' =>
        cases admitted' : P k'
        · simp only [Option.filter, admitted, Bool.false_eq_true, ↓reduceIte, admitted']
        · have := one (fun k a => (agree k a).symm) got' admitted'
          rw [got] at this
          cases this
          simp_all only [Std.ExtTreeMap.isSome_getElem?_eq_contains, Std.ExtTreeMap.contains_iff_mem, ne_eq,
              Bool.true_eq_false]
    · rw [one agree got admitted]

/-- The predecessor lookup, cut to the places a predicate admits, reads only those places, when the predicate admits
every place between an admitted one and the cursor. -/
theorem getKeyLT?_filter_congr {m m' : ParkedIndex} {P : ParkedPlace → Bool} {c : ParkedPlace}
    (agree : ∀ k, P k = true → ((m[k]?).isSome = true ↔ (m'[k]?).isSome = true))
    (convex : ∀ k k', compare c k = .gt → compare k' k ≠ .gt → P k' = true → P k = true) :
    (m.getKeyLT? c).filter P = (m'.getKeyLT? c).filter P := by
  have one : ∀ {m m' : ParkedIndex}, (∀ k, P k = true → ((m[k]?).isSome = true ↔ (m'[k]?).isSome = true)) →
      ∀ {k}, m.getKeyLT? c = some k → P k = true → m'.getKeyLT? c = some k := by
    intro m m' agree k got admitted
    obtain ⟨member, below, nearest⟩ := Range.getKeyLT?_some got
    have member' := (agree k admitted).mp member
    cases got' : m'.getKeyLT? c with
    | none => exact absurd (Range.getKeyLT?_none got' k member') (by simp only [below, ne_eq, not_true_eq_false,
        not_false_eq_true])
    | some k' =>
      obtain ⟨kMember', below', nearest'⟩ := Range.getKeyLT?_some got'
      have le' := nearest' k member' below
      have admitted' := convex k' k below' le' admitted
      have le := nearest k' ((agree k' admitted').mpr kMember') below'
      rw [RangeScopes.eq_of_le_le le' le]
  cases got : m.getKeyLT? c with
  | none =>
    cases got' : m'.getKeyLT? c with
    | none => rfl
    | some k' =>
      cases admitted : P k'
      · simp only [Option.filter, admitted, Bool.false_eq_true, ↓reduceIte]
      · have := one (fun k a => (agree k a).symm) got' admitted
        rw [got] at this; cases this
  | some k =>
    cases admitted : P k
    · cases got' : m'.getKeyLT? c with
      | none => simp only [Option.filter, admitted, Bool.false_eq_true, ↓reduceIte]
      | some k' =>
        cases admitted' : P k'
        · simp only [Option.filter, admitted, Bool.false_eq_true, ↓reduceIte, admitted']
        · have := one (fun k a => (agree k a).symm) got' admitted'
          rw [got] at this
          cases this
          simp_all only [Std.ExtTreeMap.isSome_getElem?_eq_contains, Std.ExtTreeMap.contains_iff_mem, ne_eq,
              Bool.true_eq_false]
    · rw [one agree got admitted]

/-- **A scope occurrence's walk reads only its places**: two indexes holding the same places of `scope` walk it alike,
under one fuel. -/
theorem bucketsAbove_congr {m m' : ParkedIndex} {scope : ScopeOccurrenceId}
    (agree : ∀ k : ParkedPlace, k.scope = scope → ((m[k]?).isSome = true ↔ (m'[k]?).isSome = true)) :
    ∀ (n : Nat) (c : ParkedPlace), c.scope = scope →
      m.bucketsAbove (·.scope == scope) n c = m'.bucketsAbove (·.scope == scope) n c := by
  intro n
  induction n with
  | zero => intros; rw [Laws.State.bucketsAbove_zero, Laws.State.bucketsAbove_zero]
  | succ n ih =>
    intro c inScope
    have filtered := getKeyGT?_filter_congr (m := m) (m' := m') (P := (·.scope == scope)) (c := c)
      (fun k admitted => agree k (by simpa only [beq_iff_eq] using admitted))
      (fun k k' ck kk' admitted => by
        simpa only [beq_iff_eq] using scope_between inScope (by simpa only [beq_iff_eq] using admitted) (by simp only [ck,
            ne_eq, reduceCtorEq, not_false_eq_true]) kk')
    simp only [Laws.State.bucketsAbove_succ]
    cases got : m.getKeyGT? c with
    | none =>
      cases got' : m'.getKeyGT? c with
      | none => rfl
      | some k' =>
        rw [got, got'] at filtered
        simp only [Option.filter] at filtered
        split at filtered
        · cases filtered
        · rename_i out; simp only [out, Bool.false_eq_true, ↓reduceIte]
    | some k =>
      cases got' : m'.getKeyGT? c with
      | none =>
        rw [got, got'] at filtered
        simp only [Option.filter] at filtered
        split at filtered
        · cases filtered
        · rename_i out; simp only [out, Bool.false_eq_true, ↓reduceIte]
      | some k' =>
        rw [got, got'] at filtered
        simp only [Option.filter] at filtered
        by_cases admitted : (k.scope == scope) = true
        · rw [ite_eq_left admitted] at filtered
          split at filtered
          · cases filtered
            simp only [admitted, ite_true]
            rw [ih _ (by simpa only [Laws.State.bucketEdge_def, beq_iff_eq] using admitted)]
          · cases filtered
        · rw [ite_eq_right admitted] at filtered
          split at filtered
          · cases filtered
          · rename_i out
            simp only [admitted, Bool.false_eq_true, ↓reduceIte, out]

end Kernel.Laws.State

namespace Kernel.Laws.Step

open List

theorem pair_sublist_or {α : Type} {a b : α} : ∀ {l : List α}, a ∈ l → b ∈ l → a ≠ b → [a, b] <+ l ∨ [b, a] <+ l
  | [], ma, _, _ => by cases ma
  | x :: rest, ma, mb, ne => by
    rcases List.mem_cons.mp ma with rfl | ma' <;> rcases List.mem_cons.mp mb with rfl | mb'
    · exact absurd rfl ne
    · exact .inl (.cons_cons _ (List.singleton_sublist.mpr mb'))
    · exact .inr (.cons_cons _ (List.singleton_sublist.mpr ma'))
    · rcases pair_sublist_or ma' mb' ne with h | h
      · exact .inl (.cons _ h)
      · exact .inr (.cons _ h)

theorem pair_sublist_both {α : Type} {a b : α} : ∀ {l : List α}, l.Nodup → [a, b] <+ l → [b, a] <+ l → False
  | [], _, ab, _ => by cases ab
  | x :: rest, nodup, ab, ba => by
    have ⟨notIn, nodup'⟩ := List.nodup_cons.mp nodup
    rcases List.sublist_cons_iff.mp ab with ab' | ⟨r, eq, rest'⟩ <;>
      rcases List.sublist_cons_iff.mp ba with ba' | ⟨r', eq', rest''⟩
    · exact pair_sublist_both nodup' ab' ba'
    · cases eq'; exact notIn ((ab'.subset) (by simp))
    · cases eq; exact notIn ((ba'.subset) (by simp))
    · cases eq; cases eq'
      exact notIn (rest'.subset (by simp))

/-- A stable sort by a total preorder `le` of a list in the strict order `r` orders by `le`, then by `r`. -/
theorem mergeSort_lex {α : Type} {le : α → α → Bool} {r : α → α → Prop}
    (trans : ∀ a b c, le a b → le b c → le a c) (total : ∀ a b, le a b || le b a) (irrefl : ∀ a, ¬ r a a)
    {l : List α} (sorted : l.Pairwise r) :
    (l.mergeSort le).Pairwise (fun a b => le a b ∧ (le b a → r a b)) := by
  have nodup : l.Nodup := sorted.imp fun {a b} (rab : r a b) (eq : a = b) => by subst eq; exact irrefl _ rab
  have nodup' : (l.mergeSort le).Nodup := (List.mergeSort_perm l le).symm.nodup_iff.mp nodup
  refine List.pairwise_iff_forall_sublist.mpr fun {a b} ab => ⟨?_, fun ba => ?_⟩
  · exact List.pairwise_iff_forall_sublist.mp (List.pairwise_mergeSort trans total l) ab
  · have ne : a ≠ b := fun eq => by
      cases eq
      have := nodup'.sublist ab
      simp at this
    have ma : a ∈ l := List.mem_mergeSort.mp (ab.subset (by simp))
    have mb : b ∈ l := List.mem_mergeSort.mp (ab.subset (by simp))
    rcases pair_sublist_or ma mb ne with h | h
    · exact List.pairwise_iff_forall_sublist.mp sorted h
    · exact (pair_sublist_both nodup' ab (List.pair_sublist_mergeSort trans total ba h)).elim

/-- Two lists in one strict order holding the same members are one. -/
theorem eq_of_sorted {α : Type} {r : α → α → Prop} (irrefl : ∀ a, ¬ r a a) (asymm : ∀ a b, r a b → ¬ r b a)
    {l m : List α} (sl : l.Pairwise r) (sm : m.Pairwise r) (same : ∀ a, a ∈ l ↔ a ∈ m) : l = m := by
  have nl : l.Nodup := sl.imp fun {a b} (rab : r a b) (eq : a = b) => by subst eq; exact irrefl _ rab
  have nm : m.Nodup := sm.imp fun {a b} (rab : r a b) (eq : a = b) => by subst eq; exact irrefl _ rab
  have perm : l.Perm m := (List.perm_ext_iff_of_nodup nl nm).mpr same
  exact List.Perm.eq_of_pairwise (le := fun a b => r a b) (fun a b _ _ ab ba => (asymm a b ab ba).elim) sl sm perm

end Kernel.Laws.Step
