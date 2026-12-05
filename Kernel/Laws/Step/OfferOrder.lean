module

public import Kernel.Laws.State.ParkedWalk

/-! # Laws of the order the parked joins are offered in (DC14, DC16, DC21)

A stable sort of a list already in a strict secondary order is the lexicographic order of the sort key and the
secondary order (`mergeSort_lex`), and two lists in one strict order holding the same members are one (`eq_of_sorted`),
so a queue keyed by offer places reads the order `Step.offerKeys` sorts in. Nothing executable imports this module.
-/

@[expose] public section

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
