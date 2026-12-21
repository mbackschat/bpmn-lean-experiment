module

public import Kernel.Laws.State.Keyed
public import Kernel.Laws.State.Map

/-! # Laws of the kernel state: counting a family's entries through a map write

How many entries a family of a keyed map yields, before and after a writer inserts, erases or filters it: the
arithmetic every counted index (`BusyCounted`, `ReachCounted`) keeps per owner primitive (`Kernel.Laws.State.BusyIndex`,
`Kernel.Laws.State.ReachKept`). Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

open Kernel
open Kernel.Laws.State.Keyed

theorem count_flatMap_filter {α β : Type} [BEq β] [LawfulBEq β] (l : List α) (p : α → Bool) (f : α → List β) (x : β) :
    ((l.filter p).flatMap f).count x + ((l.filter fun a => !p a).flatMap f).count x = (l.flatMap f).count x := by
  induction l with
  | nil => rfl
  | cons a rest ih => cases h : p a <;> simp [h, List.count_append] <;> omega

/-- A keyed map's values under one key are its lookup there. -/
theorem values_filter_key {κ : Type} [DecidableEq κ] [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] {ν : Type}
    {key : ν → κ} {m : TreeMap κ ν compare} (keyed : KeyedOn key m) (k : κ) :
    ((values m).filter fun v => key v == k).Perm (m[k]?).toList := by
  have nodup : (values m).Nodup := nodup_of_map (values_nodup keyed)
  rw [List.perm_ext_iff_of_nodup (nodup.filter _) (by cases m[k]? <;> simp)]
  intro v
  rw [List.mem_filter, mem_values_keyed keyed, beq_iff_eq]
  constructor
  · rintro ⟨found, rfl⟩; simp [found]
  · intro member
    cases h : m[k]? with
    | none => simp [h] at member
    | some w =>
      simp only [h, Option.toList_some, List.mem_singleton] at member
      subst member
      exact ⟨keyed k v h ▸ h, keyed k v h⟩

/-- Inserting under a key moves a keyed map's entries by the new value's, less the replaced one's. -/
theorem count_flatMap_insert {κ : Type} [DecidableEq κ] [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] {ν : Type}
    {key : ν → κ} {m : TreeMap κ ν compare} (keyed : KeyedOn key m) {k : κ} {new : ν} (named : key new = k)
    {β : Type} [BEq β] [LawfulBEq β] (f : ν → List β) (x : β) :
    ((values (m.insert k new)).flatMap f).count x + ((m[k]?).toList.flatMap f).count x =
      ((values m).flatMap f).count x + (f new).count x := by
  rw [(List.Perm.flatMap_right f (Keyed.values_insert_perm keyed named)).count_eq,
    ← (List.Perm.flatMap_right f (values_filter_key keyed k)).count_eq,
    ← count_flatMap_filter (values m) (fun v => key v == k) f x]
  simp only [List.flatMap_append, List.count_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, bne]
  omega

/-- Erasing a key drops a keyed map's entries by the erased value's. -/
theorem count_flatMap_erase {κ : Type} [DecidableEq κ] [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] {ν : Type}
    {key : ν → κ} {m : TreeMap κ ν compare} (keyed : KeyedOn key m) (k : κ) {β : Type} [BEq β] [LawfulBEq β] (f : ν → List β)
    (x : β) :
    ((values (m.erase k)).flatMap f).count x + ((m[k]?).toList.flatMap f).count x = ((values m).flatMap f).count x := by
  have erased : values (m.erase k) = (values m).filter fun v => !(key v == k) := by
    rw [← values_filter_val]
    congr 1
    apply Std.ExtTreeMap.ext_getElem?
    intro a
    rw [Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_filter']
    by_cases same : compare k a = .eq
    · have := Std.LawfulEqCmp.eq_of_compare same; subst this
      cases found : m[k]? with
      | none => simp
      | some v => simp [Option.filter, keyed k v found]
    · simp only [same, ite_false]
      cases found : m[a]? with
      | none => rfl
      | some v =>
        have apart : key v ≠ k := fun h => same (by rw [← h, keyed a v found]; exact Std.ReflCmp.compare_self)
        simp [Option.filter, apart]
  rw [erased, ← (List.Perm.flatMap_right f (values_filter_key keyed k)).count_eq, Nat.add_comm]
  exact count_flatMap_filter (values m) (fun v => key v == k) f x

/-- Dropping, from a list, only elements with no entries keeps its count. -/
theorem count_flatMap_filter_nil {α β : Type} [BEq β] [LawfulBEq β] (l : List α) (p : α → Bool) (f : α → List β)
    (empty : ∀ a ∈ l, p a = false → f a = []) (x : β) :
    ((l.filter p).flatMap f).count x = (l.flatMap f).count x := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    have tail := ih fun b inside => empty b (List.mem_cons_of_mem _ inside)
    cases h : p a
    · simp [h, empty a (List.mem_cons_self ..) h, tail]
    · simp [h, List.count_append, tail]

/-- Counting what a function of each entry yields over a map's entries, before and after inserting one: the inserted
entry's yield replaces the yield of the entry it displaces. -/
theorem count_flatMap_insert_pair {κ α β : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] [BEq α] [LawfulBEq α]
    (m : TreeMap κ β compare) (k : κ) (v : β) (f : κ → β → List α) (x : α) :
    ((m.insert k v).toList.flatMap fun p => f p.1 p.2).count x + ((m[k]?).toList.flatMap (f k)).count x =
      (m.toList.flatMap fun p => f p.1 p.2).count x + (f k v).count x := by
  have inserted := ((toList_insert_perm_erase (m := m) (unit := k) (value := v)).flatMap_right fun p => f p.1 p.2).count_eq x
  cases found : m[k]? with
  | none =>
    have same : m.erase k = m := Std.ExtTreeMap.ext_getElem? fun a => by
      rw [Std.ExtTreeMap.getElem?_erase]
      split
      · rename_i h; rw [← Std.LawfulEqCmp.eq_of_compare h, found]
      · rfl
    rw [same] at inserted
    simp only [List.flatMap_cons, List.count_append] at inserted
    simp only [Option.toList_none, List.flatMap_nil, List.count_nil]
    omega
  | some old =>
    have erased := ((toList_erase_perm found).flatMap_right fun p => f p.1 p.2).count_eq x
    simp only [List.flatMap_cons, List.count_append] at inserted erased
    simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    omega

/-- Erasing a key drops a map's entries by what the erased entry yields. -/
theorem count_flatMap_erase_pair {κ α β : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] [BEq α] [LawfulBEq α]
    (m : TreeMap κ β compare) (k : κ) (f : κ → β → List α) (x : α) :
    ((m.erase k).toList.flatMap fun p => f p.1 p.2).count x + ((m[k]?).toList.flatMap (f k)).count x =
      (m.toList.flatMap fun p => f p.1 p.2).count x := by
  cases found : m[k]? with
  | none =>
    have same : m.erase k = m := Std.ExtTreeMap.ext_getElem? fun a => by
      rw [Std.ExtTreeMap.getElem?_erase]
      split
      · rename_i h; rw [← Std.LawfulEqCmp.eq_of_compare h, found]
      · rfl
    simp [same]
  | some old =>
    have erased := ((toList_erase_perm found).flatMap_right fun p => f p.1 p.2).count_eq x
    simp only [List.flatMap_cons, List.count_append] at erased
    simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    omega

/-! ## A count map's two writers

`countMark` and `countUnmark` move a count map by a list's multiplicities, so a count map that counts a family before
a writer counts it after when the writer moves it by the entries it adds and removes (`countMark_shift`). -/

section Counts

variable {κ : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] [DecidableEq κ]

theorem countMark_getD (count : TreeMap κ Nat compare) (keys : List κ) (x : κ) :
    (countMark count keys).getD x 0 = count.getD x 0 + keys.count x := by
  induction keys generalizing count with
  | nil => rw [countMark_nil] <;> rfl
  | cons y rest ih =>
    rw [countMark_cons]
    rw [ih, Std.ExtTreeMap.getD_insert, List.count_cons]
    by_cases same : y = x
    · subst same; simp; omega
    · have apart : ¬ compare y x = .eq := fun h => same (Std.LawfulEqCmp.eq_of_compare h)
      simp [apart, same]

theorem countUnmark_getD (count : TreeMap κ Nat compare) (keys : List κ) (x : κ) :
    (countUnmark count keys).getD x 0 = count.getD x 0 - keys.count x := by
  induction keys generalizing count with
  | nil => rw [countUnmark_nil] <;> rfl
  | cons y rest ih =>
    rw [countUnmark_cons]
    rw [ih, List.count_cons]
    by_cases same : y = x
    · subst same
      split
      · rw [Std.ExtTreeMap.getD_erase_self]; simp; omega
      · rw [Std.ExtTreeMap.getD_insert_self]; simp; omega
    · have apart : ¬ compare y x = .eq := fun h => same (Std.LawfulEqCmp.eq_of_compare h)
      split
      · rw [Std.ExtTreeMap.getD_erase]; simp [apart, same]
      · rw [Std.ExtTreeMap.getD_insert]; simp [apart, same]

/-- A writer that adds the entries `added` and removes `removed` of a counted family, and moves its count map by them,
keeps it counted. -/
theorem countMark_shift {count : TreeMap κ Nat compare} {before after : List κ}
    (counted : ∀ x, count.getD x 0 = before.count x) (added removed : List κ)
    (moved : ∀ x, after.count x + removed.count x = before.count x + added.count x) :
    ∀ x, (countUnmark (countMark count added) removed).getD x 0 = after.count x := fun x => by
  rw [countUnmark_getD, countMark_getD, counted x]
  have := moved x
  omega

/-- As `countMark_shift`, unmarking first: the removed entries are some of the family's. -/
theorem countUnmark_shift {count : TreeMap κ Nat compare} {before after : List κ}
    (counted : ∀ x, count.getD x 0 = before.count x) (added removed : List κ)
    (within : ∀ x, removed.count x ≤ before.count x)
    (moved : ∀ x, after.count x + removed.count x = before.count x + added.count x) :
    ∀ x, (countMark (countUnmark count removed) added).getD x 0 = after.count x := fun x => by
  rw [countMark_getD, countUnmark_getD, counted x]
  have := moved x
  have := within x
  omega

/-- A count map built afresh counts its list. -/
theorem countMark_empty (keys : List κ) (x : κ) : (countMark (∅ : TreeMap κ Nat compare) keys).getD x 0 = keys.count x := by
  rw [countMark_getD]; simp

end Counts

section NoZero

variable {κ : Type} [Ord κ] [Std.TransOrd κ]

theorem countMark_noZero {m : TreeMap κ Nat compare} (full : ∀ k : κ, m[k]? ≠ some 0) (keys : List κ) :
    ∀ k : κ, (countMark m keys)[k]? ≠ some 0 := by
  induction keys generalizing m with
  | nil => rwa [countMark_nil]
  | cons key rest ih =>
    rw [countMark_cons]
    refine ih fun x found => ?_
    rw [Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · exact Nat.succ_ne_zero _ (Option.some.inj found)
    · exact full x found

theorem countUnmark_noZero {m : TreeMap κ Nat compare} (full : ∀ k : κ, m[k]? ≠ some 0) (keys : List κ) :
    ∀ k : κ, (countUnmark m keys)[k]? ≠ some 0 := by
  induction keys generalizing m with
  | nil => rwa [countUnmark_nil]
  | cons key rest ih =>
    rw [countUnmark_cons]
    refine ih fun x found => ?_
    split at found
    · rw [Std.ExtTreeMap.getElem?_erase] at found
      split at found
      · cases found
      · exact full x found
    · rw [Std.ExtTreeMap.getElem?_insert] at found
      split at found
      · have := Option.some.inj found
        omega
      · exact full x found

end NoZero

/-! ## Gathering indexes with no empty entry

A nested index stores no empty inner map where each writer erases the entry it empties (`reachUnmark`,
`holdersUnmark`, `retainedUnmark`), so with its coherence law the index is the literal map of its content. -/

/-- No entry of a gathering index is an empty map. -/
abbrev NoEmptyEntries {κ ι β : Type} [Ord κ] [Std.TransOrd κ] [Ord ι] [Std.TransOrd ι]
    (m : TreeMap κ (TreeMap ι β compare) compare) : Prop :=
  ∀ (k : κ) inner, m[k]? = some inner → inner ≠ ∅

section NoEmpty

variable {κ ι β : Type} [Ord κ] [Std.TransOrd κ] [Ord ι] [Std.TransOrd ι]

theorem NoEmptyEntries.insert {m : TreeMap κ (TreeMap ι β compare) compare} (full : NoEmptyEntries m) (k : κ)
    {inner : TreeMap ι β compare} (some_ : inner ≠ ∅) : NoEmptyEntries (m.insert k inner) := by
  intro x found at_
  rw [Std.ExtTreeMap.getElem?_insert] at at_
  split at at_
  · exact Option.some.inj at_ ▸ some_
  · exact full x _ at_

theorem NoEmptyEntries.erase {m : TreeMap κ (TreeMap ι β compare) compare} (full : NoEmptyEntries m) (k : κ) :
    NoEmptyEntries (m.erase k) := by
  intro x found at_
  rw [Std.ExtTreeMap.getElem?_erase] at at_
  split at at_
  · cases at_
  · exact full x _ at_

theorem insert_ne_empty (m : TreeMap ι β compare) (k : ι) (v : β) : m.insert k v ≠ ∅ := fun none_ => by
  have : (m.insert k v)[k]? = some v := Std.ExtTreeMap.getElem?_insert_self
  rw [none_] at this; simp at this

theorem NoEmptyEntries.rest {m : TreeMap κ (TreeMap ι β compare) compare} (full : NoEmptyEntries m) (k : κ)
    (inner : TreeMap ι β compare) : NoEmptyEntries (if inner.isEmpty then m.erase k else m.insert k inner) := by
  split
  · exact full.erase k
  · rename_i some_
    exact full.insert k fun none_ => some_ (by rw [none_]; simp)

theorem NoEmptyEntries.fold {α : Type} {f : TreeMap κ (TreeMap ι β compare) compare → α → TreeMap κ (TreeMap ι β compare) compare}
    (step : ∀ m a, NoEmptyEntries m → NoEmptyEntries (f m a)) :
    ∀ (xs : List α) {m : TreeMap κ (TreeMap ι β compare) compare}, NoEmptyEntries m → NoEmptyEntries (xs.foldl f m)
  | [], _, full => full
  | x :: xs, _, full => NoEmptyEntries.fold step xs (step _ x full)

end NoEmpty

end Kernel.Laws.State
