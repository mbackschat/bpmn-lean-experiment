module

public import Kernel.State
public import Kernel.Laws.State.Busy
import all Kernel.State.Map

/-! # Laws of the kernel state: the closure's keyed queues

What the closure's unit-keyed families (DC4) hold, read as membership: the queued signals and tokens of a state are
the values of its keyed queues and the running micro-step's batch (`allSignals`, `allQueuedTokens`), and moving a
batch under a unit key (`State.queueBatch`), taking an entry off a queue and inserting a fresh key change them only as
sets. Nothing here reads a map's iteration order (KD7): every fact is a lookup or membership. Nothing executable
imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

open Kernel

/-! ## The count maps' upkeep

`countMark` and `countUnmark` as their folds, for the laws above this module (`Kernel.State.Map` keeps them hidden). -/

theorem countMark_def {κ : Type} [Ord κ] [Std.TransOrd κ] (count : TreeMap κ Nat compare) (keys : List κ) :
    countMark count keys = keys.foldl (fun count key => count.insert key (count.getD key 0 + 1)) count := by
  unfold countMark; rfl

theorem countUnmark_def {κ : Type} [Ord κ] [Std.TransOrd κ] (count : TreeMap κ Nat compare) (keys : List κ) :
    countUnmark count keys = keys.foldl (fun count key =>
      let n := count.getD key 0
      if n ≤ 1 then count.erase key else count.insert key (n - 1)) count := by
  unfold countUnmark; rfl

theorem countMark_nil {κ : Type} [Ord κ] [Std.TransOrd κ] (count : TreeMap κ Nat compare) : countMark count [] = count := by
  unfold countMark; rfl

theorem countMark_cons {κ : Type} [Ord κ] [Std.TransOrd κ] (count : TreeMap κ Nat compare) (key : κ) (rest : List κ) :
    countMark count (key :: rest) = countMark (count.insert key (count.getD key 0 + 1)) rest := by
  unfold countMark; rfl

theorem countUnmark_nil {κ : Type} [Ord κ] [Std.TransOrd κ] (count : TreeMap κ Nat compare) : countUnmark count [] = count := by
  unfold countUnmark; rfl

theorem countUnmark_cons {κ : Type} [Ord κ] [Std.TransOrd κ] (count : TreeMap κ Nat compare) (key : κ) (rest : List κ) :
    countUnmark count (key :: rest) =
      countUnmark (if count.getD key 0 ≤ 1 then count.erase key else count.insert key (count.getD key 0 - 1)) rest := by
  unfold countUnmark; rfl

/-- Every queued signal: the closure's queued signals, keyed by unit, then the running micro-step's batch. A membership
view, read only as a set: its order is the map's key order, which is no order of entry. -/
def allSignals (s : State) : List Signal := s.queuedSignals.toList.map (·.2) ++ s.batchSignals

/-- Every queued token, the closure's keyed ones then the running micro-step's batch: `State.allTokens` as a law reads
it (`Laws.State.allTokens_eq`), a membership view like `allSignals`. -/
def allQueuedTokens (s : State) : List Token := s.queuedTokens.toList.map (·.2) ++ s.batchTokens

variable {β : Type}

/-- A value of a unit-keyed map's entries is the value under some key. -/
theorem mem_values {m : TreeMap UnitKey β compare} {value : β} :
    value ∈ m.toList.map (·.2) ↔ ∃ unit : UnitKey, m[unit]? = some value := by
  simp only [List.mem_map]
  constructor
  · rintro ⟨⟨unit, value'⟩, inside, rfl⟩
    exact ⟨unit, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp inside⟩
  · rintro ⟨unit, found⟩
    exact ⟨(unit, value), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr found, rfl⟩

@[simp] theorem toList_empty : (∅ : TreeMap UnitKey β compare).toList = [] := by simp

theorem values_empty : (∅ : TreeMap UnitKey β compare).toList.map (·.2) = [] := by simp

/-- Inserting under a key adds the value and keeps every value under another key. -/
theorem mem_values_insert {m : TreeMap UnitKey β compare} {unit : UnitKey} {value other : β} :
    other ∈ (m.insert unit value).toList.map (·.2) → other = value ∨ other ∈ m.toList.map (·.2) := by
  rw [mem_values, mem_values]
  rintro ⟨key, found⟩
  rw [Std.ExtTreeMap.getElem?_insert] at found
  split at found
  · exact .inl (Option.some.inj found).symm
  · exact .inr ⟨key, found⟩

theorem mem_values_insert_self {m : TreeMap UnitKey β compare} {unit : UnitKey} {value : β} :
    value ∈ (m.insert unit value).toList.map (·.2) :=
  mem_values.mpr ⟨unit, by simp⟩

theorem mem_values_insert_of {m : TreeMap UnitKey β compare} {unit : UnitKey} {value other : β}
    (fresh : m[unit]? = none) (inside : other ∈ m.toList.map (·.2)) : other ∈ (m.insert unit value).toList.map (·.2) := by
  obtain ⟨key, found⟩ := mem_values.mp inside
  refine mem_values.mpr ⟨key, ?_⟩
  rw [Std.ExtTreeMap.getElem?_insert]
  split
  · next same => rw [Std.LawfulEqOrd.eq_of_compare same] at fresh; simp [fresh] at found
  · exact found

/-- Erasing a key keeps only values under other keys. -/
theorem mem_values_erase {m : TreeMap UnitKey β compare} {unit : UnitKey} {value : β} :
    value ∈ (m.erase unit).toList.map (·.2) → value ∈ m.toList.map (·.2) := by
  rw [mem_values, mem_values]
  rintro ⟨key, found⟩
  rw [Std.ExtTreeMap.getElem?_erase] at found
  split at found
  · simp at found
  · exact ⟨key, found⟩

/-- An entry left after erasing a key was there, under another key. -/
theorem getElem?_of_erase {m : TreeMap UnitKey β compare} {unit key : UnitKey} {value : β}
    (found : (m.erase unit)[key]? = some value) : m[key]? = some value ∧ key ≠ unit := by
  rw [Std.ExtTreeMap.getElem?_erase] at found
  split at found
  · simp at found
  · next other => exact ⟨found, fun same => other (same ▸ Std.ReflCmp.compare_self)⟩

/-- A map lists each entry once. -/
theorem toList_nodup {κ : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] (m : TreeMap κ β compare) : m.toList.Nodup :=
  Std.ExtTreeMap.distinct_keys_toList.imp fun distinct same => distinct (by rw [same]; exact Std.ReflCmp.compare_self)

/-- Inserting under a fresh key lists the new entry beside the old ones, in some order. -/
theorem toList_insert_perm {m : TreeMap UnitKey β compare} {unit : UnitKey} {value : β} (fresh : m[unit]? = none) :
    (m.insert unit value).toList.Perm ((unit, value) :: m.toList) := by
  refine (List.perm_ext_iff_of_nodup (toList_nodup _) (List.nodup_cons.mpr ⟨fun inside => ?_, toList_nodup m⟩)).mpr ?_
  · simp [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp inside] at fresh
  · intro ⟨key, entry⟩
    simp only [List.mem_cons, Prod.mk.injEq, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some,
      Std.ExtTreeMap.getElem?_insert]
    split
    · next same =>
      have := Std.LawfulEqOrd.eq_of_compare same
      subst this
      simp only [Option.some.injEq, true_and]
      refine ⟨fun h => .inl h.symm, fun h => ?_⟩
      rcases h with h | h
      · exact h.symm
      · simp [fresh] at h
    · next other =>
      have : key ≠ unit := fun same => other (by rw [same]; exact Std.ReflCmp.compare_self)
      simp [this]

/-- Inserting under a fresh key adds its value to the values, in some order. -/
theorem values_insert_perm {m : TreeMap UnitKey β compare} {unit : UnitKey} {value : β} (fresh : m[unit]? = none) :
    ((m.insert unit value).toList.map (·.2)).Perm (value :: m.toList.map (·.2)) :=
  (toList_insert_perm fresh).map (·.2)

/-- Erasing a key takes its entry out of the list, in some order. -/
theorem toList_erase_perm {κ : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] {m : TreeMap κ β compare} {unit : κ} {value : β}
    (found : m[unit]? = some value) :
    m.toList.Perm ((unit, value) :: (m.erase unit).toList) := by
  refine (List.perm_ext_iff_of_nodup (toList_nodup _) (List.nodup_cons.mpr ⟨fun inside => ?_, toList_nodup _⟩)).mpr ?_
  · have := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp inside
    simp at this
  · intro ⟨key, entry⟩
    simp only [List.mem_cons, Prod.mk.injEq, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some,
      Std.ExtTreeMap.getElem?_erase]
    by_cases same : key = unit
    · subst same
      simp only [Std.ReflCmp.compare_self, ite_true, reduceCtorEq, or_false, true_and, found, Option.some.injEq]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    · have other : compare unit key ≠ .eq := fun eq => same (Std.LawfulEqOrd.eq_of_compare eq).symm
      simp [same, other]

/-- Erasing a key takes its value out of the values, in some order. -/
theorem values_erase_perm {m : TreeMap UnitKey β compare} {unit : UnitKey} {value : β} (found : m[unit]? = some value) :
    (m.toList.map (·.2)).Perm (value :: (m.erase unit).toList.map (·.2)) :=
  (toList_erase_perm found).map (·.2)

/-- A key the map does not contain has no value. -/
theorem getElem?_of_contains {m : TreeMap UnitKey β compare} {unit : UnitKey} (absent : m.contains unit = false) :
    m[unit]? = none := by
  simp [Std.ExtTreeMap.mem_iff_contains, absent]

/-! ## Fewer entries, in any order

The closure's views list a map's values in key order, which is no order of entry, so moving a batch under a unit key
reorders them: a step that queues nothing new leaves at most the entries it had, as a multiset (`Fewer`). -/

/-- `after` holds at most `before`'s entries, each as often, in any order. -/
def Fewer {α : Type} (after before : List α) : Prop := ∃ kept, after.Perm kept ∧ kept.Sublist before

theorem Fewer.refl {α : Type} (l : List α) : Fewer l l := ⟨l, .refl _, .refl _⟩

theorem Fewer.of_sublist {α : Type} {after before : List α} (fewer : after.Sublist before) : Fewer after before :=
  ⟨after, .refl _, fewer⟩

theorem Fewer.of_perm {α : Type} {after before : List α} (same : after.Perm before) : Fewer after before :=
  ⟨before, same, .refl _⟩

theorem Fewer.subset {α : Type} {after before : List α} (fewer : Fewer after before) : ∀ ⦃x⦄, x ∈ after → x ∈ before :=
  fun _ inside => have ⟨_, same, sub⟩ := fewer; sub.subset (same.subset inside)

theorem Fewer.trans {α : Type} {first second third : List α} (one : Fewer first second) (two : Fewer second third) :
    Fewer first third := by
  obtain ⟨kept, same, sub⟩ := one
  obtain ⟨kept', same', sub'⟩ := two
  obtain ⟨moved, moves, inside⟩ := List.exists_perm_sublist sub same'
  exact ⟨moved, same.trans moves.symm, inside.trans sub'⟩

/-- A symmetric relation every two entries of `before` keep, every two of `after` keep. -/
theorem Fewer.pairwise {α : Type} {after before : List α} {R : α → α → Prop} (fewer : Fewer after before)
    (symm : ∀ {x y}, R x y → R y x) (holds : before.Pairwise R) : after.Pairwise R :=
  have ⟨_, same, sub⟩ := fewer; (holds.sublist sub).perm same.symm symm

theorem Fewer.append_right {α : Type} {after before : List α} (fewer : Fewer after before) (more : List α) :
    Fewer (after ++ more) (before ++ more) :=
  have ⟨kept, same, sub⟩ := fewer; ⟨kept ++ more, same.append_right more, sub.append_right more⟩

theorem Fewer.append_left {α : Type} {after before : List α} (fewer : Fewer after before) (more : List α) :
    Fewer (more ++ after) (more ++ before) :=
  have ⟨kept, same, sub⟩ := fewer; ⟨more ++ kept, same.append_left more, sub.append_left more⟩

theorem Fewer.append {α : Type} {after before after' before' : List α} (fewer : Fewer after before)
    (fewer' : Fewer after' before') : Fewer (after ++ after') (before ++ before') :=
  have ⟨kept, same, sub⟩ := fewer; have ⟨kept', same', sub'⟩ := fewer'
  ⟨kept ++ kept', same.append same', sub.append sub'⟩

theorem Fewer.filterMap {α β : Type} {after before : List α} (fewer : Fewer after before) (f : α → Option β) :
    Fewer (after.filterMap f) (before.filterMap f) :=
  have ⟨kept, same, sub⟩ := fewer; ⟨kept.filterMap f, same.filterMap f, sub.filterMap f⟩

theorem Fewer.nodup {α : Type} {after before : List α} (fewer : Fewer after before) (distinct : before.Nodup) :
    after.Nodup :=
  fewer.pairwise Ne.symm distinct

/-- A map of one entry lists it. -/
@[simp] theorem toList_singleton {β : Type} (unit : UnitKey) (value : β) :
    ((∅ : TreeMap UnitKey β compare).insert unit value).toList = [(unit, value)] :=
  List.perm_singleton.mp (toList_insert_perm (by simp))

/-- Erasing the one entry of a map leaves it empty. -/
@[simp] theorem erase_singleton {β : Type} (unit : UnitKey) (value : β) :
    ((∅ : TreeMap UnitKey β compare).insert unit value).erase unit = ∅ :=
  Std.ExtTreeMap.ext_getElem? fun key => by
    simp only [Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_empty]
    by_cases same : compare unit key = .eq <;> simp [same]

/-- Inserting under a key lists the new entry beside the others, in some order. -/
theorem toList_insert_perm_erase {κ : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] {m : TreeMap κ β compare} {unit : κ} {value : β} :
    (m.insert unit value).toList.Perm ((unit, value) :: (m.erase unit).toList) := by
  refine (List.perm_ext_iff_of_nodup (toList_nodup _) (List.nodup_cons.mpr ⟨fun inside => ?_, toList_nodup _⟩)).mpr ?_
  · have := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp inside
    simp at this
  · intro ⟨key, entry⟩
    simp only [List.mem_cons, Prod.mk.injEq, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some,
      Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_erase]
    by_cases same : key = unit
    · subst same
      simp only [Std.ReflCmp.compare_self, ite_true, reduceCtorEq, or_false, true_and, Option.some.injEq]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    · have other : compare unit key ≠ .eq := fun eq => same (Std.LawfulEqOrd.eq_of_compare eq).symm
      simp [same, other]

/-- Inserting under a key adds the value and at most drops the one it replaces. -/
theorem values_insert_fewer {m : TreeMap UnitKey β compare} {unit : UnitKey} {value : β} :
    Fewer ((m.insert unit value).toList.map (·.2)) (value :: m.toList.map (·.2)) := by
  cases found : m[unit]? with
  | none => exact .of_perm (values_insert_perm found)
  | some old =>
    refine Fewer.trans (.of_perm (toList_insert_perm_erase.map (·.2))) ?_
    refine Fewer.trans (.of_sublist (List.Sublist.cons_cons _ (List.sublist_cons_self old _))) (.of_perm ?_)
    exact ((values_erase_perm found).cons value).symm

/-- Inserting a batch under keys adds the batch's values and at most drops those it replaces. -/
theorem foldl_insert_fewer (key : Nat → UnitKey) :
    ∀ (batch : List (β × Nat)) (m : TreeMap UnitKey β compare),
      Fewer ((batch.foldl (fun queued (entry, index) => queued.insert (key index) entry) m).toList.map (·.2))
        (m.toList.map (·.2) ++ batch.map (·.1))
  | [], m => by simpa using Fewer.refl _
  | (entry, index) :: rest, m => by
    refine (foldl_insert_fewer key rest _).trans ?_
    refine ((values_insert_fewer (m := m) (unit := key index) (value := entry)).append_right _).trans (.of_perm ?_)
    simpa using List.perm_middle.symm

/-- Inserting a batch under distinct keys lists the batch's values beside the map's, but for those it replaces. -/
theorem foldl_insert_perm (key : Nat → UnitKey) (apart : ∀ i j, key i = key j → i = j) :
    ∀ (batch : List (β × Nat)) (m : TreeMap UnitKey β compare), (batch.map (·.2)).Nodup →
      ((batch.foldl (fun queued (entry, index) => queued.insert (key index) entry) m).toList.map (·.2) ++
        batch.filterMap fun (entry : β × Nat) => m[key entry.2]?).Perm (m.toList.map (·.2) ++ batch.map (·.1))
  | [], m, _ => by simp
  | (entry, index) :: rest, m, distinct => by
    have fresh : index ∉ rest.map (·.2) := (List.nodup_cons.mp distinct).1
    have later := foldl_insert_perm key apart rest (m.insert (key index) entry) (List.nodup_cons.mp distinct).2
    have same : ∀ l : List (β × Nat), (∀ x ∈ l, x.2 ≠ index) →
        (l.filterMap fun (x : β × Nat) => (m.insert (key index) entry)[key x.2]?) = l.filterMap fun (x : β × Nat) => m[key x.2]? := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons x l ih =>
        intro others
        have differ : compare (key index) (key x.2) ≠ .eq := fun eq =>
          others x List.mem_cons_self (apart _ _ (Std.LawfulEqOrd.eq_of_compare eq)).symm
        simp only [List.filterMap_cons]
        rw [Std.ExtTreeMap.getElem?_insert, ite_eq_right differ, ih fun y member => others y (List.mem_cons_of_mem _ member)]
    rw [same rest fun x member named => fresh (named ▸ List.mem_map_of_mem member)] at later
    simp only [List.foldl_cons, List.filterMap_cons, List.map_cons]
    cases found : m[key index]? with
    | none =>
      exact later.trans (((values_insert_perm (value := entry) found).append_right _).trans List.perm_middle.symm)
    | some old =>
      refine List.perm_middle.trans ((later.cons old).trans ?_)
      refine (((((toList_insert_perm_erase (m := m) (unit := key index) (value := entry)).map (·.2)).append_right _).cons
        old).trans ?_)
      refine (List.Perm.swap entry old _).trans ?_
      refine List.Perm.trans ?_ List.perm_middle.symm
      exact ((values_erase_perm found).append_right _).symm.cons entry

/-- A key of a map a batch was inserted into under keys is a batch entry's key, or was there before. -/
theorem mem_foldl_insert_key (key : Nat → UnitKey) :
    ∀ (batch : List (β × Nat)) (m : TreeMap UnitKey β compare) (unit : UnitKey),
      unit ∈ batch.foldl (fun queued (entry, index) => queued.insert (key index) entry) m ↔
        unit ∈ m ∨ ∃ entry ∈ batch, unit = key entry.2
  | [], _, _ => by simp
  | (entry, index) :: rest, m, unit => by
    rw [List.foldl_cons, mem_foldl_insert_key key rest, Std.ExtTreeMap.mem_insert]
    constructor
    · rintro ((same | old) | ⟨other, inside, rfl⟩)
      · exact .inr ⟨(entry, index), List.mem_cons_self .., (Std.LawfulEqOrd.eq_of_compare same).symm⟩
      · exact .inl old
      · exact .inr ⟨other, List.mem_cons_of_mem _ inside, rfl⟩
    · rintro (old | ⟨other, inside, rfl⟩)
      · exact .inl (.inr old)
      · rcases List.mem_cons.mp inside with rfl | later
        · exact .inl (.inl Std.ReflCmp.compare_self)
        · exact .inr ⟨other, later, rfl⟩

/-- **Multiplicity of a keyed queue** (K0.14): inserting a batch, its indexes distinct, under keys the map does not hold
and no two of its entries share grows the map by exactly the batch, so no entry displaces another. -/
theorem foldl_insert_size (key : Nat → UnitKey) :
    ∀ (batch : List (β × Nat)) (m : TreeMap UnitKey β compare), (∀ entry ∈ batch, key entry.2 ∉ m) →
      (∀ a ∈ batch, ∀ b ∈ batch, key a.2 = key b.2 → a.2 = b.2) → (batch.map (·.2)).Nodup →
      (batch.foldl (fun queued (entry, index) => queued.insert (key index) entry) m).size = m.size + batch.length
  | [], _, _, _, _ => by simp
  | (entry, index) :: rest, m, fresh, apart, distinct => by
    have here : m.contains (key index) = false :=
      Bool.eq_false_iff.mpr fun found => fresh _ List.mem_cons_self (Std.ExtTreeMap.mem_iff_contains.mpr found)
    have later : ∀ other ∈ rest, key other.2 ∉ m.insert (key index) entry := fun other member inside => by
      rcases Std.ExtTreeMap.mem_insert.mp inside with same | old
      · have named := apart _ List.mem_cons_self other (List.mem_cons_of_mem _ member) (Std.LawfulEqOrd.eq_of_compare same)
        have listed : other.2 ∈ rest.map (·.2) := List.mem_map_of_mem member
        rw [← named] at listed
        exact (List.nodup_cons.mp distinct).1 listed
      · exact fresh other (List.mem_cons_of_mem _ member) old
    rw [List.foldl_cons, foldl_insert_size key rest _ later
        (fun a inA b inB => apart a (List.mem_cons_of_mem _ inA) b (List.mem_cons_of_mem _ inB))
        (List.nodup_cons.mp distinct).2, Std.ExtTreeMap.size_insert, here, List.length_cons]
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega

/-- An entry of a map a batch was inserted into under keys is a batch entry under its key, or was there before. -/
theorem foldl_insert_getElem? (key : Nat → UnitKey) :
    ∀ (batch : List (β × Nat)) (m : TreeMap UnitKey β compare) (unit : UnitKey) (value : β),
      (batch.foldl (fun queued (entry, index) => queued.insert (key index) entry) m)[unit]? = some value →
        (∃ index, unit = key index ∧ (value, index) ∈ batch) ∨ m[unit]? = some value
  | [], _, _, _, found => .inr found
  | (entry, index) :: rest, m, unit, value, found => by
    rcases foldl_insert_getElem? key rest _ unit value found with ⟨later, named, inside⟩ | old
    · exact .inl ⟨later, named, List.mem_cons_of_mem _ inside⟩
    · rw [Std.ExtTreeMap.getElem?_insert] at old
      split at old
      · next same =>
        cases old
        exact .inl ⟨index, (Std.LawfulEqOrd.eq_of_compare same).symm, List.mem_cons_self ..⟩
      · exact .inr old

/-- Two entries of a list at increasing indexes lie in it in that order. -/
theorem pair_of_getElem? {α : Type} : ∀ {l : List α} {a b : Nat} {x y : α}, a < b → l[a]? = some x → l[b]? = some y →
    [x, y].Sublist l
  | _ :: _, 0, b + 1, _, _, _, first, second => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ] at first second
    subst first
    exact List.Sublist.cons_cons _ (List.singleton_sublist.mpr (List.mem_of_getElem? second))
  | _ :: _, a + 1, b + 1, _, _, lower, first, second => by
    simp only [List.getElem?_cons_succ] at first second
    exact .cons _ (pair_of_getElem? (by omega) first second)
  | [], _, _, _, _, _, first, _ => by simp at first
  | _ :: _, _ + 1, 0, _, _, lower, _, _ => by omega
  | _ :: _, 0, 0, _, _, lower, _, _ => by omega

/-- A pair of a list with one entry appended lies in the list, unless its second entry is the appended one. -/
theorem pair_of_append {α : Type} {a b c : α} {l : List α} (pair : [a, b].Sublist (l ++ [c])) (other : b ≠ c) :
    [a, b].Sublist l := by
  obtain ⟨first, second, split, rest⟩ := List.sublist_append_iff.mp pair
  obtain ⟨inFirst, inSecond⟩ := rest
  match second, inSecond with
  | [], _ => rw [List.append_nil] at split; exact split ▸ inFirst
  | [_], sub =>
    obtain rfl := List.mem_singleton.mp (List.singleton_sublist.mp sub)
    have := congrArg List.reverse split
    simp at this
    exact absurd this.1 other
  | _ :: _ :: _, sub => have := sub.length_le; simp at this

/-- A pair of a list with entries appended lies in the list when neither of its entries is appended. -/
theorem pair_of_append_absent {α : Type} {a b : α} {l m : List α} (pair : [a, b].Sublist (l ++ m))
    (first : a ∉ m) (second : b ∉ m) : [a, b].Sublist l := by
  obtain ⟨front, back, split, rest⟩ := List.sublist_append_iff.mp pair
  obtain ⟨inFront, inBack⟩ := rest
  match back, inBack with
  | [], _ => rw [List.append_nil] at split; exact split ▸ inFront
  | x :: _, sub =>
    have inPair : x ∈ [a, b] := split ▸ List.mem_append_right _ (List.mem_cons_self ..)
    have inM : x ∈ m := sub.subset (List.mem_cons_self ..)
    rcases List.mem_cons.mp inPair with rfl | later
    · exact absurd inM first
    · exact absurd ((List.mem_singleton.mp later) ▸ inM) second

/-- Taking an entry off a map keeps fewer values. -/
theorem values_erase_fewer {m : TreeMap UnitKey β compare} {unit : UnitKey} :
    Fewer ((m.erase unit).toList.map (·.2)) (m.toList.map (·.2)) := by
  cases found : m[unit]? with
  | none =>
    have same : m.erase unit = m := Std.ExtTreeMap.ext_getElem? fun key => by
      rw [Std.ExtTreeMap.getElem?_erase]
      split
      · next eq => rw [← Std.LawfulEqOrd.eq_of_compare eq, found]
      · rfl
    rw [same]
    exact .refl _
  | some old => exact .trans (.of_sublist (List.sublist_cons_self old _)) (.of_perm (values_erase_perm found).symm)

/-! ## The views -/

/-- `after` queues at most the work `before` queues, each queue as it holds it: the running batches sublists of
`before`'s, and every keyed entry `before`'s under its key. What an operation that queues nothing keeps, for an
invariant that reads the split between the running batch and the keyed queues (`Laws.MultiInstance.BeginsQueued`). -/
structure QueuesKept (before after : State) : Prop where
  signals : after.batchSignals.Sublist before.batchSignals
  tokens : after.batchTokens.Sublist before.batchTokens
  queuedSignals : ∀ (unit : UnitKey) (signal : Signal), after.queuedSignals[unit]? = some signal →
    before.queuedSignals[unit]? = some signal
  queuedTokens : ∀ (unit : UnitKey) (token : Token), after.queuedTokens[unit]? = some token →
    before.queuedTokens[unit]? = some token

/-- Every token and signal `s` queues, `b` queues under the same key, and `s` holds no outbox under a key `b` holds none
under: what a micro-step's body and the hooks its conclusion run keep of the state the body started from (`Laws.Step.Framed`), since they queue only into the
running batches, which `State.queueBatch` keys under the unit; the token schedule index's settle invariant reads the
tokens' (DC21), the conclusion's size law all three (`Laws.Step.conclude_grows`, K0.14). -/
def QueuedFrom (b s : State) : Prop :=
  (∀ (unit : UnitKey) (token : Token), s.queuedTokens[unit]? = some token → b.queuedTokens[unit]? = some token) ∧
    (∀ (unit : UnitKey) (signal : Signal), s.queuedSignals[unit]? = some signal → b.queuedSignals[unit]? = some signal) ∧
    ∀ unit, unit ∈ s.outboxes → unit ∈ b.outboxes

theorem QueuedFrom.refl (s : State) : QueuedFrom s s := ⟨fun _ _ => id, fun _ _ => id, fun _ => id⟩

theorem QueuedFrom.same {b s t : State} (held : QueuedFrom b s) (same : t.queuedTokens = s.queuedTokens)
    (signals : t.queuedSignals = s.queuedSignals) (outboxes : t.outboxes = s.outboxes) : QueuedFrom b t :=
  ⟨fun unit token found => held.1 unit token (by rw [← same]; exact found),
    fun unit signal found => held.2.1 unit signal (by rw [← signals]; exact found),
    fun unit inside => held.2.2 unit (outboxes ▸ inside)⟩

/-- An entry kept under its key keeps the key. -/
theorem mem_of_entries {γ : Type} {after before : TreeMap UnitKey γ compare}
    (kept : ∀ (unit : UnitKey) (entry : γ), after[unit]? = some entry → before[unit]? = some entry) (unit : UnitKey)
    (inside : unit ∈ after) : unit ∈ before := by
  obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp inside)
  exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [kept unit entry found]; rfl)

/-- What `QueuedFrom` keeps of the keyed queues' keys. -/
theorem QueuedFrom.keys {b s : State} (held : QueuedFrom b s) :
    (∀ unit ∈ s.queuedTokens, unit ∈ b.queuedTokens) ∧ (∀ unit ∈ s.queuedSignals, unit ∈ b.queuedSignals) ∧
      ∀ unit ∈ s.outboxes, unit ∈ b.outboxes :=
  ⟨mem_of_entries held.1, mem_of_entries held.2.1, held.2.2⟩

theorem QueuedFrom.trans {a b c : State} (one : QueuedFrom a b) (two : QueuedFrom b c) : QueuedFrom a c :=
  ⟨fun unit token found => one.1 unit token (two.1 unit token found),
    fun unit signal found => one.2.1 unit signal (two.2.1 unit signal found), fun unit inside => one.2.2 unit (two.2.2 unit inside)⟩

theorem QueuesKept.of_eq {before after : State} (signals : after.batchSignals = before.batchSignals)
    (tokens : after.batchTokens = before.batchTokens) (queuedSignals : after.queuedSignals = before.queuedSignals)
    (queuedTokens : after.queuedTokens = before.queuedTokens) : QueuesKept before after :=
  ⟨signals ▸ .refl _, tokens ▸ .refl _, fun _ _ found => by rw [← queuedSignals]; exact found,
    fun _ _ found => by rw [← queuedTokens]; exact found⟩

/-- What `QueuesKept` keeps of the queue views. -/
theorem QueuesKept.signal_mem {before after : State} (kept : QueuesKept before after) :
    ∀ signal ∈ allSignals after, signal ∈ allSignals before := fun _ inside => by
  rcases List.mem_append.mp inside with keyed | batch
  · obtain ⟨unit, found⟩ := mem_values.mp keyed
    exact List.mem_append_left _ (mem_values.mpr ⟨unit, kept.queuedSignals unit _ found⟩)
  · exact List.mem_append_right _ (kept.signals.subset batch)

theorem QueuesKept.token_mem {before after : State} (kept : QueuesKept before after) :
    ∀ token ∈ allQueuedTokens after, token ∈ allQueuedTokens before := fun _ inside => by
  rcases List.mem_append.mp inside with keyed | batch
  · obtain ⟨unit, found⟩ := mem_values.mp keyed
    exact List.mem_append_left _ (mem_values.mpr ⟨unit, kept.queuedTokens unit _ found⟩)
  · exact List.mem_append_right _ (kept.tokens.subset batch)

theorem QueuesKept.refl (s : State) : QueuesKept s s := .of_eq rfl rfl rfl rfl

theorem QueuesKept.trans {first second third : State} (one : QueuesKept first second) (two : QueuesKept second third) :
    QueuesKept first third :=
  ⟨two.signals.trans one.signals, two.tokens.trans one.tokens,
    fun unit signal found => one.queuedSignals unit signal (two.queuedSignals unit signal found),
    fun unit token found => one.queuedTokens unit token (two.queuedTokens unit token found)⟩

/-- What `QueuesKept` keeps of the keyed queues' keys. -/
theorem QueuesKept.keys {before after : State} (kept : QueuesKept before after) :
    (∀ unit ∈ after.queuedTokens, unit ∈ before.queuedTokens) ∧ ∀ unit ∈ after.queuedSignals, unit ∈ before.queuedSignals :=
  ⟨mem_of_entries kept.queuedTokens, mem_of_entries kept.queuedSignals⟩

/-- What queues fewer tokens than a state that queues none outside `b`'s keys queues none either. -/
theorem QueuedFrom.kept {b s t : State} (held : QueuedFrom b s) (kept : QueuesKept s t) (outboxes : t.outboxes = s.outboxes) :
    QueuedFrom b t :=
  ⟨fun unit token found => held.1 unit token (kept.queuedTokens unit token found),
    fun unit signal found => held.2.1 unit signal (kept.queuedSignals unit signal found),
    fun unit inside => held.2.2 unit (outboxes ▸ inside)⟩

/-! ## The queues' keys (K0.14, DC23)

A queued token or signal under a unit's step (`UnitKey.tokenUnit`, `UnitKey.signalUnit`) and an outbox under a unit
belong to a unit that holds a transition, or to the seed's root unit, whose batch an instance's start queues before any
unit runs and which never runs as a micro-step (`Step.microStep`). So a unit the closure has not run, other than the
seed, has nothing queued under its keys (`QueuesKeyed.absent`), and `State.queueBatch` inserts its batch at absent keys:
each queue grows by exactly its batch, and two equal entries stay two. A group root (`Step.groupKey?`) is no unit's
step; `Step.groupsFresh` keeps it fresh. -/

/-- The queues' keys belong to units that ran (a `WellFormed` clause, DC23's fire-key freshness). A definition, not a
structure, so a writer of neither the queues nor the transitions keeps it by definition (`Narrows.queues`). -/
def QueuesKeyed (s : State) : Prop :=
  (∀ (unit : UnitKey) (index : Nat), unit.tokenUnit index ∈ s.queuedTokens →
    s.transitions.contains unit = true ∨ unit = .ofRoot .seed) ∧
  (∀ (unit : UnitKey) (index : Nat), unit.signalUnit index ∈ s.queuedSignals →
    s.transitions.contains unit = true ∨ unit = .ofRoot .seed) ∧
  ∀ unit ∈ s.outboxes, s.transitions.contains unit = true ∨ unit = .ofRoot .seed

/-- `State.queueBatch`'s unit holds a transition, which `Step.conclude` journals before it moves the batches, or is the
seed's, which queues an instance start's arming: the units `QueuesKeyed` admits. -/
def Journalled (s : State) (unit : UnitKey) : Prop := s.transitions.contains unit = true ∨ unit = .ofRoot .seed

theorem Journalled.seed (s : State) : Journalled s (.ofRoot .seed) := Or.inr rfl

theorem Journalled.ran {s : State} {unit : UnitKey} (ran : s.transitions.contains unit = true) : Journalled s unit :=
  Or.inl ran

/-- A unit the closure has not run, other than the seed, has no queued token, queued signal or outbox under its keys. -/
theorem QueuesKeyed.absent {s : State} (keyed : QueuesKeyed s) {unit : UnitKey}
    (unrun : s.transitions.contains unit = false) (unseeded : unit ≠ .ofRoot .seed) :
    (∀ index, unit.tokenUnit index ∉ s.queuedTokens) ∧ (∀ index, unit.signalUnit index ∉ s.queuedSignals) ∧
      unit ∉ s.outboxes :=
  have apart : ¬ (s.transitions.contains unit = true ∨ unit = .ofRoot .seed) := by simp [unrun, unseeded]
  ⟨fun index inside => apart (keyed.1 unit index inside), fun index inside => apart (keyed.2.1 unit index inside),
    fun inside => apart (keyed.2.2 unit inside)⟩

/-- A state whose queues hold no key `s`'s do not, and whose transitions keep `s`'s, keeps the queues' keys. -/
theorem QueuesKeyed.kept {s t : State} (keyed : QueuesKeyed s)
    (tokens : ∀ unit ∈ t.queuedTokens, unit ∈ s.queuedTokens) (signals : ∀ unit ∈ t.queuedSignals, unit ∈ s.queuedSignals)
    (outboxes : ∀ unit ∈ t.outboxes, unit ∈ s.outboxes)
    (ran : ∀ unit, s.transitions.contains unit = true → t.transitions.contains unit = true) : QueuesKeyed t :=
  ⟨fun unit index inside => (keyed.1 unit index (tokens _ inside)).imp_left (ran unit),
    fun unit index inside => (keyed.2.1 unit index (signals _ inside)).imp_left (ran unit),
    fun unit inside => (keyed.2.2 unit (outboxes _ inside)).imp_left (ran unit)⟩

/-- Empty queues keep the queues' keys: a fresh instance's, a committed state's. -/
theorem QueuesKeyed.empty {s : State} (tokens : s.queuedTokens = ∅) (signals : s.queuedSignals = ∅) (outboxes : s.outboxes = ∅) :
    QueuesKeyed s :=
  ⟨fun _ _ inside => by rw [tokens] at inside; simp at inside, fun _ _ inside => by rw [signals] at inside; simp at inside,
    fun _ inside => by rw [outboxes] at inside; simp at inside⟩

/-- A state that queues at most what `s` queues, with its outboxes and transitions, keeps the queues' keys. -/
theorem QueuesKeyed.ofKept {s t : State} (keyed : QueuesKeyed s) (kept : QueuesKept s t) (outboxes : t.outboxes = s.outboxes)
    (transitions : t.transitions = s.transitions) : QueuesKeyed t :=
  keyed.kept kept.keys.1 kept.keys.2 (fun _ inside => outboxes ▸ inside) fun _ held => transitions ▸ held

/-- Taking the token under `unit` off the queue keeps the queues' keys. -/
theorem QueuesKeyed.untoken {s : State} (keyed : QueuesKeyed s) (unit : UnitKey) :
    QueuesKeyed { s with queuedTokens := s.queuedTokens.erase unit } :=
  keyed.kept (fun _ inside => Std.ExtTreeMap.mem_of_mem_erase inside) (fun _ => id) (fun _ => id) fun _ => id

/-- Taking the signal under `unit` off the queue keeps the queues' keys. -/
theorem QueuesKeyed.unqueue {s : State} (keyed : QueuesKeyed s) (unit : UnitKey) :
    QueuesKeyed { s with queuedSignals := s.queuedSignals.erase unit } :=
  keyed.kept (fun _ => id) (fun _ inside => Std.ExtTreeMap.mem_of_mem_erase inside) (fun _ => id) fun _ => id

/-- A signal queued under a unit key is queued. -/
theorem mem_allSignals_of {s : State} {unit : UnitKey} {signal : Signal} (found : s.queuedSignals[unit]? = some signal) :
    signal ∈ allSignals s :=
  List.mem_append_left _ (mem_values.mpr ⟨unit, found⟩)

/-- A token queued under a unit key is queued. -/
theorem mem_allQueuedTokens_of {s : State} {unit : UnitKey} {token : Token} (found : s.queuedTokens[unit]? = some token) :
    token ∈ allQueuedTokens s :=
  List.mem_append_left _ (mem_values.mpr ⟨unit, found⟩)

/-- Taking a signal off the queue keeps only queued signals. -/
theorem allSignals_unqueue {s : State} {unit : UnitKey} :
    ∀ signal ∈ allSignals { s with queuedSignals := s.queuedSignals.erase unit }, signal ∈ allSignals s := by
  intro signal inside
  rcases List.mem_append.mp inside with keyed | batch
  · exact List.mem_append_left _ (mem_values_erase keyed)
  · exact List.mem_append_right _ batch

/-- Taking the signal under `unit` off the queue leaves the others. -/
theorem allSignals_pop {s : State} {unit : UnitKey} {signal : Signal} (found : s.queuedSignals[unit]? = some signal) :
    (allSignals s).Perm (signal :: allSignals { s with queuedSignals := s.queuedSignals.erase unit }) :=
  (values_erase_perm found).append_right _

/-- Queuing signals in the running batch adds them to the queued ones. -/
theorem allSignals_append (s : State) (more : List Signal) :
    allSignals { s with batchSignals := s.batchSignals ++ more } = allSignals s ++ more := by
  simp [allSignals, List.append_assoc]

/-- Queuing tokens in the running batch adds them to the queued ones. -/
theorem allQueuedTokens_append (s : State) (more : List Token) :
    allQueuedTokens { s with batchTokens := s.batchTokens ++ more } = allQueuedTokens s ++ more := by
  simp [allQueuedTokens, List.append_assoc]

/-- A smaller running batch keeps only queued signals. -/
theorem allSignals_batch {s : State} {signals : List Signal} (sub : signals.Sublist s.batchSignals) :
    ∀ signal ∈ allSignals { s with batchSignals := signals }, signal ∈ allSignals s := by
  intro signal inside
  rcases List.mem_append.mp inside with keyed | batch
  · exact List.mem_append_left _ keyed
  · exact List.mem_append_right _ (sub.subset batch)

/-! ## The busy index's unmarking

`busyUnmark` takes one mark per entry, saturating at zero and erasing a count that reaches it, so where an entry ends
up depends on how many marks it lost, never on their order: two removals that take the same entries in different orders
leave one index. -/

theorem busyUnmark_append (count : TreeMap ScopeOccurrenceId Nat compare) (first second : List ScopeOccurrenceId) :
    busyUnmark (busyUnmark count first) second = busyUnmark count (first ++ second) := by
  simp only [busyUnmark, countUnmark, List.foldl_append]

theorem busyUnmark_getElem? (count : TreeMap ScopeOccurrenceId Nat compare) (scopes : List ScopeOccurrenceId)
    (x : ScopeOccurrenceId) : (busyUnmark count scopes)[x]? =
      if scopes.count x = 0 then count[x]?
      else if scopes.count x < count.getD x 0 then some (count.getD x 0 - scopes.count x) else none := by
  induction scopes generalizing count with
  | nil => simp [busyUnmark, countUnmark]
  | cons y rest ih =>
    show (busyUnmark (if count.getD y 0 ≤ 1 then count.erase y else count.insert y (count.getD y 0 - 1)) rest)[x]? = _
    rw [ih, List.count_cons]
    by_cases same : y = x
    · subst same
      simp only [beq_self_eq_true, ite_true]
      by_cases small : count.getD y 0 ≤ 1
      · simp only [small, ite_true, Std.ExtTreeMap.getElem?_erase_self, Std.ExtTreeMap.getD_erase_self]
        by_cases none_ : rest.count y = 0 <;> simp [none_] <;> omega
      · simp only [small, ite_false, Std.ExtTreeMap.getElem?_insert_self, Std.ExtTreeMap.getD_insert_self]
        by_cases none_ : rest.count y = 0
        · simp only [none_, ite_true, Nat.zero_add, Nat.one_ne_zero, ite_false]
          rw [ite_eq_left (by omega)]
        · simp only [none_, ite_false, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false]
          by_cases below : rest.count y < count.getD y 0 - 1
          · rw [ite_eq_left below, ite_eq_left (by omega)]; congr 1; omega
          · rw [ite_eq_right below, ite_eq_right (by omega)]
    · have apart : ¬ compare y x = .eq := fun h => same (Std.LawfulEqCmp.eq_of_compare h)
      have differ : (y == x) = false := by simp [same]
      simp only [differ, Bool.false_eq_true, ite_false, Nat.add_zero]
      have kept : (if count.getD y 0 ≤ 1 then count.erase y else count.insert y (count.getD y 0 - 1))[x]? = count[x]? ∧
          (if count.getD y 0 ≤ 1 then count.erase y else count.insert y (count.getD y 0 - 1)).getD x 0 = count.getD x 0 := by
        by_cases small : count.getD y 0 ≤ 1
        · rw [ite_eq_left small, Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getD_erase, ite_eq_right apart, ite_eq_right apart]
          exact ⟨rfl, rfl⟩
        · rw [ite_eq_right small, Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getD_insert, ite_eq_right apart, ite_eq_right apart]
          exact ⟨rfl, rfl⟩
      rw [kept.1, kept.2]

theorem busyMark_getD (count : TreeMap ScopeOccurrenceId Nat compare) (scopes : List ScopeOccurrenceId)
    (x : ScopeOccurrenceId) : (busyMark count scopes).getD x 0 = count.getD x 0 + scopes.count x := by
  induction scopes generalizing count with
  | nil => rfl
  | cons y rest ih =>
    show (busyMark (count.insert y (count.getD y 0 + 1)) rest).getD x 0 = _
    rw [ih, Std.ExtTreeMap.getD_insert, List.count_cons]
    by_cases same : y = x
    · subst same; simp; omega
    · have apart : ¬ compare y x = .eq := fun h => same (Std.LawfulEqCmp.eq_of_compare h)
      simp [apart, same]

theorem busyMark_getElem? (count : TreeMap ScopeOccurrenceId Nat compare) (scopes : List ScopeOccurrenceId)
    (x : ScopeOccurrenceId) :
    (busyMark count scopes)[x]? = if scopes.count x = 0 then count[x]? else some (count.getD x 0 + scopes.count x) := by
  induction scopes generalizing count with
  | nil => simp [busyMark, countMark]
  | cons y rest ih =>
    show (busyMark (count.insert y (count.getD y 0 + 1)) rest)[x]? = _
    rw [ih, List.count_cons, Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getD_insert]
    by_cases same : y = x
    · subst same
      by_cases none_ : rest.count y = 0 <;> simp [none_] <;> omega
    · have apart : ¬ compare y x = .eq := fun h => same (Std.LawfulEqCmp.eq_of_compare h)
      simp [apart, same]

/-- Marking the same entries in either order leaves one index. -/
theorem busyMark_swap (count : TreeMap ScopeOccurrenceId Nat compare) (first second : List ScopeOccurrenceId) :
    busyMark (busyMark count first) second = busyMark (busyMark count second) first :=
  Std.ExtTreeMap.ext_getElem? fun x => by
    simp only [busyMark_getElem?, busyMark_getD]
    by_cases a : first.count x = 0 <;> by_cases b : second.count x = 0 <;> simp [a, b] <;> omega

@[simp] theorem busyMark_nil (count : TreeMap ScopeOccurrenceId Nat compare) : busyMark count [] = count := by
  unfold busyMark countMark; rfl

@[simp] theorem busyUnmark_nil (count : TreeMap ScopeOccurrenceId Nat compare) : busyUnmark count [] = count := by
  unfold busyUnmark countUnmark; rfl

/-- Unmarking the same entries in any order leaves one index. -/
theorem busyUnmark_perm (count : TreeMap ScopeOccurrenceId Nat compare) {first second : List ScopeOccurrenceId}
    (same : first.Perm second) : busyUnmark count first = busyUnmark count second :=
  Std.ExtTreeMap.ext_getElem? fun x => by rw [busyUnmark_getElem?, busyUnmark_getElem?, same.count_eq]

/-! ### The idle reports -/

theorem mem_foldl_insertUnit : ∀ (scopes : List ScopeOccurrenceId) (set : TreeMap ScopeOccurrenceId Unit compare)
    (x : ScopeOccurrenceId), x ∈ scopes.foldl (fun set scope => set.insert scope ()) set ↔ x ∈ set ∨ x ∈ scopes
  | [], _, _ => by simp
  | y :: rest, set, x => by
    rw [List.foldl_cons, mem_foldl_insertUnit rest, Std.ExtTreeMap.mem_insert, List.mem_cons]
    constructor
    · rintro ((same | old) | later)
      · exact .inr (.inl (Std.LawfulEqCmp.eq_of_compare same).symm)
      · exact .inl old
      · exact .inr (.inr later)
    · rintro (old | rfl | later)
      · exact .inl (.inr old)
      · exact .inl (.inl Std.ReflCmp.compare_self)
      · exact .inr later

/-- The reports under `count` after `idleInsert`: those before and, under the count it reports at, `scopes`. -/
theorem idleInsert_getElem? (reports : IdleReports) (at_ : UnitKey) (scopes : List ScopeOccurrenceId) (count : UnitKey) :
    (idleInsert reports at_ scopes)[count]? = if scopes ≠ [] ∧ count = at_ then
      some (scopes.foldl (fun set scope => set.insert scope ()) (reports.getD at_ ∅)) else reports[count]? := by
  simp only [Laws.State.idleInsert_def]
  cases scopes with
  | nil => simp
  | cons y rest =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true, true_and,
      Std.ExtTreeMap.getElem?_insert]
    by_cases same : count = at_
    · subst same; simp
    · have apart : ¬ compare at_ count = .eq := fun h => same (Std.LawfulEqCmp.eq_of_compare h).symm
      simp [apart, same]

theorem mem_idleInsert {reports : IdleReports} {at_ : UnitKey} {scopes : List ScopeOccurrenceId} {count : UnitKey}
    {x : ScopeOccurrenceId} :
    x ∈ (idleInsert reports at_ scopes).getD count ∅ ↔ x ∈ reports.getD count ∅ ∨ count = at_ ∧ x ∈ scopes := by
  rw [Std.ExtTreeMap.getD_eq_getD_getElem?, idleInsert_getElem?]
  split
  · next holds =>
    obtain ⟨_, rfl⟩ := holds
    simp [mem_foldl_insertUnit]
  · next fails =>
    rw [← Std.ExtTreeMap.getD_eq_getD_getElem?]
    constructor
    · exact .inl
    · rintro (old | ⟨rfl, member⟩)
      · exact old
      · exact absurd ⟨List.ne_nil_of_mem member, rfl⟩ fails

/-- Two report maps agree when they hold one set under each count, an empty one and none alike. -/
theorem idleReports_ext {a b : IdleReports} (keys : ∀ count, count ∈ a ↔ count ∈ b)
    (members : ∀ count x, x ∈ a.getD count ∅ ↔ x ∈ b.getD count ∅) : a = b :=
  Std.ExtTreeMap.ext_getElem? fun count => by
    by_cases inA : count ∈ a
    · obtain ⟨sa, hsa⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.isSome_getElem?_iff_mem.mpr inA)
      obtain ⟨sb, hsb⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.isSome_getElem?_iff_mem.mpr ((keys count).mp inA))
      rw [hsa, hsb]
      congr 1
      refine Std.ExtTreeMap.ext_mem_unit fun x => ?_
      have := members count x
      rwa [Std.ExtTreeMap.getD_eq_getD_getElem?, Std.ExtTreeMap.getD_eq_getD_getElem?, hsa, hsb] at this
    · have inB : count ∉ b := fun h => inA ((keys count).mpr h)
      rw [Std.ExtTreeMap.getElem?_eq_none inA, Std.ExtTreeMap.getElem?_eq_none inB]

theorem mem_keys_idleInsert {reports : IdleReports} {at_ : UnitKey} {scopes : List ScopeOccurrenceId} {count : UnitKey} :
    count ∈ idleInsert reports at_ scopes ↔ count ∈ reports ∨ scopes ≠ [] ∧ count = at_ := by
  rw [← Std.ExtTreeMap.isSome_getElem?_iff_mem, ← Std.ExtTreeMap.isSome_getElem?_iff_mem, idleInsert_getElem?]
  by_cases nonempty : scopes ≠ [] <;> by_cases same : count = at_ <;> simp [nonempty, same]

/-- Reports commute, and two at one count are one report of both. -/
theorem idleInsert_comm (reports : IdleReports) (a b : UnitKey) (first second : List ScopeOccurrenceId) :
    idleInsert (idleInsert reports a first) b second = idleInsert (idleInsert reports b second) a first :=
  idleReports_ext (fun _ => by simp only [mem_keys_idleInsert]; grind) fun _ _ => by simp only [mem_idleInsert]; grind

theorem idleInsert_append (reports : IdleReports) (at_ : UnitKey) (first second : List ScopeOccurrenceId) :
    idleInsert (idleInsert reports at_ first) at_ second = idleInsert reports at_ (first ++ second) :=
  idleReports_ext (fun _ => by
      simp only [mem_keys_idleInsert, ne_eq, List.append_eq_nil_iff]
      grind) fun _ _ => by simp only [mem_idleInsert, List.mem_append]; grind

theorem idleInsert_perm (reports : IdleReports) (at_ : UnitKey) {first second : List ScopeOccurrenceId}
    (same : first.Perm second) : idleInsert reports at_ first = idleInsert reports at_ second :=
  have empty : (first = []) ↔ (second = []) := by
    rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff (l := second), same.length_eq]
  idleReports_ext (fun _ => by simp only [mem_keys_idleInsert, ne_eq, empty])
    fun _ _ => by simp only [mem_idleInsert, same.mem_iff]

@[simp] theorem idleInsert_nil (reports : IdleReports) (at_ : UnitKey) : idleInsert reports at_ [] = reports := by
  rw [Laws.State.idleInsert_def]; rfl

theorem idleReport_comm (reports : IdleReports) (a b : UnitKey) (first second : List ScopeOccurrenceId) :
    idleReport (idleReport reports a first) b second = idleReport (idleReport reports b second) a first := by
  simp only [Laws.State.idleReport_def]; exact idleInsert_comm ..

theorem idleReport_append (reports : IdleReports) (at_ : UnitKey) (first second : List ScopeOccurrenceId) :
    idleReport (idleReport reports at_ first) at_ second = idleReport reports at_ (first ++ second) := by
  rw [Laws.State.idleReport_def, Laws.State.idleReport_def, Laws.State.idleReport_def, idleInsert_append, List.filter_append]

theorem idleReport_perm (reports : IdleReports) (at_ : UnitKey) {first second : List ScopeOccurrenceId}
    (same : first.Perm second) : idleReport reports at_ first = idleReport reports at_ second := by
  simp only [Laws.State.idleReport_def]; exact idleInsert_perm reports at_ (same.filter _)

@[simp] theorem idleReport_nil (reports : IdleReports) (at_ : UnitKey) : idleReport reports at_ [] = reports := by
  rw [Laws.State.idleReport_def]; exact idleInsert_nil _ _

theorem busyUnmark_idle {count : TreeMap ScopeOccurrenceId Nat compare} {marked unmarked : List ScopeOccurrenceId}
    {x : ScopeOccurrenceId} (idle : (busyUnmark (busyMark count marked) unmarked).getD x 0 = 0) :
    count.getD x 0 = 0 ∨ x ∈ unmarked := by
  by_cases inside : x ∈ unmarked
  · exact .inr inside
  · left
    rw [Std.ExtTreeMap.getD_eq_getD_getElem?, busyUnmark_getElem?, ite_eq_left (List.count_eq_zero.mpr inside),
      ← Std.ExtTreeMap.getD_eq_getD_getElem?, busyMark_getD] at idle
    omega

end Kernel.Laws.State