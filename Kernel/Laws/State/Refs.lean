module

public import Kernel.State
public import Kernel.Laws.State.Keyed

/-! # Laws of the reference index (DC21, DC29)

The reference index (`State.refs`) holds each occurrence's identity under the occurrence's public key. These laws state
that coherence for any key function (`RefsBy`), so a writer's proof moves the index with the occurrence map one erase or
insert at a time and only then reads the keys in the state it writes (`RefsBy.congr`); `Laws.State.RefsIndexed` takes
the public key. Each writer erases through the record its map holds (`eraseBy`, `State.refsErase`), so no proof needs
the record's key as an input. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

open Kernel

/-- `refs` holds under the image `f o` of each occurrence `o` that `m` holds under `id` the identity `id`, and nothing
else. -/
abbrev RefsBy (f : Occurrence → OccurrenceKey) (refs : RefIndex) (m : OccurrenceMap) : Prop :=
  ∀ (k : OccurrenceKey) (id : OccurrenceId), refs[k]? = some id ↔ ∃ o, m[id]? = some o ∧ f o = k

/-- No two entries of `m` share an image under `f`. -/
abbrev KeysApart (f : Occurrence → OccurrenceKey) (m : OccurrenceMap) : Prop :=
  ∀ (id id' : OccurrenceId) (o o' : Occurrence), m[id]? = some o → m[id']? = some o' → f o = f o' → id = id'

/-- `refs` without the image under `f` of the record `m` holds under `id`, if any: `State.refsErase` for `f` and `m`
the state's key and occurrence map. -/
def eraseBy (f : Occurrence → OccurrenceKey) (m : OccurrenceMap) (refs : RefIndex) (id : OccurrenceId) : RefIndex :=
  match m[id]? with
  | some o => refs.erase (f o)
  | none => refs

variable {f g : Occurrence → OccurrenceKey} {refs : RefIndex} {m m' : OccurrenceMap}

theorem KeysApart.congr (apart : KeysApart f m) (same : ∀ x : OccurrenceId, m'[x]? = m[x]?) : KeysApart f m' :=
  fun id id' o o' at_ at' images => apart id id' o o' ((same id).symm.trans at_) ((same id').symm.trans at') images

theorem KeysApart.sub (apart : KeysApart f m) (sub : ∀ (x : OccurrenceId) (o : Occurrence), m'[x]? = some o → m[x]? = some o) : KeysApart f m' :=
  fun id id' o o' at_ at' images => apart id id' o o' (sub id o at_) (sub id' o' at') images

theorem KeysApart.erase (apart : KeysApart f m) (id : OccurrenceId) : KeysApart f (m.erase id) :=
  apart.sub fun x o at_ => by
    rw [Std.ExtTreeMap.getElem?_erase] at at_
    split at at_
    · cases at_
    · exact at_

/-- The index of an empty map is empty. -/
theorem RefsBy.empty : RefsBy f ∅ ∅ := fun k id => by simp

/-- The index read under another map with the same entries, through another key function that agrees on them. -/
theorem RefsBy.congr (indexed : RefsBy f refs m) (same : ∀ x : OccurrenceId, m'[x]? = m[x]?)
    (images : ∀ (id : OccurrenceId) (o : Occurrence), m[id]? = some o → g o = f o) : RefsBy g refs m' := by
  intro k id
  rw [indexed k id]
  constructor
  · rintro ⟨o, at_, rfl⟩
    exact ⟨o, (same id).trans at_, images id o at_⟩
  · rintro ⟨o, at_, rfl⟩
    rw [same] at at_
    exact ⟨o, at_, (images id o at_).symm⟩

/-- An erase of a key no entry has keeps the index. -/
theorem RefsBy.erase_none (indexed : RefsBy f refs m) {k : OccurrenceKey} (unheld : ∀ (id : OccurrenceId) (o : Occurrence), m[id]? = some o → f o ≠ k) :
    RefsBy f (refs.erase k) m := by
  intro k' id
  rw [Std.ExtTreeMap.getElem?_erase]
  split
  · rename_i same
    cases Std.LawfulEqCmp.compare_eq_iff_eq.mp same
    simp only [reduceCtorEq, false_iff, not_exists, not_and]
    exact fun o at_ image => unheld id o at_ image
  · exact indexed k' id

/-- The erase of a record's image moves the index with the erase of the record. -/
theorem RefsBy.erase (indexed : RefsBy f refs m) (apart : KeysApart f m) {id : OccurrenceId} {o : Occurrence}
    (found : m[id]? = some o) : RefsBy f (refs.erase (f o)) (m.erase id) := by
  intro k id'
  rw [Std.ExtTreeMap.getElem?_erase]
  by_cases hk : f o = k
  · subst hk
    rw [ite_eq_left (Std.ReflCmp.compare_self (cmp := compare))]
    simp only [reduceCtorEq, false_iff, not_exists, not_and]
    intro o' at_ image
    rw [Std.ExtTreeMap.getElem?_erase] at at_
    split at at_
    · cases at_
    · rename_i other
      exact other (Std.LawfulEqCmp.compare_eq_iff_eq.mpr (apart id id' o o' found at_ image.symm))
  · rw [ite_eq_right (fun same => hk (Std.LawfulEqCmp.compare_eq_iff_eq.mp same)), indexed k id']
    constructor
    · rintro ⟨o', at_, rfl⟩
      refine ⟨o', ?_, rfl⟩
      rw [Std.ExtTreeMap.getElem?_erase, ite_eq_right]
      · exact at_
      · intro same
        cases Std.LawfulEqCmp.compare_eq_iff_eq.mp same
        rw [found] at at_
        cases at_
        exact hk rfl
    · rintro ⟨o', at_, rfl⟩
      rw [Std.ExtTreeMap.getElem?_erase] at at_
      split at at_
      · cases at_
      · exact ⟨o', at_, rfl⟩

/-- An erase through the records of `m₀`, which holds every entry of `m` and keeps their images apart, moves the index
with the erase of the identity, whether or not `m` still holds it. -/
theorem RefsBy.eraseBy {m₀ : OccurrenceMap} (indexed : RefsBy f refs m) (apart : KeysApart f m₀)
    (sub : ∀ (x : OccurrenceId) (o : Occurrence), m[x]? = some o → m₀[x]? = some o) (id : OccurrenceId) :
    RefsBy f (Kernel.Laws.State.eraseBy f m₀ refs id) (m.erase id) := by
  unfold Kernel.Laws.State.eraseBy
  split
  · rename_i o found₀
    cases found : m[id]? with
    | some o' =>
      cases (sub id o' found).symm.trans found₀
      exact indexed.erase (apart.sub sub) found
    | none =>
      have gone : ∀ x : OccurrenceId, (m.erase id)[x]? = m[x]? := fun x => by
        rw [Std.ExtTreeMap.getElem?_erase]
        split
        · rename_i same
          cases Std.LawfulEqCmp.compare_eq_iff_eq.mp same
          exact found.symm
        · rfl
      refine (indexed.erase_none fun id' o' at_ image => ?_).congr gone fun _ _ _ => rfl
      have := apart id' id o' o (sub id' o' at_) found₀ image
      subst this
      rw [found] at at_
      cases at_
  · rename_i found₀
    have gone : ∀ x : OccurrenceId, (m.erase id)[x]? = m[x]? := fun x => by
      rw [Std.ExtTreeMap.getElem?_erase]
      split
      · rename_i same
        cases Std.LawfulEqCmp.compare_eq_iff_eq.mp same
        cases found : m[id]? with
        | none => rfl
        | some o => rw [sub id o found] at found₀; cases found₀
      · rfl
    exact indexed.congr gone fun _ _ _ => rfl

/-- `eraseBy` over a list, the map erased at the same identities. -/
theorem RefsBy.eraseAll {m₀ : OccurrenceMap} (apart : KeysApart f m₀) :
    ∀ (ids : List OccurrenceId) (refs : RefIndex) (m : OccurrenceMap), RefsBy f refs m →
      (∀ (x : OccurrenceId) (o : Occurrence), m[x]? = some o → m₀[x]? = some o) →
      RefsBy f (ids.foldl (Kernel.Laws.State.eraseBy f m₀) refs) (ids.foldl (·.erase ·) m)
  | [], _, _, indexed, _ => indexed
  | id :: rest, refs, m, indexed, sub => by
    simp only [List.foldl_cons]
    refine RefsBy.eraseAll apart rest _ _ (indexed.eraseBy apart sub id) fun x o at_ => ?_
    rw [Std.ExtTreeMap.getElem?_erase] at at_
    split at at_
    · cases at_
    · exact sub x o at_

/-- An insert under an identity `m` does not hold moves the index with the insert of the record, wherever the images
stay apart. -/
theorem RefsBy.insert (indexed : RefsBy f refs m) {id : OccurrenceId} {o : Occurrence} (absent : m[id]? = none)
    (apart : KeysApart f (m.insert id o)) : RefsBy f (refs.insert (f o) id) (m.insert id o) := by
  intro k id'
  rw [Std.ExtTreeMap.getElem?_insert]
  by_cases hk : f o = k
  · subst hk
    rw [ite_eq_left (Std.ReflCmp.compare_self (cmp := compare))]
    constructor
    · rintro ⟨⟩
      exact ⟨o, Std.ExtTreeMap.getElem?_insert_self, rfl⟩
    · rintro ⟨o', at_, image⟩
      exact congrArg some (apart id id' o o' Std.ExtTreeMap.getElem?_insert_self at_ image.symm)
  · rw [ite_eq_right (fun same => hk (Std.LawfulEqCmp.compare_eq_iff_eq.mp same)), indexed k id']
    constructor
    · rintro ⟨o', at_, rfl⟩
      refine ⟨o', ?_, rfl⟩
      rw [Std.ExtTreeMap.getElem?_insert, ite_eq_right]
      · exact at_
      · intro same
        cases Std.LawfulEqCmp.compare_eq_iff_eq.mp same
        rw [absent] at at_
        cases at_
    · rintro ⟨o', at_, rfl⟩
      rw [Std.ExtTreeMap.getElem?_insert] at at_
      split at at_
      · cases at_
        exact absurd rfl hk
      · exact ⟨o', at_, rfl⟩

/-- Replacing a record by one of the same image keeps the index. -/
theorem RefsBy.replace (indexed : RefsBy f refs m) {id : OccurrenceId} {o o' : Occurrence} (found : m[id]? = some o)
    (image : f o' = f o) : RefsBy f refs (m.insert id o') := by
  intro k id'
  rw [indexed k id']
  constructor
  · rintro ⟨v, at_, rfl⟩
    by_cases same : compare id id' = .eq
    · cases Std.LawfulEqCmp.compare_eq_iff_eq.mp same
      rw [found] at at_
      cases at_
      exact ⟨o', Std.ExtTreeMap.getElem?_insert_self, image⟩
    · refine ⟨v, ?_, rfl⟩
      rw [Std.ExtTreeMap.getElem?_insert, ite_eq_right same]
      exact at_
  · rintro ⟨v, at_, rfl⟩
    rw [Std.ExtTreeMap.getElem?_insert] at at_
    split at at_
    · rename_i same
      cases Std.LawfulEqCmp.compare_eq_iff_eq.mp same
      cases at_
      exact ⟨o, found, image.symm⟩
    · exact ⟨v, at_, rfl⟩

/-- Replacing the record under `id` by `o`: the old record's image erased, the new one's put. -/
theorem RefsBy.put (indexed : RefsBy f refs m) (apart : KeysApart f m) {id : OccurrenceId} {o : Occurrence}
    (apartAfter : KeysApart f (m.insert id o)) :
    RefsBy f ((Kernel.Laws.State.eraseBy f m refs id).insert (f o) id) (m.insert id o) := by
  have erased := indexed.eraseBy apart (fun _ _ at_ => at_) id
  have same : ∀ x : OccurrenceId, ((m.erase id).insert id o)[x]? = (m.insert id o)[x]? := fun x => by
    by_cases h : compare id x = .eq <;>
      simp only [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_erase, h, ↓reduceIte]
  have absent : (m.erase id)[id]? = none := by
    rw [Std.ExtTreeMap.getElem?_erase, ite_eq_left (Std.ReflCmp.compare_self (cmp := compare))]
  exact (erased.insert absent (apartAfter.congr same)).congr (fun x => (same x).symm) fun _ _ _ => rfl

/-- Inserts of the records `news`, each under its own identity, none held before and their images apart in the end. -/
theorem RefsBy.insertAll :
    ∀ (news : List Occurrence) (refs : RefIndex) (m : OccurrenceMap), RefsBy f refs m →
      (news.map (·.id)).Nodup → (∀ o ∈ news, m[o.id]? = none) →
      KeysApart f (news.foldl (fun m o => m.insert o.id o) m) →
      RefsBy f (news.foldl (fun refs o => refs.insert (f o) o.id) refs) (news.foldl (fun m o => m.insert o.id o) m)
  | [], _, _, indexed, _, _, _ => indexed
  | o :: rest, refs, m, indexed, nodup, absent, apart => by
    simp only [List.foldl_cons] at apart ⊢
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at nodup
    have grown : ∀ (l : List Occurrence) (m : OccurrenceMap), (∀ o' ∈ l, o'.id ≠ o.id) →
        (l.foldl (fun m o => m.insert o.id o) m)[o.id]? = m[o.id]? := by
      intro l
      induction l with
      | nil => intro _ _; rfl
      | cons o' l ih =>
        intro m apartIds
        simp only [List.foldl_cons]
        rw [ih _ fun o'' inside => apartIds o'' (List.mem_cons_of_mem _ inside), Std.ExtTreeMap.getElem?_insert, ite_eq_right]
        exact fun same => apartIds o' (List.mem_cons_self ..) (Std.LawfulEqCmp.compare_eq_iff_eq.mp same)
    have sub : ∀ (l : List Occurrence) (m : OccurrenceMap), (∀ o' ∈ l, (m)[o'.id]? = none) → (l.map (·.id)).Nodup →
        ∀ (x : OccurrenceId) (v : Occurrence), m[x]? = some v → (l.foldl (fun m o => m.insert o.id o) m)[x]? = some v := by
      intro l
      induction l with
      | nil => intro _ _ _ _ _ at_; exact at_
      | cons o' l ih =>
        intro m fresh nodup' x v at_
        simp only [List.foldl_cons]
        simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at nodup'
        refine ih _ (fun o'' inside => ?_) nodup'.2 x v ?_
        · rw [Std.ExtTreeMap.getElem?_insert, ite_eq_right (fun same => nodup'.1 o'' inside (Std.LawfulEqCmp.compare_eq_iff_eq.mp same).symm)]
          exact fresh o'' (List.mem_cons_of_mem _ inside)
        · rw [Std.ExtTreeMap.getElem?_insert, ite_eq_right]
          · exact at_
          · intro same
            cases Std.LawfulEqCmp.compare_eq_iff_eq.mp same
            rw [fresh o' (List.mem_cons_self ..)] at at_
            cases at_
    have first : KeysApart f (m.insert o.id o) := apart.sub fun x v at_ =>
      sub rest (m.insert o.id o) (fun o'' inside => by
          rw [Std.ExtTreeMap.getElem?_insert, ite_eq_right (fun same => nodup.1 o'' inside (Std.LawfulEqCmp.compare_eq_iff_eq.mp same).symm)]
          exact absent o'' (List.mem_cons_of_mem _ inside)) nodup.2 x v at_
    refine RefsBy.insertAll rest _ _ (indexed.insert (absent o (List.mem_cons_self ..)) first) nodup.2 (fun o'' inside => ?_) apart
    rw [Std.ExtTreeMap.getElem?_insert, ite_eq_right (fun same => nodup.1 o'' inside (Std.LawfulEqCmp.compare_eq_iff_eq.mp same).symm)]
    exact absent o'' (List.mem_cons_of_mem _ inside)

/-- The index built in one pass over `m`'s entries, each under its own key, wherever their images are apart. -/
theorem RefsBy.ofFold (keyed : Keyed.KeyedOn Occurrence.id m) (apart : KeysApart f m) :
    RefsBy f (m.foldl (fun refs _ o => refs.insert (f o) o.id) ∅) m := by
  intro k id
  rw [Std.ExtTreeMap.foldl_eq_foldl_toList]
  have built : ∀ (l : List (OccurrenceId × Occurrence)) (refs : RefIndex), (∀ p ∈ l, m[p.1]? = some p.2) →
      ((l.foldl (fun refs p => refs.insert (f p.2) p.2.id) refs)[k]? = some id ↔
        (refs[k]? = some id ∧ ∀ p ∈ l, f p.2 ≠ k) ∨ ∃ p ∈ l, p.2.id = id ∧ f p.2 = k) := by
    intro l
    induction l with
    | nil => intro refs _; simp
    | cons p l ih =>
      intro refs inside
      have atP := inside p (List.mem_cons_self ..)
      have rest := ih (refs.insert (f p.2) p.2.id) fun q member => inside q (List.mem_cons_of_mem _ member)
      simp only [List.foldl_cons]
      rw [rest, Std.ExtTreeMap.getElem?_insert]
      simp only [List.mem_cons, forall_eq_or_imp, exists_eq_or_imp]
      by_cases hk : f p.2 = k
      · subst hk
        rw [ite_eq_left (Std.ReflCmp.compare_self (cmp := compare))]
        simp only [Option.some.injEq, ne_eq, not_true_eq_false, false_and, and_true, and_false, false_or]
        constructor
        · rintro (⟨named, -⟩ | found)
          · exact .inl named
          · exact .inr found
        · rintro (named | found)
          · by_cases other : ∃ q ∈ l, q.2.id = id ∧ f q.2 = f p.2
            · exact .inr other
            · refine .inl ⟨named, fun q member image => other ⟨q, member, ?_, image⟩⟩
              have atQ := inside q (List.mem_cons_of_mem _ member)
              rw [← named, keyed _ _ atQ, keyed _ _ atP]
              exact apart _ _ _ _ atQ atP image
          · exact .inr found
      · rw [ite_eq_right (fun same => hk (Std.LawfulEqCmp.compare_eq_iff_eq.mp same))]
        simp only [hk, and_false, false_or, ne_eq, not_false_eq_true, true_and]
  rw [built m.toList ∅ fun p member => Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp member]
  simp only [Std.ExtTreeMap.getElem?_empty, reduceCtorEq, false_and, false_or]
  constructor
  · rintro ⟨p, member, named, image⟩
    have at_ := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp member
    exact ⟨p.2, by rw [← named, keyed _ _ at_]; exact at_, image⟩
  · rintro ⟨o, at_, image⟩
    exact ⟨(id, o), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr at_, keyed _ _ at_, image⟩

end Kernel.Laws.State
