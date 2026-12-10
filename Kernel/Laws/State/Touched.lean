module

public import Kernel.State.Rename
public import Kernel.Laws.State.Keyed
import all Kernel.State.Touched

/-! # Laws of the state: a map moved at its touched entries (DC12, DC21)

The commit moves a family at the entries it finds under its touched keys (`State.touchedFound`, `State.moveFound`), not
by rebuilding the whole map as `State.renameState` specifies (`State.moveAll`). The two agree whenever the move fixes
every entry the found ones leave out and keeps the entries' keys apart (`MovedAt`, `MovedAt.moveFound_eq`), which
covering keys give from either source (`TouchedCovers.movedAt`);
the full move's entries are then the left-out ones and the found ones moved, up to order (`toList_moveAll_split`), so a
count over them moves by the found entries alone (`count_moveAll_shift`), which is how the commit shifts its indexes.
-/

@[expose] public section

namespace Kernel.Laws.State.Keyed

open Kernel

variable {κ ν : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ]

/-! ## The four lookups' bodies

What `Kernel.State.Touched` computes, stated once for the laws that read it (guard 5): this is the one module that sees
its bodies. -/

omit [Std.LawfulEqOrd κ] in
theorem foundEntries_def (touched : List κ) (m : TreeMap κ ν compare) :
    foundEntries touched m = touched.filterMap fun k => (m[k]?).map (k, ·) := by
  unfold foundEntries; rfl

omit [Std.LawfulEqOrd κ] in
theorem touchedFound_def (moves : κ → Bool) (bound : Nat) (touched : Unit → List κ) (m : TreeMap κ ν compare) :
    touchedFound moves bound touched m =
      if m.size ≤ bound then m.toList.filter (moves ·.1) else foundEntries (touched ()) m := by
  unfold touchedFound; rfl

omit [Std.LawfulEqOrd κ] in
theorem moveAll_def (move : κ → ν → κ × ν) (m : TreeMap κ ν compare) :
    moveAll move m = m.foldl (fun acc k v => acc.insert (move k v).1 (move k v).2) ∅ := by
  unfold moveAll; rfl

omit [Std.LawfulEqOrd κ] in
theorem moveFound_def (found moved : List (κ × ν)) (m : TreeMap κ ν compare) :
    moveFound found moved m =
      moved.foldl (fun map entry => map.insert entry.1 entry.2) (found.foldl (fun kept entry => kept.erase entry.1) m) := by
  unfold moveFound; rfl

/-- Moving found entries leaves every key that neither list names as it was. -/
theorem moveFound_getElem?_outside (found moved : List (κ × ν)) (m : TreeMap κ ν compare) {key : κ}
    (notFound : key ∉ found.map (·.1)) (notMoved : key ∉ moved.map (·.1)) :
    (moveFound found moved m)[key]? = m[key]? := by
  have inserts : ∀ (l : List (κ × ν)) (acc : TreeMap κ ν compare), key ∉ l.map (·.1) →
      (l.foldl (fun map entry => map.insert entry.1 entry.2) acc)[key]? = acc[key]? := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons entry rest ih =>
      intro acc outside
      simp only [List.map_cons, List.mem_cons, not_or] at outside
      have apart : ¬ compare entry.1 key = .eq := fun h => outside.1 (Std.LawfulEqCmp.eq_of_compare h).symm
      rw [List.foldl_cons, ih _ outside.2, Std.ExtTreeMap.getElem?_insert]
      simp [apart]
  have erases : ∀ (l : List (κ × ν)) (acc : TreeMap κ ν compare), key ∉ l.map (·.1) →
      (l.foldl (fun kept entry => kept.erase entry.1) acc)[key]? = acc[key]? := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons entry rest ih =>
      intro acc outside
      simp only [List.map_cons, List.mem_cons, not_or] at outside
      have apart : ¬ compare entry.1 key = .eq := fun h => outside.1 (Std.LawfulEqCmp.eq_of_compare h).symm
      rw [List.foldl_cons, ih _ outside.2, Std.ExtTreeMap.getElem?_erase]
      simp [apart]
  rw [moveFound_def, inserts _ _ notMoved, erases _ _ notFound]

omit [Std.LawfulEqOrd κ] in
theorem mem_foundEntries {touched : List κ} {m : TreeMap κ ν compare} {e : κ × ν} :
    e ∈ foundEntries touched m ↔ e.1 ∈ touched ∧ m[e.1]? = some e.2 := by
  unfold foundEntries
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨k, inside, found⟩
    cases at_ : m[k]? with
    | none => rw [at_] at found; cases found
    | some v =>
      rw [at_] at found
      cases found
      exact ⟨inside, at_⟩
  · rintro ⟨inside, found⟩
    exact ⟨e.1, inside, by rw [found]; rfl⟩

omit [Std.LawfulEqOrd κ] in
theorem foundEntries_nodup {touched : List κ} {m : TreeMap κ ν compare} (distinct : touched.Nodup) :
    (foundEntries touched m).Nodup := by
  unfold foundEntries
  show List.Pairwise (· ≠ ·) _
  refine List.Pairwise.filterMap _ (fun a a' ne e inA e' inA' same => ne ?_) distinct
  subst same
  cases ha : m[a]? <;> rw [ha] at inA <;> cases inA
  cases ha' : m[a']? <;> rw [ha'] at inA' <;> cases inA'
  rfl

omit [Std.LawfulEqOrd κ] in
/-- Two entries of `m` the move keeps apart and moves onto one key are one. -/
theorem moved_same {move : κ → ν → κ × ν} {m : TreeMap κ ν compare}
    (apart : ∀ k v k' v', m[k]? = some v → m[k']? = some v' → (move k v).1 = (move k' v').1 → k = k')
    {e e' : κ × ν} (he : m[e.1]? = some e.2) (he' : m[e'.1]? = some e'.2)
    (onto : (move e'.1 e'.2).1 = (move e.1 e.2).1) : e' = e := by
  obtain ⟨a, b⟩ := e
  obtain ⟨a', b'⟩ := e'
  have keys : a' = a := apart _ _ _ _ he' he onto
  subst keys
  simp only at he he'
  rw [he] at he'
  cases he'
  rfl

theorem toList_nodup (m : TreeMap κ ν compare) : m.toList.Nodup := by
  have distinct := (Std.ExtTreeMap.distinct_keys_toList (t := m))
  show List.Pairwise (· ≠ ·) _
  exact distinct.imp fun {a b} ne same => ne (by rw [same]; exact Std.ReflCmp.compare_self)

/-- Two moves that agree on every entry of `m` move it alike. -/
theorem moveAll_congr {move move' : κ → ν → κ × ν} {m : TreeMap κ ν compare}
    (same : ∀ k v, m[k]? = some v → move k v = move' k v) : moveAll move m = moveAll move' m := by
  unfold moveAll
  rw [Std.ExtTreeMap.foldl_eq_foldl_toList, Std.ExtTreeMap.foldl_eq_foldl_toList]
  have step : ∀ (entries : List (κ × ν)), (∀ e ∈ entries, m[e.1]? = some e.2) → ∀ acc : TreeMap κ ν compare,
      entries.foldl (fun acc e => acc.insert (move e.1 e.2).1 (move e.1 e.2).2) acc =
        entries.foldl (fun acc e => acc.insert (move' e.1 e.2).1 (move' e.1 e.2).2) acc := by
    intro entries
    induction entries with
    | nil => exact fun _ _ => rfl
    | cons e rest ih =>
      intro inside acc
      simp only [List.foldl_cons]
      rw [same e.1 e.2 (inside e List.mem_cons_self)]
      exact ih (fun w member => inside w (List.mem_cons_of_mem _ member)) _
  exact step _ (fun e inside => Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp inside) _

/-- `found` is the entries of `m` whose key satisfies `T`, each once. -/
structure FoundOn (T : κ → Prop) (found : List (κ × ν)) (m : TreeMap κ ν compare) : Prop where
  mem : ∀ e, e ∈ found ↔ T e.1 ∧ m[e.1]? = some e.2
  nodup : found.Nodup

/-- `move` moves `m` at its entries `found`: they are the entries of some key set, `move` fixes every entry outside it,
and `move` keeps the entries' keys apart. -/
structure MovedAt (move : κ → ν → κ × ν) (found : List (κ × ν)) (m : TreeMap κ ν compare) : Prop where
  on : ∃ T : κ → Prop, FoundOn T found m ∧ ∀ k v, m[k]? = some v → ¬ T k → move k v = (k, v)
  apart : ∀ k v k' v', m[k]? = some v → m[k']? = some v' → (move k v).1 = (move k' v').1 → k = k'

/-- A commit's touched keys cover `m` for `move`: `move` fixes every entry whose key does not move, the keys `touched`
list every moving key with an entry, each once, and `move` keeps the entries' keys apart. -/
structure TouchedCovers (move : κ → ν → κ × ν) (moves : κ → Bool) (touched : List κ) (m : TreeMap κ ν compare) : Prop where
  fixes : ∀ k v, m[k]? = some v → moves k = false → move k v = (k, v)
  listed : ∀ k v, m[k]? = some v → moves k = true → k ∈ touched
  distinct : touched.Nodup
  apart : ∀ k v k' v', m[k]? = some v → m[k']? = some v' → (move k v).1 = (move k' v').1 → k = k'

/-- **What the commit finds under covering keys is where it moves the map**, from either source. -/
theorem TouchedCovers.movedAt {move : κ → ν → κ × ν} {moves : κ → Bool} {touched : List κ} {m : TreeMap κ ν compare}
    {bound : Nat} (covers : TouchedCovers move moves touched m) : MovedAt move (touchedFound moves bound (fun _ => touched) m) m := by
  refine ⟨?_, covers.apart⟩
  unfold touchedFound
  split
  · refine ⟨fun k => moves k = true, ⟨fun e => ?_, (toList_nodup m).filter _⟩, fun k v found out => covers.fixes k v found
      (by simpa using out)⟩
    rw [List.mem_filter, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  · refine ⟨fun k => k ∈ touched, ⟨fun e => mem_foundEntries, foundEntries_nodup covers.distinct⟩, fun k v found out =>
      covers.fixes k v found ?_⟩
    cases hk : moves k
    · rfl
    · exact absurd (covers.listed k v found hk) out

/-- What the commit finds from listing keys is the entries of some key set, outside which no key moves. -/
theorem touchedFound_on {moves : κ → Bool} {touched : List κ} {m : TreeMap κ ν compare} (bound : Nat)
    (listed : ∀ k v, m[k]? = some v → moves k = true → k ∈ touched) (distinct : touched.Nodup) :
    ∃ T : κ → Prop, FoundOn T (touchedFound moves bound (fun _ => touched) m) m ∧
      ∀ k v, m[k]? = some v → ¬ T k → moves k = false := by
  unfold touchedFound
  split
  · refine ⟨fun k => moves k = true, ⟨fun e => ?_, (toList_nodup m).filter _⟩, fun k v _ out => by simpa using out⟩
    rw [List.mem_filter, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  · refine ⟨fun k => k ∈ touched, ⟨fun e => mem_foundEntries, foundEntries_nodup distinct⟩, fun k v found out => ?_⟩
    cases hk : moves k
    · rfl
    · exact absurd (listed k v found hk) out

omit [Std.LawfulEqOrd κ] in
/-- Found entries hold each key once. -/
theorem FoundOn.keys_nodup {T : κ → Prop} {found : List (κ × ν)} {m : TreeMap κ ν compare} (on : FoundOn T found m) :
    (found.map (·.1)).Nodup := by
  refine List.pairwise_map.mpr (on.nodup.imp_of_mem fun {a b} am bm ne same => ne ?_)
  have av := ((on.mem a).mp am).2
  have bv := ((on.mem b).mp bm).2
  rw [same, bv] at av
  exact Prod.ext same (Option.some.inj av).symm

omit [Std.LawfulEqOrd κ] in
/-- Covering keys cover alike for a move that agrees on every entry. -/
theorem TouchedCovers.congr {move move' : κ → ν → κ × ν} {moves : κ → Bool} {touched : List κ} {m : TreeMap κ ν compare}
    (covers : TouchedCovers move moves touched m) (same : ∀ k v, m[k]? = some v → move k v = move' k v) :
    TouchedCovers move' moves touched m :=
  ⟨fun k v found stays => (same k v found).symm.trans (covers.fixes k v found stays), covers.listed, covers.distinct,
    fun k v k' v' found found' onto => covers.apart k v k' v' found found' (by rw [same k v found, same k' v' found', onto])⟩

/-- A fold of moved inserts none of whose keys is `y` keeps the start's value at `y`. -/
theorem insertMoved_absent (move : κ → ν → κ × ν) {y : κ} :
    ∀ (list : List (κ × ν)) (acc : TreeMap κ ν compare), (∀ e ∈ list, (move e.1 e.2).1 ≠ y) →
      (list.foldl (fun acc e => acc.insert (move e.1 e.2).1 (move e.1 e.2).2) acc)[y]? = acc[y]?
  | [], _, _ => rfl
  | e :: rest, acc, absent => by
    simp only [List.foldl_cons]
    rw [insertMoved_absent move rest _ fun w inside => absent w (List.mem_cons_of_mem _ inside),
      Std.ExtTreeMap.getElem?_insert]
    have apart : ¬ compare (move e.1 e.2).1 y = .eq := fun h =>
      absent e List.mem_cons_self (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
    simp [apart]

/-- A fold of moved inserts whose every entry moved onto `y` carries one value holds it there once one is inserted. -/
theorem insertMoved_present (move : κ → ν → κ × ν) {y : κ} {e : κ × ν} :
    ∀ (list : List (κ × ν)) (acc : TreeMap κ ν compare), e ∈ list → (move e.1 e.2).1 = y →
      (∀ w ∈ list, (move w.1 w.2).1 = y → (move w.1 w.2).2 = (move e.1 e.2).2) →
      (list.foldl (fun acc e => acc.insert (move e.1 e.2).1 (move e.1 e.2).2) acc)[y]? = some (move e.1 e.2).2
  | [], _, member, _, _ => by cases member
  | a :: rest, acc, member, named, same => by
    simp only [List.foldl_cons]
    by_cases later : ∃ w ∈ rest, (move w.1 w.2).1 = y
    · obtain ⟨w, inRest, wNamed⟩ := later
      rw [insertMoved_present move rest _ inRest wNamed fun u inside uNamed =>
        (same u (List.mem_cons_of_mem _ inside) uNamed).trans (same w (List.mem_cons_of_mem _ inRest) wNamed).symm]
      exact congrArg some (same w (List.mem_cons_of_mem _ inRest) wNamed)
    · have absent : ∀ w ∈ rest, (move w.1 w.2).1 ≠ y := fun w inside h => later ⟨w, inside, h⟩
      rw [insertMoved_absent move rest _ absent]
      rcases List.mem_cons.mp member with rfl | inRest
      · rw [named, Std.ExtTreeMap.getElem?_insert_self]
      · exact absurd named (absent e inRest)

/-- What the full move holds at `y`: the moved value of the one entry moved there, if the move keeps keys apart. -/
theorem moveAll_getElem? {move : κ → ν → κ × ν} {m : TreeMap κ ν compare}
    (apart : ∀ k v k' v', m[k]? = some v → m[k']? = some v' → (move k v).1 = (move k' v').1 → k = k') (y : κ) (v : ν) :
    (moveAll move m)[y]? = some v ↔ ∃ e : κ × ν, m[e.1]? = some e.2 ∧ move e.1 e.2 = (y, v) := by
  unfold moveAll
  rw [Std.ExtTreeMap.foldl_eq_foldl_toList]
  have inToList : ∀ {e : κ × ν}, e ∈ m.toList ↔ m[e.1]? = some e.2 := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some
  constructor
  · intro found
    by_cases hit : ∃ e ∈ m.toList, (move e.1 e.2).1 = y
    · obtain ⟨e, member, named⟩ := hit
      rw [insertMoved_present move _ _ member named fun w inside wNamed => by
        rw [moved_same apart (inToList.mp member) (inToList.mp inside) (wNamed.trans named.symm)]] at found
      refine ⟨e, inToList.mp member, ?_⟩
      rw [← named, ← Option.some.inj found]
    · rw [insertMoved_absent move _ _ fun e inside h => hit ⟨e, inside, h⟩] at found
      simp at found
  · rintro ⟨e, he, moved⟩
    have named : (move e.1 e.2).1 = y := by rw [moved]
    rw [insertMoved_present move _ _ (inToList.mpr he) named fun w inside wNamed => by
      rw [moved_same apart he (inToList.mp inside) (wNamed.trans named.symm)], moved]

/-- Every entry of the full move is an old entry moved, whether or not the move keeps keys apart. -/
theorem moveAll_getElem?_of {move : κ → ν → κ × ν} {m : TreeMap κ ν compare} {y : κ} {v : ν}
    (found : (moveAll move m)[y]? = some v) : ∃ e : κ × ν, m[e.1]? = some e.2 ∧ move e.1 e.2 = (y, v) :=
  foldMove_getElem? found

/-- A move that fixes every entry of `m` leaves `m`. -/
theorem moveAll_self {move : κ → ν → κ × ν} {m : TreeMap κ ν compare}
    (fixes : ∀ k v, m[k]? = some v → move k v = (k, v)) : moveAll move m = m := by
  have apart : ∀ k v k' v', m[k]? = some v → m[k']? = some v' → (move k v).1 = (move k' v').1 → k = k' :=
    fun k v k' v' found found' same => by rwa [fixes k v found, fixes k' v' found'] at same
  apply Std.ExtTreeMap.ext_getElem?
  intro y
  cases held : m[y]? with
  | some v => exact (moveAll_getElem? apart y v).mpr ⟨(y, v), held, fixes y v held⟩
  | none =>
    cases moved : (moveAll move m)[y]? with
    | none => rfl
    | some v =>
      obtain ⟨e, found, same⟩ := (moveAll_getElem? apart y v).mp moved
      rw [fixes e.1 e.2 found] at same
      cases same
      rw [found] at held
      cases held

/-- **The full move's entries are the old ones moved**, up to order, when the move keeps the keys apart. -/
theorem toList_moveAll_perm {move : κ → ν → κ × ν} {m : TreeMap κ ν compare}
    (apart : ∀ k v k' v', m[k]? = some v → m[k']? = some v' → (move k v).1 = (move k' v').1 → k = k') :
    (moveAll move m).toList.Perm (m.toList.map fun e => move e.1 e.2) := by
  have inToList : ∀ {e : κ × ν}, e ∈ m.toList ↔ m[e.1]? = some e.2 := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some
  have mapped : (m.toList.map fun e => move e.1 e.2).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (toList_nodup m).imp_of_mem fun {a b} inA inB ne same =>
      ne (moved_same apart (inToList.mp inB) (inToList.mp inA) (congrArg Prod.fst same))
  rw [List.perm_ext_iff_of_nodup (toList_nodup _) mapped]
  intro x
  rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, moveAll_getElem? apart, List.mem_map]
  constructor
  · rintro ⟨e, he, moved⟩
    exact ⟨e, inToList.mpr he, by rw [moved]⟩
  · rintro ⟨e, inside, moved⟩
    exact ⟨e, inToList.mp inside, by rw [moved]⟩

open Classical in
/-- Erasing the found entries' keys leaves `m` but at those keys. -/
theorem eraseFound_getElem? (y : κ) : ∀ (found : List (κ × ν)) (m : TreeMap κ ν compare),
    (found.foldl (fun kept entry => kept.erase entry.1) m)[y]? = if ∃ e ∈ found, e.1 = y then none else m[y]?
  | [], m => by simp
  | e :: rest, m => by
    simp only [List.foldl_cons]
    rw [eraseFound_getElem? y rest, Std.ExtTreeMap.getElem?_erase]
    by_cases same : e.1 = y
    · have hit : ∃ w ∈ e :: rest, w.1 = y := ⟨e, List.mem_cons_self, same⟩
      rw [ite_eq_left hit, same, ite_eq_left Std.ReflCmp.compare_self]
      split <;> rfl
    · have apart : ¬ compare e.1 y = .eq := fun h => same (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
      have miss : (∃ w ∈ e :: rest, w.1 = y) ↔ ∃ w ∈ rest, w.1 = y := by
        constructor
        · rintro ⟨w, inside, named⟩
          rcases List.mem_cons.mp inside with rfl | inside
          · exact absurd named same
          · exact ⟨w, inside, named⟩
        · rintro ⟨w, inside, named⟩; exact ⟨w, List.mem_cons_of_mem _ inside, named⟩
      rw [ite_eq_right apart]
      by_cases there : ∃ w ∈ rest, w.1 = y
      · rw [ite_eq_left there, ite_eq_left (miss.mpr there)]
      · rw [ite_eq_right there, ite_eq_right fun h => there (miss.mp h)]

/-- **Moving the found entries alone is moving the map whole** when the move fixes every entry left out and keeps the
entries' keys apart. -/
theorem MovedAt.moveFound_eq {move : κ → ν → κ × ν} {found moved' : List (κ × ν)} {m : TreeMap κ ν compare}
    (moved : MovedAt move found m) (named : moved' = found.map fun e => move e.1 e.2) : moveFound found moved' m = moveAll move m := by
  subst named
  obtain ⟨⟨T, on, fixes⟩, apart⟩ := moved
  apply Std.ExtTreeMap.ext_getElem?
  intro y
  unfold moveFound moveAll
  rw [Std.ExtTreeMap.foldl_eq_foldl_toList, List.foldl_map]
  have inToList : ∀ {e : κ × ν}, e ∈ m.toList ↔ m[e.1]? = some e.2 := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some
  have foundIn : ∀ {e}, e ∈ found → m[e.1]? = some e.2 := fun h => ((on.mem _).mp h).2
  have erasedAt : ∀ {k}, (∃ e ∈ found, e.1 = k) ↔ T k ∧ k ∈ m := by
    intro k
    constructor
    · rintro ⟨e, inside, rfl⟩
      exact ⟨((on.mem e).mp inside).1, Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [foundIn inside]; rfl)⟩
    · rintro ⟨t, present⟩
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp present)
      exact ⟨(k, v), (on.mem _).mpr ⟨t, hv⟩, rfl⟩
  by_cases hit : ∃ e ∈ m.toList, (move e.1 e.2).1 = y
  · obtain ⟨e, member, named⟩ := hit
    have he := inToList.mp member
    rw [insertMoved_present move m.toList ∅ member named fun w inside wNamed => by
      rw [moved_same apart he (inToList.mp inside) (wNamed.trans named.symm)]]
    by_cases t : T e.1
    · exact insertMoved_present move _ _ ((on.mem e).mpr ⟨t, he⟩) named fun w inside wNamed => by
        rw [moved_same apart he (foundIn inside) (wNamed.trans named.symm)]
    · have fixed := fixes e.1 e.2 he t
      rw [insertMoved_absent move _ _ fun w inside wNamed => t (by
        rw [← moved_same apart he (foundIn inside) (wNamed.trans named.symm)]
        exact ((on.mem w).mp inside).1)]
      rw [fixed] at named ⊢
      simp only at named ⊢
      subst named
      rw [eraseFound_getElem?, ite_eq_right fun h => t (erasedAt.mp h).1, he]
  · have absent : ∀ e ∈ m.toList, (move e.1 e.2).1 ≠ y := fun e inside h => hit ⟨e, inside, h⟩
    rw [insertMoved_absent move _ _ absent,
      insertMoved_absent move _ _ fun e inside => absent e (inToList.mpr (foundIn inside)), eraseFound_getElem?]
    split
    · simp
    · rename_i kept
      cases at_ : m[y]? with
      | none => simp
      | some v =>
        have t : ¬ T y := fun t => kept (erasedAt.mpr ⟨t, Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [at_]; rfl)⟩)
        exact absurd (by rw [fixes y v at_ t]) (absent (y, v) (inToList.mpr at_))

/-- **The full move's entries are the left-out ones and the found ones moved**, up to order. -/
theorem MovedAt.toList_moveAll_split {move : κ → ν → κ × ν} {found : List (κ × ν)} {m : TreeMap κ ν compare}
    (moved : MovedAt move found m) :
    ∃ kept : List (κ × ν), m.toList.Perm (kept ++ found) ∧
      (moveAll move m).toList.Perm (kept ++ found.map fun e => move e.1 e.2) := by
  obtain ⟨⟨T, on, fixes⟩, apart⟩ := moved
  classical
  have split : m.toList.Perm (m.toList.filter (fun e => ¬ T e.1) ++ found) := by
    refine (List.filter_append_perm (fun e => decide (¬ T e.1)) m.toList).symm.trans (List.Perm.append_left _ ?_)
    rw [List.perm_ext_iff_of_nodup ((toList_nodup m).filter _) on.nodup]
    intro e
    rw [List.mem_filter, on.mem, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some]
    simp [and_comm]
  have kept : ((m.toList.filter fun e => ¬ T e.1).map fun e => move e.1 e.2) = m.toList.filter fun e => ¬ T e.1 := by
    conv => rhs; rw [← List.map_id (m.toList.filter fun e => ¬ T e.1)]
    apply List.map_congr_left
    intro e inside
    rw [List.mem_filter, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some] at inside
    exact fixes e.1 e.2 inside.1 (by simpa using inside.2)
  refine ⟨_, split, (toList_moveAll_perm apart).trans ?_⟩
  have := split.map fun e => move e.1 e.2
  rwa [List.map_append, kept] at this

/-- **A count over the moved entries moves by the found ones alone**: the left-out ones are fixed. -/
theorem MovedAt.count_shift {α : Type} [BEq α] [LawfulBEq α] (g : κ × ν → List α) {move : κ → ν → κ × ν}
    {found : List (κ × ν)} {m : TreeMap κ ν compare} (moved : MovedAt move found m) (x : α) :
    ((moveAll move m).toList.flatMap g).count x + (found.flatMap g).count x =
      (m.toList.flatMap g).count x + ((found.map fun e => move e.1 e.2).flatMap g).count x := by
  obtain ⟨kept, before, after⟩ := moved.toList_moveAll_split
  rw [(after.flatMap_right g).count_eq, (before.flatMap_right g).count_eq]
  simp only [List.flatMap_append, List.count_append]
  omega

/-- **A count over the full move dominates the old count**: each entry's moved contribution is its old one mapped by
`f`, so `f y` counts at least as often after the move as `y` did before it. -/
theorem count_moveAll_le {α : Type} [BEq α] [LawfulBEq α] {move : κ → ν → κ × ν} {m : TreeMap κ ν compare}
    (apart : ∀ k v k' v', m[k]? = some v → m[k']? = some v' → (move k v).1 = (move k' v').1 → k = k')
    (g g' : κ × ν → List α) (f : α → α) (commutes : ∀ e : κ × ν, m[e.1]? = some e.2 → g (move e.1 e.2) = (g' e).map f)
    (y : α) : (m.toList.flatMap g').count y ≤ ((moveAll move m).toList.flatMap g).count (f y) := by
  rw [((toList_moveAll_perm apart).flatMap_right g).count_eq, List.flatMap_map]
  have congr : ∀ l : List (κ × ν), (∀ e ∈ l, m[e.1]? = some e.2) →
      (l.flatMap fun e => g (move e.1 e.2)) = (l.flatMap g').map f := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons e rest ih =>
      intro present
      rw [List.flatMap_cons, List.flatMap_cons, List.map_append, commutes e (present e List.mem_cons_self),
        ih fun w inside => present w (List.mem_cons_of_mem _ inside)]
  rw [congr _ fun e inside => Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp inside]
  exact List.count_le_count_map

open Classical in
/-- **An index moved at the found entries indexes the moved map**: one kept by every erase of an entry the map holds
(`leave`) and by every insert, at a key the map lacks, of an entry `good` admits (`enter`) is kept by dropping the found
entries and putting the moved ones, as the commit moves its owner and item indexes (`State.renameIndexes`). -/
theorem MovedAt.indexed {ι : Type} {move : κ → ν → κ × ν} {found : List (κ × ν)} {m : TreeMap κ ν compare}
    (P : ι → TreeMap κ ν compare → Prop) (drop put : ι → κ × ν → ι) (good : κ × ν → Prop)
    (leave : ∀ i (m : TreeMap κ ν compare) e, P i m → m[e.1]? = some e.2 → P (drop i e) (m.erase e.1))
    (enter : ∀ i (m : TreeMap κ ν compare) e, P i m → m[e.1]? = none → good e → P (put i e) (m.insert e.1 e.2))
    (moved : MovedAt move found m) (admitted : ∀ k v, m[k]? = some v → good (move k v)) {i : ι} (holds : P i m) :
    P ((found.map fun e => move e.1 e.2).foldl put (found.foldl drop i))
      (moveFound found (found.map fun e => move e.1 e.2) m) := by
  obtain ⟨⟨T, on, fixes⟩, apart⟩ := moved
  have foundIn : ∀ {e}, e ∈ found → m[e.1]? = some e.2 := fun h => ((on.mem _).mp h).2
  have same : ∀ a ∈ found, ∀ b ∈ found, a.1 = b.1 → a = b := fun a ha b hb h => by
    have values : some a.2 = some b.2 := by rw [← foundIn ha, ← foundIn hb, h]
    exact Prod.ext h (Option.some.inj values)
  have dropAll : ∀ (l : List (κ × ν)) (i : ι) (m' : TreeMap κ ν compare), P i m' → (l.map (·.1)).Nodup →
      (∀ e ∈ l, m'[e.1]? = some e.2) → P (l.foldl drop i) (l.foldl (fun kept entry => kept.erase entry.1) m') := by
    intro l
    induction l with
    | nil => intro i m' h _ _; exact h
    | cons e rest ih =>
      intro i m' h distinct present
      rw [List.map_cons, List.nodup_cons] at distinct
      refine ih _ _ (leave i m' e h (present e List.mem_cons_self)) distinct.2 fun w inside => ?_
      rw [Std.ExtTreeMap.getElem?_erase, ite_eq_right fun hit => distinct.1 (by
        rw [Std.LawfulEqCmp.compare_eq_iff_eq.mp hit]; exact List.mem_map_of_mem inside)]
      exact present w (List.mem_cons_of_mem _ inside)
  have putAll : ∀ (l : List (κ × ν)) (i : ι) (m' : TreeMap κ ν compare), P i m' → (l.map (·.1)).Nodup →
      (∀ e ∈ l, m'[e.1]? = none) → (∀ e ∈ l, good e) →
      P (l.foldl put i) (l.foldl (fun map entry => map.insert entry.1 entry.2) m') := by
    intro l
    induction l with
    | nil => intro i m' h _ _ _; exact h
    | cons e rest ih =>
      intro i m' h distinct absent fine
      rw [List.map_cons, List.nodup_cons] at distinct
      refine ih _ _ (enter i m' e h (absent e List.mem_cons_self) (fine e List.mem_cons_self)) distinct.2
        (fun w inside => ?_) fun w inside => fine w (List.mem_cons_of_mem _ inside)
      rw [Std.ExtTreeMap.getElem?_insert, ite_eq_right fun hit => distinct.1 (by
        rw [Std.LawfulEqCmp.compare_eq_iff_eq.mp hit]; exact List.mem_map_of_mem inside)]
      exact absent w (List.mem_cons_of_mem _ inside)
  unfold moveFound
  refine putAll _ _ _ (dropAll found i m holds (List.pairwise_map.mpr (on.nodup.imp_of_mem
    fun ha hb apart' h => apart' (same _ ha _ hb h))) fun e h => foundIn h) ?_ ?_ ?_
  · rw [List.map_map]
    exact List.pairwise_map.mpr (on.nodup.imp_of_mem
      fun ha hb apart' h => apart' (same _ ha _ hb (apart _ _ _ _ (foundIn ha) (foundIn hb) h)))
  · intro e inside
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp inside
    rw [eraseFound_getElem?]
    split
    · rfl
    · rename_i kept
      cases at_ : m[(move a.1 a.2).1]? with
      | none => rfl
      | some v =>
        have t : ¬ T (move a.1 a.2).1 := fun t => kept ⟨_, (on.mem ((move a.1 a.2).1, v)).mpr ⟨t, at_⟩, rfl⟩
        have fixed := fixes _ v at_ t
        have back := apart a.1 a.2 _ v (foundIn ha) at_ (by rw [fixed])
        exact absurd ⟨a, ha, back⟩ kept
  · intro e inside
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp inside
    exact admitted a.1 a.2 (foundIn ha)

end Kernel.Laws.State.Keyed
