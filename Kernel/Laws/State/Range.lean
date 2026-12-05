module

public import Kernel.State.Range
import all Kernel.State.Range

/-! # Laws of removal by key range

Lean v4.34.1's `Std.ExtTreeMap` states no lemma about its successor and predecessor lookups beyond their invariance
under equivalence, so this module reads them through the tree model (`Impl.toListModel`, `Impl.Ordered`): the key after
`k` is the first key of `toList` above it, the key before `k` the last below it (`getKeyGT?_eq`, `getKeyLT?_eq`), and
from that each names the nearest key on its side (`getKeyGT?_some`, `getKeyLT?_some`). The range removal of
`Kernel.State.Range` then equals the filter it replaces whenever the anchor and the removed keys form an interval of the
key order (`eraseRange_eq_filter`), an order of either orientation, and reading such an interval by the same walk is the filter of
the list view (`rangeKeys_eq_filter`, `rangeValues_eq_filter`). Nothing executable imports this module.
-/

@[expose] public section

open Std Std.DTreeMap.Internal

namespace Kernel.Laws.State.Range

/-! ## The successor and predecessor lookups, through the tree model -/

theorem getKeyGT?_go {α : Type} {δ : α → Type} [Ord α] [TransOrd α] (k : α) :
    ∀ (t : Impl α δ) (best : Option α), t.Ordered →
      Impl.getKeyGT?.go k best t = ((t.toListModel.map (·.1)).find? (fun x => compare k x == .lt)).or best
  | .leaf, best, _ => by simp [Impl.getKeyGT?.go]
  | .inner sz ky y l r, best, h => by
    simp only [Impl.getKeyGT?.go, Impl.toListModel_inner, List.map_append, List.map_cons, List.find?_append,
      List.find?_cons]
    have below : ∀ x ∈ l.toListModel.map (·.1), compare x ky = .lt := by
      intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact h.compare_left he
    cases hc : compare k ky with
    | lt =>
      simp only
      rw [getKeyGT?_go k l _ h.left]
      cases (l.toListModel.map (·.1)).find? (fun x => compare k x == .lt) <;> simp
    | eq | gt =>
      simp only
      rw [getKeyGT?_go k r best h.right]
      have none : (l.toListModel.map (·.1)).find? (fun x => compare k x == .lt) = none := by
        rw [List.find?_eq_none]
        intro x hx
        have kx : compare k x = .gt := by
          first
          | exact Std.OrientedCmp.gt_of_lt (Std.TransCmp.lt_of_lt_of_eq (below x hx) (Std.OrientedCmp.eq_symm hc))
          | exact Std.OrientedCmp.gt_of_lt (Std.TransCmp.lt_trans (below x hx) (Std.OrientedCmp.lt_of_gt hc))
        simp [kx]
      simp [none]

theorem getKeyLT?_go {α : Type} {δ : α → Type} [Ord α] [TransOrd α] (k : α) :
    ∀ (t : Impl α δ) (best : Option α), t.Ordered →
      Impl.getKeyLT?.go k best t = ((t.toListModel.map (·.1)).reverse.find? (fun x => compare k x == .gt)).or best
  | .leaf, best, _ => by simp [Impl.getKeyLT?.go]
  | .inner sz ky y l r, best, h => by
    simp only [Impl.getKeyLT?.go, Impl.toListModel_inner, List.map_append, List.map_cons, List.reverse_append,
      List.reverse_cons, List.find?_append, List.find?_singleton, List.append_assoc]
    have above : ∀ x ∈ r.toListModel.map (·.1), compare ky x = .lt := by
      intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact h.compare_right he
    cases hc : compare k ky with
    | gt =>
      simp only
      rw [getKeyLT?_go k r _ h.right]
      cases (r.toListModel.map (·.1)).reverse.find? (fun x => compare k x == .gt) <;> simp
    | eq | lt =>
      simp only
      rw [getKeyLT?_go k l best h.left]
      have none : (r.toListModel.map (·.1)).reverse.find? (fun x => compare k x == .gt) = none := by
        rw [List.find?_eq_none]
        intro x hx
        rw [List.mem_reverse] at hx
        have kx : compare k x = .lt := by
          first
          | exact Std.TransCmp.lt_of_eq_of_lt hc (above x hx)
          | exact Std.TransCmp.lt_trans hc (above x hx)
        simp [kx]
      simp [none]

variable {κ ν : Type} [Ord κ] [TransOrd κ]

/-- The key after `k` is the first key of the map above it. -/
theorem getKeyGT?_eq (m : ExtTreeMap κ ν compare) (k : κ) :
    m.getKeyGT? k = (m.toList.map (·.1)).find? (fun x => compare k x == .lt) := by
  obtain ⟨inner⟩ := m
  induction inner using ExtDTreeMap.inductionOn with
  | mk t =>
    show Impl.getKeyGT? k t.inner = ((Impl.Const.toList t.inner).map (·.1)).find? _
    rw [Impl.getKeyGT?, getKeyGT?_go k t.inner none t.wf.ordered, Impl.Const.toList_eq_toListModel_map]
    simp [List.map_map, Function.comp_def]

/-- The key before `k` is the last key of the map below it. -/
theorem getKeyLT?_eq (m : ExtTreeMap κ ν compare) (k : κ) :
    m.getKeyLT? k = (m.toList.map (·.1)).reverse.find? (fun x => compare k x == .gt) := by
  obtain ⟨inner⟩ := m
  induction inner using ExtDTreeMap.inductionOn with
  | mk t =>
    show Impl.getKeyLT? k t.inner = ((Impl.Const.toList t.inner).map (·.1)).reverse.find? _
    rw [Impl.getKeyLT?, getKeyLT?_go k t.inner none t.wf.ordered, Impl.Const.toList_eq_toListModel_map]
    simp [List.map_map, Function.comp_def]

/-- The first element a predicate finds in a list sorted by `R` precedes, by `R`, every other element it holds for. -/
theorem find?_first {γ : Type} {R : γ → γ → Prop} {p : γ → Bool} {l : List γ} (sorted : l.Pairwise R) {k : γ}
    (found : l.find? p = some k) : k ∈ l ∧ p k = true ∧ ∀ x ∈ l, p x = true → x = k ∨ R k x := by
  obtain ⟨pk, as, bs, split⟩ := List.find?_eq_some_iff_append.mp found
  obtain ⟨rfl, before⟩ := split
  refine ⟨by simp, pk, fun x hx px => ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact absurd px (by simpa using before x hx)
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inl rfl
    · exact Or.inr (List.rel_of_pairwise_cons (List.pairwise_append.mp sorted).2.1 hx)

variable [LawfulEqOrd κ]

theorem mem_keys {m : ExtTreeMap κ ν compare} {x : κ} : x ∈ m.toList.map (·.1) ↔ (m[x]?).isSome = true := by
  simp only [List.mem_map, Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨k, v⟩, h, rfl⟩; exact ⟨v, ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp h⟩
  · rintro ⟨v, h⟩; exact ⟨(x, v), ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr h, rfl⟩

omit [LawfulEqOrd κ] in
theorem keys_sorted (m : ExtTreeMap κ ν compare) : (m.toList.map (·.1)).Pairwise (fun a b => compare a b = .lt) :=
  List.pairwise_map.mpr (ExtTreeMap.ordered_keys_toList (t := m))

/-- **The successor lookup names the nearest key above.** -/
theorem getKeyGT?_some {m : ExtTreeMap κ ν compare} {a k : κ} (h : m.getKeyGT? a = some k) :
    (m[k]?).isSome = true ∧ compare a k = .lt ∧
      ∀ x, (m[x]?).isSome = true → compare a x = .lt → compare k x ≠ .gt := by
  rw [getKeyGT?_eq] at h
  obtain ⟨mem, ak, first⟩ := find?_first (keys_sorted m) h
  refine ⟨mem_keys.mp mem, by simpa using ak, fun x hx ax => ?_⟩
  rcases first x (mem_keys.mpr hx) (by simpa using ax) with rfl | lt
  · simp [ReflCmp.compare_self]
  · simp [lt]

theorem getKeyGT?_none {m : ExtTreeMap κ ν compare} {a : κ} (h : m.getKeyGT? a = none) :
    ∀ x, (m[x]?).isSome = true → compare a x ≠ .lt := by
  rw [getKeyGT?_eq, List.find?_eq_none] at h
  intro x hx ax
  exact absurd (h x (mem_keys.mpr hx)) (by simpa using ax)

/-- **The predecessor lookup names the nearest key below.** -/
theorem getKeyLT?_some {m : ExtTreeMap κ ν compare} {a k : κ} (h : m.getKeyLT? a = some k) :
    (m[k]?).isSome = true ∧ compare a k = .gt ∧
      ∀ x, (m[x]?).isSome = true → compare a x = .gt → compare x k ≠ .gt := by
  rw [getKeyLT?_eq] at h
  have sorted : (m.toList.map (·.1)).reverse.Pairwise (fun a b => compare b a = .lt) :=
    List.pairwise_reverse.mpr (keys_sorted m)
  obtain ⟨mem, ak, first⟩ := find?_first sorted h
  refine ⟨mem_keys.mp (List.mem_reverse.mp mem), by simpa using ak, fun x hx ax => ?_⟩
  rcases first x (List.mem_reverse.mpr (mem_keys.mpr hx)) (by simpa using ax) with rfl | lt
  · simp [ReflCmp.compare_self]
  · simp [lt]

theorem getKeyLT?_none {m : ExtTreeMap κ ν compare} {a : κ} (h : m.getKeyLT? a = none) :
    ∀ x, (m[x]?).isSome = true → compare a x ≠ .gt := by
  rw [getKeyLT?_eq, List.find?_eq_none] at h
  intro x hx ax
  exact absurd (h x (List.mem_reverse.mpr (mem_keys.mpr hx))) (by simpa using ax)

/-! ## Removal by key range is the filter -/

/-- The anchor and the keys `inside` selects form one interval of the key order: a key between two of them is one. -/
def Interval (anchor : κ) (inside : κ → Bool) : Prop :=
  ∀ a b c : κ, (a = anchor ∨ inside a = true) → (c = anchor ∨ inside c = true) →
    compare a b ≠ .gt → compare b c ≠ .gt → b = anchor ∨ inside b = true

omit [LawfulEqOrd κ] in
theorem getElem?_of_size_zero {m : ExtTreeMap κ ν compare} (h : m.size = 0) (x : κ) : m[x]? = none := by
  rw [ExtTreeMap.eq_empty_iff_size_eq_zero.mpr h, ExtTreeMap.getElem?_empty]

omit [LawfulEqOrd κ] in
theorem lt_irrefl' {a : κ} : compare a a ≠ .lt := by simp [ReflCmp.compare_self]

/-- The walk above the anchor removes exactly the selected keys above it. -/
theorem eraseAbove_getElem? {anchor : κ} {inside : κ → Bool} (interval : Interval anchor inside) :
    ∀ (fuel : Nat) (m : ExtTreeMap κ ν compare), m.size ≤ fuel → ∀ x,
      (eraseAbove anchor inside fuel m)[x]? = if inside x = true ∧ compare anchor x = .lt then none else m[x]? := by
  intro fuel
  induction fuel with
  | zero =>
    intro m size x
    simp only [eraseAbove, getElem?_of_size_zero (Nat.le_zero.mp size)]
    split <;> rfl
  | succ fuel ih =>
    intro m size x
    -- No selected key lies above the anchor once the nearest key above is not selected.
    have none_above : (∀ k, (m[k]?).isSome = true → compare anchor k = .lt → inside k = true → False) →
        m[x]? = if inside x = true ∧ compare anchor x = .lt then none else m[x]? := by
      intro empty
      split
      · next sel => cases hx : m[x]? with
        | none => rfl
        | some v => exact (empty x (by simp [hx]) sel.2 sel.1).elim
      · rfl
    simp only [eraseAbove]
    split
    · next k found =>
      obtain ⟨hk, ak, nearest⟩ := getKeyGT?_some found
      split
      · next ik =>
        have smaller : (m.erase k).size ≤ fuel := by
          rw [ExtTreeMap.size_erase, ExtTreeMap.contains_eq_isSome_getElem?]; simp only [hk, ↓reduceIte]; omega
        rw [ih _ smaller x, ExtTreeMap.getElem?_erase]
        by_cases kx : compare k x = .eq
        · obtain rfl := LawfulEqCmp.eq_of_compare kx
          simp [ik, ak]
        · simp [kx]
      · next ik =>
        apply none_above
        intro z hz az iz
        have kz := nearest z hz az
        rcases interval anchor k z (Or.inl rfl) (Or.inr iz) (by simp [ak]) kz with rfl | ik'
        · exact lt_irrefl' ak
        · exact ik ik'
    · next found =>
      apply none_above
      intro z hz az _
      exact getKeyGT?_none found z hz az

/-- The walk below the anchor removes exactly the selected keys below it. -/
theorem eraseBelow_getElem? {anchor : κ} {inside : κ → Bool} (interval : Interval anchor inside) :
    ∀ (fuel : Nat) (m : ExtTreeMap κ ν compare), m.size ≤ fuel → ∀ x,
      (eraseBelow anchor inside fuel m)[x]? = if inside x = true ∧ compare anchor x = .gt then none else m[x]? := by
  intro fuel
  induction fuel with
  | zero =>
    intro m size x
    simp only [eraseBelow, getElem?_of_size_zero (Nat.le_zero.mp size)]
    split <;> rfl
  | succ fuel ih =>
    intro m size x
    have none_below : (∀ k, (m[k]?).isSome = true → compare anchor k = .gt → inside k = true → False) →
        m[x]? = if inside x = true ∧ compare anchor x = .gt then none else m[x]? := by
      intro empty
      split
      · next sel => cases hx : m[x]? with
        | none => rfl
        | some v => exact (empty x (by simp [hx]) sel.2 sel.1).elim
      · rfl
    simp only [eraseBelow]
    split
    · next k found =>
      obtain ⟨hk, ak, nearest⟩ := getKeyLT?_some found
      split
      · next ik =>
        have smaller : (m.erase k).size ≤ fuel := by
          rw [ExtTreeMap.size_erase, ExtTreeMap.contains_eq_isSome_getElem?]; simp only [hk, ↓reduceIte]; omega
        rw [ih _ smaller x, ExtTreeMap.getElem?_erase]
        by_cases kx : compare k x = .eq
        · obtain rfl := LawfulEqCmp.eq_of_compare kx
          simp [ik, ak]
        · simp [kx]
      · next ik =>
        apply none_below
        intro z hz az iz
        have zk := nearest z hz az
        have ka : compare k anchor ≠ .gt := by
          rw [OrientedCmp.eq_swap (cmp := (compare : κ → κ → Ordering)), ak]; simp
        rcases interval z k anchor (Or.inr iz) (Or.inl rfl) zk ka with rfl | ik'
        · rw [ReflCmp.compare_self (cmp := (compare : κ → κ → Ordering))] at ak; cases ak
        · exact ik ik'
    · next found =>
      apply none_below
      intro z hz az _
      exact getKeyLT?_none found z hz az

omit [LawfulEqOrd κ] in
theorem eraseAbove_size_le {anchor : κ} {inside : κ → Bool} :
    ∀ (fuel : Nat) (m : ExtTreeMap κ ν compare), (eraseAbove anchor inside fuel m).size ≤ m.size := by
  intro fuel
  induction fuel with
  | zero => intro m; exact Nat.le_refl _
  | succ fuel ih =>
    intro m
    simp only [eraseAbove]
    split
    · split
      · exact Nat.le_trans (ih _) ExtTreeMap.size_erase_le
      · exact Nat.le_refl _
    · exact Nat.le_refl _

/-- **Removal by key range removes exactly the selected keys**, given that they form an interval with the anchor. -/
theorem eraseRange_getElem? (m : ExtTreeMap κ ν compare) {anchor : κ} {inside : κ → Bool}
    (interval : Interval anchor inside) (x : κ) :
    (eraseRange m anchor inside)[x]? = if inside x = true then none else m[x]? := by
  unfold eraseRange
  simp only
  generalize hm : (if inside anchor = true then m.erase anchor else m) = m'
  have m'_get : ∀ y, m'[y]? = if inside anchor = true ∧ compare anchor y = .eq then none else m[y]? := by
    intro y; subst hm
    by_cases ia : inside anchor = true
    · simp only [ia, ↓reduceIte, true_and, ExtTreeMap.getElem?_erase]
    · simp only [ia, Bool.false_eq_true, ↓reduceIte, false_and]
  rw [eraseBelow_getElem? interval _ _ (eraseAbove_size_le _ _) x, eraseAbove_getElem? interval _ _ (Nat.le_refl _) x,
    m'_get]
  cases ax : compare anchor x with
  | lt | gt => by_cases ix : inside x = true <;> simp [ix]
  | eq =>
    obtain rfl := LawfulEqCmp.eq_of_compare ax
    by_cases ix : inside anchor = true <;> simp [ix]

/-- **`eraseRange_eq_filter`**: removal by key range is the filter it replaces. -/
theorem eraseRange_eq_filter (m : ExtTreeMap κ ν compare) {anchor : κ} {inside : κ → Bool}
    (interval : Interval anchor inside) : eraseRange m anchor inside = m.filter fun k _ => !inside k := by
  apply ExtTreeMap.ext_getElem?
  intro x
  rw [eraseRange_getElem? m interval x, ExtTreeMap.getElem?_filter']
  by_cases ix : inside x = true
  · simp [ix]
  · cases m[x]? <;> simp [ix, Option.filter]

/-! ## Reading a key range is the filter of the list view -/

section Read

omit [Ord κ] [TransOrd κ] [LawfulEqOrd κ] in
/-- In a list sorted by `R`, the elements past `c` under `q` are the first one `find?` meets and those past it: what a
successor or predecessor walk reads. -/
theorem filter_past {R : κ → κ → Prop} {q : κ → κ → Bool} (trans : ∀ a b c, q a b = true → R b c → q a c = true)
    (back : ∀ a b, R a b → q b a = false) (irrefl : ∀ a, q a a = false) (forward : ∀ a b, R a b → q a b = true) :
    ∀ {l : List κ} {c k : κ}, l.Pairwise R → l.find? (q c) = some k → l.filter (q c) = k :: l.filter (q k) := by
  intro l c k sorted found
  obtain ⟨ck, split⟩ := List.find?_eq_some_iff_append.mp found
  obtain ⟨as, bs, rfl, before⟩ := split
  have after : ∀ b ∈ bs, R k b := fun b hb => List.rel_of_pairwise_cons (List.pairwise_append.mp sorted).2.1 hb
  have first : ∀ a ∈ as, R a k := fun a ha => (List.pairwise_append.mp sorted).2.2 a ha k (List.mem_cons_self ..)
  have pastC : bs.filter (q c) = bs := List.filter_eq_self.mpr fun b hb => trans c k b ck (after b hb)
  have pastK : bs.filter (q k) = bs := List.filter_eq_self.mpr fun b hb => forward k b (after b hb)
  have noneC : as.filter (q c) = [] := List.filter_eq_nil_iff.mpr fun a ha => by simpa using before a ha
  have noneK : as.filter (q k) = [] := List.filter_eq_nil_iff.mpr fun a ha => by simp [back a k (first a ha)]
  simp [List.filter_append, ck, irrefl, pastC, pastK, noneC, noneK]

omit [Ord κ] [TransOrd κ] [LawfulEqOrd κ] in
/-- A list whose `p`-elements are each preceded only by `p`-elements is read by `takeWhile p` as by `filter p`. -/
theorem takeWhile_eq_filter {p : κ → Bool} :
    ∀ {l : List κ}, l.Pairwise (fun a b => p b = true → p a = true) → l.takeWhile p = l.filter p
  | [], _ => rfl
  | y :: rest, closed => by
    obtain ⟨earlier, closed⟩ := List.pairwise_cons.mp closed
    by_cases py : p y = true
    · simp [py, takeWhile_eq_filter closed]
    · have none : rest.filter p = [] := List.filter_eq_nil_iff.mpr fun z hz pz => py (earlier z hz pz)
      simp [py, none]

omit [LawfulEqOrd κ] in
theorem length_keys (m : ExtTreeMap κ ν compare) : (m.toList.map (·.1)).length = m.size := by
  rw [List.length_map, ExtTreeMap.length_toList]

omit [LawfulEqOrd κ] in
/-- The walk above `cursor` reads the keys above it while `inside` holds. -/
theorem keysAbove_eq (m : ExtTreeMap κ ν compare) (inside : κ → Bool) :
    ∀ (fuel : Nat) (cursor : κ), ((m.toList.map (·.1)).filter fun x => compare cursor x == .lt).length ≤ fuel →
      keysAbove m inside fuel cursor = ((m.toList.map (·.1)).filter fun x => compare cursor x == .lt).takeWhile inside := by
  have past : ∀ {c k : κ}, (m.toList.map (·.1)).find? (fun x => compare c x == .lt) = some k →
      (m.toList.map (·.1)).filter (fun x => compare c x == .lt) =
        k :: (m.toList.map (·.1)).filter (fun x => compare k x == .lt) := fun found =>
    filter_past (R := fun a b => compare a b = .lt) (q := fun a b => compare a b == .lt)
      (fun a b c ab bc => by simpa using TransCmp.lt_trans (by simpa using ab) bc)
      (fun a b ab => by simp [OrientedCmp.gt_of_lt ab]) (fun a => by simp [ReflCmp.compare_self])
      (fun a b ab => by simp [ab]) (keys_sorted m) found
  intro fuel
  induction fuel with
  | zero =>
    intro cursor size
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp size)]; rfl
  | succ fuel ih =>
    intro cursor size
    simp only [keysAbove, getKeyGT?_eq]
    split
    · next k found =>
      rw [past found] at size ⊢
      rw [List.takeWhile_cons]
      split
      · rw [ih k (by rw [List.length_cons] at size; omega)]
      · rfl
    · next found =>
      rw [List.filter_eq_nil_iff.mpr fun x hx px => by simp [List.find?_eq_none.mp found x hx] at px]; rfl

omit [LawfulEqOrd κ] in
/-- The walk below `cursor` reads the keys below it while `inside` holds, the nearest first. -/
theorem keysBelow_eq (m : ExtTreeMap κ ν compare) (inside : κ → Bool) :
    ∀ (fuel : Nat) (cursor : κ), ((m.toList.map (·.1)).reverse.filter fun x => compare cursor x == .gt).length ≤ fuel →
      keysBelow m inside fuel cursor =
        ((m.toList.map (·.1)).reverse.filter fun x => compare cursor x == .gt).takeWhile inside := by
  have sorted : (m.toList.map (·.1)).reverse.Pairwise (fun a b => compare b a = .lt) :=
    List.pairwise_reverse.mpr (keys_sorted m)
  have past : ∀ {c k : κ}, (m.toList.map (·.1)).reverse.find? (fun x => compare c x == .gt) = some k →
      (m.toList.map (·.1)).reverse.filter (fun x => compare c x == .gt) =
        k :: (m.toList.map (·.1)).reverse.filter (fun x => compare k x == .gt) := fun found =>
    filter_past (R := fun a b => compare b a = .lt) (q := fun a b => compare a b == .gt)
      (fun a b c ab cb => by
        have ab : compare b a = .lt := OrientedCmp.lt_of_gt (by simpa using ab)
        simpa using OrientedCmp.gt_of_lt (TransCmp.lt_trans cb ab))
      (fun a b ba => by simp [ba]) (fun a => by simp [ReflCmp.compare_self])
      (fun a b ba => by simp [OrientedCmp.gt_of_lt ba]) sorted found
  intro fuel
  induction fuel with
  | zero =>
    intro cursor size
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp size)]; rfl
  | succ fuel ih =>
    intro cursor size
    simp only [keysBelow, getKeyLT?_eq]
    split
    · next k found =>
      rw [past found] at size ⊢
      rw [List.takeWhile_cons]
      split
      · rw [ih k (by rw [List.length_cons] at size; omega)]
      · rfl
    · next found =>
      rw [List.filter_eq_nil_iff.mpr fun x hx px => by simp [List.find?_eq_none.mp found x hx] at px]; rfl

omit [LawfulEqOrd κ] in
/-- A strictly sorted list is its elements below `a`, `a` itself and those above, each filtered. -/
theorem filter_around (p : κ → Bool) (a : κ) :
    ∀ {l : List κ}, l.Pairwise (fun x y => compare x y = .lt) →
      l.filter p = l.filter (fun x => p x && compare a x == .gt) ++ l.filter (fun x => p x && compare a x == .eq) ++
        l.filter (fun x => p x && compare a x == .lt)
  | [], _ => rfl
  | y :: rest, sorted => by
    obtain ⟨above, sorted⟩ := List.pairwise_cons.mp sorted
    cases ay : compare a y with
    | gt =>
      rw [List.filter_cons, List.filter_cons, List.filter_cons, List.filter_cons, filter_around p a sorted]
      cases p y <;> simp [ay]
    | eq =>
      have later : ∀ z ∈ rest, compare a z = .lt := fun z hz =>
        TransCmp.lt_of_eq_of_lt ay (above z hz)
      have none : ∀ c : Ordering, c ≠ .lt → rest.filter (fun x => p x && compare a x == c) = [] := fun c ne =>
        List.filter_eq_nil_iff.mpr fun z hz => by simp [later z hz, Ne.symm ne]
      have all : rest.filter (fun x => p x && compare a x == .lt) = rest.filter p :=
        List.filter_congr fun z hz => by simp [later z hz]
      rw [List.filter_cons, List.filter_cons, List.filter_cons, List.filter_cons, none .gt (by simp),
        none .eq (by simp), all]
      cases p y <;> simp [ay]
    | lt =>
      have later : ∀ z ∈ rest, compare a z = .lt := fun z hz => TransCmp.lt_trans ay (above z hz)
      have none : ∀ c : Ordering, c ≠ .lt → (y :: rest).filter (fun x => p x && compare a x == c) = [] := fun c ne =>
        List.filter_eq_nil_iff.mpr fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · simp [ay, Ne.symm ne]
          · simp [later z hz, Ne.symm ne]
      rw [none .gt (by simp), none .eq (by simp), List.nil_append, List.nil_append]
      exact List.filter_congr fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · simp [ay]
        · simp [later z hz]

omit [TransOrd κ] in
/-- In a strictly sorted list, the elements equal to `a` that `p` selects are `a`, if present and selected. -/
theorem filter_eq_anchor (p : κ → Bool) (a : κ) :
    ∀ {l : List κ}, l.Pairwise (fun x y => compare x y = .lt) →
      l.filter (fun x => p x && compare a x == .eq) = if p a && l.any (fun x => compare a x == .eq) then [a] else []
  | [], _ => by simp
  | y :: rest, sorted => by
    obtain ⟨above, sorted⟩ := List.pairwise_cons.mp sorted
    rw [List.filter_cons, List.any_cons, filter_eq_anchor p a sorted]
    by_cases ay : compare a y = .eq
    · obtain rfl := LawfulEqCmp.eq_of_compare ay
      have none : rest.any (fun x => compare a x == .eq) = false :=
        List.any_eq_false.mpr fun z hz => by simp [above z hz]
      cases p a <;> simp [ReflCmp.compare_self, none]
    · have differs : (compare a y == .eq) = false := by simp [ay]
      rw [differs, Bool.false_or]
      simp

/-- **`rangeKeys_eq_filter`**: reading a key range is the filter of the keys in key order, given that the anchor and
the selected keys form an interval. -/
theorem rangeKeys_eq_filter (m : ExtTreeMap κ ν compare) {anchor : κ} {inside : κ → Bool}
    (interval : Interval anchor inside) : rangeKeys m anchor inside = (m.toList.map (·.1)).filter inside := by
  have sorted := keys_sorted m
  have above : ((m.toList.map (·.1)).filter fun x => compare anchor x == .lt).Pairwise
      (fun a b => inside b = true → inside a = true) := by
    refine (List.pairwise_filter.mpr (sorted.imp fun h _ _ => h)).imp_of_mem fun {x y} hx _ xy iy => ?_
    have ax : compare anchor x = .lt := by simpa using (List.mem_filter.mp hx).2
    rcases interval anchor x y (.inl rfl) (.inr iy) (by simp [ax]) (by simp [xy]) with same | ix
    · subst same; simp [ReflCmp.compare_self] at ax
    · exact ix
  have below : ((m.toList.map (·.1)).reverse.filter fun x => compare anchor x == .gt).Pairwise
      (fun a b => inside b = true → inside a = true) := by
    refine (List.pairwise_filter.mpr ((List.pairwise_reverse.mpr sorted).imp fun h _ _ => h)).imp_of_mem
      fun {x y} hx _ yx iy => ?_
    have ax : compare anchor x = .gt := by simpa using (List.mem_filter.mp hx).2
    rcases interval y x anchor (.inr iy) (.inl rfl) (by simp [yx]) (by
        rw [OrientedCmp.eq_swap (cmp := (compare : κ → κ → Ordering)), ax]; simp) with same | ix
    · subst same; simp [ReflCmp.compare_self] at ax
    · exact ix
  have contains : m.contains anchor = (m.toList.map (·.1)).any (fun x => compare anchor x == .eq) := by
    rw [Bool.eq_iff_iff, List.any_eq_true, ExtTreeMap.contains_eq_isSome_getElem?, ← mem_keys]
    constructor
    · intro member; exact ⟨anchor, member, by simp [ReflCmp.compare_self]⟩
    · rintro ⟨x, member, same⟩
      obtain rfl : anchor = x := by simpa using same
      exact member
  unfold rangeKeys
  rw [keysAbove_eq m inside _ anchor (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (length_keys m))),
    keysBelow_eq m inside _ anchor (Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_reverse, length_keys]; exact Nat.le_refl _)),
    takeWhile_eq_filter above, takeWhile_eq_filter below, filter_around inside anchor sorted,
    filter_eq_anchor inside anchor sorted, contains]
  simp only [List.filter_reverse, List.reverse_reverse, List.filter_filter]

omit [LawfulEqOrd κ] in
/-- A value read off a key range stands in the map. -/
theorem mem_rangeValues {m : ExtTreeMap κ ν compare} {anchor : κ} {inside : κ → Bool} {value : ν}
    (member : value ∈ rangeValues m anchor inside) : ∃ k : κ, m[k]? = some value := by
  unfold rangeValues at member
  obtain ⟨k, _, found⟩ := List.mem_filterMap.mp member
  exact ⟨k, found⟩

/-- **`rangeValues_eq_filter`**: reading the values of a key range is the filter of the list view, in key order. -/
theorem rangeValues_eq_filter (m : ExtTreeMap κ ν compare) {anchor : κ} {inside : κ → Bool}
    (interval : Interval anchor inside) : rangeValues m anchor inside = (m.toList.filter (inside ·.1)).map (·.2) := by
  unfold rangeValues
  rw [rangeKeys_eq_filter m interval]
  suffices read : ∀ l : List (κ × ν), (∀ e ∈ l, e ∈ m.toList) →
      ((l.map (·.1)).filter inside).filterMap (m[·]?) = (l.filter (inside ·.1)).map (·.2) from read _ fun _ h => h
  intro l
  induction l with
  | nil => intro _; rfl
  | cons e rest ih =>
    intro listed
    have here : m[e.1]? = some e.2 := ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (listed e (List.mem_cons_self ..))
    rw [List.map_cons, List.filter_cons, List.filter_cons]
    cases ie : inside e.1 <;> simp [ih fun x hx => listed x (List.mem_cons_of_mem _ hx), here]

/-- A key range's values filtered by a value predicate are the filter of all values, when every value it selects lies
under a key in the range. -/
theorem filter_range_values (m : ExtTreeMap κ ν compare) {r : κ → Bool} {p : ν → Bool}
    (covers : ∀ k v, m[k]? = some v → p v = true → r k = true) :
    ((m.toList.filter (r ·.1)).map (·.2)).filter p = (m.toList.map (·.2)).filter p := by
  rw [List.filter_map, List.filter_map, List.filter_filter]
  congr 1
  refine List.filter_congr fun e member => ?_
  have found : m[e.1]? = some e.2 := ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp member
  simp only [Function.comp_apply]
  cases pe : p e.2
  · simp
  · simp [covers e.1 e.2 found pe]

/-- Two filters of a map agree when their predicates agree on its entries. -/
theorem filter_congr_entries (m : ExtTreeMap κ ν compare) {p q : κ → ν → Bool}
    (same : ∀ k v, m[k]? = some v → p k v = q k v) : m.filter p = m.filter q := by
  refine ExtTreeMap.ext_getElem? fun k => ?_
  rw [ExtTreeMap.getElem?_filter', ExtTreeMap.getElem?_filter']
  cases found : m[k]? with
  | none => rfl
  | some v => simp [Option.filter, same k v found]

end Read

/-! ## Removal of listed keys -/

section Listed

variable [DecidableEq κ]

/-- Erasing the keys of a list one by one removes exactly the listed keys. -/
theorem foldl_erase_getElem? : ∀ (l : List κ) (m : ExtTreeMap κ ν compare) (x : κ),
    (l.foldl (·.erase ·) m)[x]? = if x ∈ l then none else m[x]?
  | [], _, _ => by simp
  | key :: rest, m, x => by
    simp only [List.foldl_cons, foldl_erase_getElem? rest, ExtTreeMap.getElem?_erase, List.mem_cons]
    by_cases same : x = key
    · subst same; simp
    · have apart : ¬ compare key x = .eq := fun h => same (LawfulEqCmp.eq_of_compare h).symm
      by_cases inside : x ∈ rest <;> simp [apart, same, inside]

/-- **`foldl_erase_eq_filter`**: erasing the keys of a list one by one is the filter by the list. -/
theorem foldl_erase_eq_filter (l : List κ) (m : ExtTreeMap κ ν compare) :
    l.foldl (·.erase ·) m = m.filter fun key _ => !l.contains key := by
  refine ExtTreeMap.ext_getElem? fun x => ?_
  rw [foldl_erase_getElem?, ExtTreeMap.getElem?_filter']
  by_cases inside : x ∈ l <;> cases m[x]? <;> simp [inside, Option.filter_some]

/-- Erasing the key of each element of a list is the filter by the elements' keys. -/
theorem foldl_erase_map_eq_filter {α : Type} (f : α → κ) (l : List α) (m : ExtTreeMap κ ν compare) :
    l.foldl (fun m a => m.erase (f a)) m = m.filter fun key _ => !l.any (f · == key) := by
  have mapped : l.foldl (fun m a => m.erase (f a)) m = (l.map f).foldl (·.erase ·) m := by rw [List.foldl_map]
  rw [mapped, foldl_erase_eq_filter]
  simp only [List.contains_map, BEq.comm]

end Listed

end Kernel.Laws.State.Range
