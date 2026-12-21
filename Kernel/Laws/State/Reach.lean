module

public import Kernel.Laws.State.Count
import all Kernel.State.Reach

/-! # Laws of the kernel state: the reach index

`State.reachIn` counts `State.reachEntries` (`ReachCounted`, DC21), and `Compensations.resumes` the positions the
compensation runs' resumes hold (`ResumesCounted`): under each scope occurrence, each position key's entry is the number
of positions holding it, and no key is held with a count of zero, so a scope occurrence's keys are exactly the keys of its
positions (`ReachCounts.mem_iff`). Each owner primitive moves an index by the entries it adds and removes
(`ReachCounts.shift`); `Kernel.Laws.State.ReachKept` and `Kernel.Laws.State.Resumes` keep the laws once per primitive. Nothing executable
imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

open Kernel

/-- The count `index` holds for `key` under `scope`. -/
def reachCount (index : ReachIndex) (scope : ScopeOccurrenceId) (key : ReachKey) : Nat := (index.getD scope ∅).getD key 0

/-- No key is held with a count of zero. -/
def ReachPositive (index : ReachIndex) : Prop :=
  ∀ scope key, key ∈ index.getD scope ∅ → reachCount index scope key ≠ 0

/-- `index` counts the positions `entries`, with no zero entries. -/
structure ReachCounts (index : ReachIndex) (entries : List (ScopeOccurrenceId × ReachKey)) : Prop where
  count : ∀ scope key, reachCount index scope key = entries.count (scope, key)
  positive : ReachPositive index
  /-- No scope occurrence keeps an empty entry: `reachUnmark` erases the entry it empties, so the index is the literal
  map of its counts. -/
  nonEmpty : NoEmptyEntries index

/-- The reach index counts the positions of the state's entries (`State.reachEntries`). -/
abbrev ReachCounted (s : State) : Prop := ReachCounts s.reachIn s.reachEntries

/-- The positions the compensation runs' resumes hold, one run after another. -/
def resumeEntries (runs : RunMap) : List (ScopeOccurrenceId × ReachKey) := runs.toList.flatMap fun entry => entry.2.reach

/-- The resume index counts the positions the runs' resumes hold (`Compensations.resumes`). -/
abbrev ResumesCounted (compensation : Compensations) : Prop := ReachCounts compensation.resumes (resumeEntries compensation.runMap)

/-! ## The index's upkeep: one entry after another -/

@[simp] theorem reachMark_nil (index : ReachIndex) : reachMark index [] = index := by
  unfold reachMark; rfl

theorem reachMark_cons (index : ReachIndex) (entry : ScopeOccurrenceId × ReachKey) (rest : List (ScopeOccurrenceId × ReachKey)) :
    reachMark index (entry :: rest) = reachMark (reachMark index [entry]) rest := by
  unfold reachMark; rfl

theorem reachUnmark_cons (index : ReachIndex) (entry : ScopeOccurrenceId × ReachKey) (rest : List (ScopeOccurrenceId × ReachKey)) :
    reachUnmark index (entry :: rest) = reachUnmark (reachUnmark index [entry]) rest := by
  unfold reachUnmark; rfl

theorem compare_eq_iff_scope {x y : ScopeOccurrenceId} : compare x y = .eq ↔ x = y :=
  ⟨Std.LawfulEqCmp.eq_of_compare, fun h => h ▸ Std.ReflCmp.compare_self⟩

theorem compare_eq_iff_reachKey {x y : ReachKey} : compare x y = .eq ↔ x = y :=
  ⟨Std.LawfulEqCmp.eq_of_compare, fun h => h ▸ Std.ReflCmp.compare_self⟩

theorem reachMark_one_self (index : ReachIndex) (y : ScopeOccurrenceId) (k : ReachKey) :
    (reachMark index [(y, k)]).getD y ∅ = (index.getD y ∅).insert k ((index.getD y ∅).getD k 0 + 1) := by
  show (index.insert y ((index.getD y ∅).insert k ((index.getD y ∅).getD k 0 + 1))).getD y ∅ = _
  rw [Std.ExtTreeMap.getD_insert_self]

theorem reachMark_one_other (index : ReachIndex) {y scope : ScopeOccurrenceId} (k : ReachKey) (other : y ≠ scope) :
    (reachMark index [(y, k)]).getD scope ∅ = index.getD scope ∅ := by
  have apart : ¬ compare y scope = .eq := fun h => other (compare_eq_iff_scope.mp h)
  show (index.insert y ((index.getD y ∅).insert k ((index.getD y ∅).getD k 0 + 1))).getD scope ∅ = _
  rw [Std.ExtTreeMap.getD_insert]; simp [apart]

theorem settle_self (index : ReachIndex) (y : ScopeOccurrenceId) (rest : TreeMap ReachKey Nat compare) :
    (if rest.isEmpty then index.erase y else index.insert y rest).getD y ∅ = rest := by
  split
  · rename_i empty
    rw [Std.ExtTreeMap.getD_erase_self]
    exact (Std.ExtTreeMap.isEmpty_iff.mp empty).symm
  · rw [Std.ExtTreeMap.getD_insert_self]

theorem settle_other (index : ReachIndex) {y scope : ScopeOccurrenceId} (rest : TreeMap ReachKey Nat compare)
    (other : y ≠ scope) : (if rest.isEmpty then index.erase y else index.insert y rest).getD scope ∅ = index.getD scope ∅ := by
  have apart : ¬ compare y scope = .eq := fun h => other (compare_eq_iff_scope.mp h)
  split
  · rw [Std.ExtTreeMap.getD_erase]; simp [apart]
  · rw [Std.ExtTreeMap.getD_insert]; simp [apart]

/-- What one unmark leaves under the scope occurrence it unmarks: the empty set reads like an erased scope. -/
theorem reachUnmark_one_self (index : ReachIndex) (y : ScopeOccurrenceId) (k : ReachKey) :
    (reachUnmark index [(y, k)]).getD y ∅ = if (index.getD y ∅).getD k 0 ≤ 1 then (index.getD y ∅).erase k
      else (index.getD y ∅).insert k ((index.getD y ∅).getD k 0 - 1) :=
  settle_self index y _

theorem reachUnmark_one_other (index : ReachIndex) {y scope : ScopeOccurrenceId} (k : ReachKey) (other : y ≠ scope) :
    (reachUnmark index [(y, k)]).getD scope ∅ = index.getD scope ∅ :=
  settle_other index _ other

theorem reachMark_count (index : ReachIndex) (entries : List (ScopeOccurrenceId × ReachKey)) (scope : ScopeOccurrenceId)
    (key : ReachKey) : reachCount (reachMark index entries) scope key = reachCount index scope key + entries.count (scope, key) := by
  induction entries generalizing index with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨y, k⟩ := entry
    show reachCount (reachMark (reachMark index [(y, k)]) rest) scope key = _
    rw [ih, List.count_cons]
    unfold reachCount
    by_cases same : y = scope
    · subst same
      rw [reachMark_one_self, Std.ExtTreeMap.getD_insert]
      by_cases sameKey : k = key
      · subst sameKey; simp; omega
      · have apart : ¬ compare k key = .eq := fun h => sameKey (compare_eq_iff_reachKey.mp h)
        simp [apart, sameKey]
    · rw [reachMark_one_other index k same]
      simp [same]

theorem reachUnmark_count (index : ReachIndex) (entries : List (ScopeOccurrenceId × ReachKey)) (scope : ScopeOccurrenceId)
    (key : ReachKey) : reachCount (reachUnmark index entries) scope key = reachCount index scope key - entries.count (scope, key) := by
  induction entries generalizing index with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨y, k⟩ := entry
    show reachCount (reachUnmark (reachUnmark index [(y, k)]) rest) scope key = _
    rw [ih, List.count_cons]
    unfold reachCount
    by_cases same : y = scope
    · subst same
      rw [reachUnmark_one_self]
      by_cases sameKey : k = key
      · subst sameKey
        split <;> rename_i small
        · rw [Std.ExtTreeMap.getD_erase_self]; simp; omega
        · rw [Std.ExtTreeMap.getD_insert_self]; simp; omega
      · have apart : ¬ compare k key = .eq := fun h => sameKey (compare_eq_iff_reachKey.mp h)
        split <;> simp [Std.ExtTreeMap.getD_erase, Std.ExtTreeMap.getD_insert, apart, sameKey]
    · rw [reachUnmark_one_other index k same]
      simp [same]

/-- A key the index holds under a scope occurrence is a key of one of its positions, and conversely. -/
theorem ReachCounts.mem_iff {index : ReachIndex} {entries : List (ScopeOccurrenceId × ReachKey)}
    (counted : ReachCounts index entries) (scope : ScopeOccurrenceId) (key : ReachKey) :
    key ∈ index.getD scope ∅ ↔ (scope, key) ∈ entries := by
  constructor
  · intro held
    have nonzero := counted.positive scope key held
    rw [counted.count] at nonzero
    exact List.count_pos_iff.mp (Nat.pos_of_ne_zero nonzero)
  · intro entry
    have pos := List.count_pos_iff.mpr entry
    rw [← counted.count] at pos
    unfold reachCount at pos
    by_cases held : key ∈ index.getD scope ∅
    · exact held
    · rw [Std.ExtTreeMap.getD_eq_fallback held] at pos
      omega

theorem reachMark_positive {index : ReachIndex} (positive : ReachPositive index) (entries : List (ScopeOccurrenceId × ReachKey)) :
    ReachPositive (reachMark index entries) := by
  induction entries generalizing index with
  | nil => exact positive
  | cons entry rest ih =>
    obtain ⟨y, k⟩ := entry
    apply ih (index := reachMark index [(y, k)])
    intro scope key held
    unfold reachCount
    by_cases same : y = scope
    · subst same
      rw [reachMark_one_self] at held ⊢
      rw [Std.ExtTreeMap.getD_insert]
      by_cases sameKey : k = key
      · subst sameKey; simp
      · have apart : ¬ compare k key = .eq := fun h => sameKey (compare_eq_iff_reachKey.mp h)
        rw [Std.ExtTreeMap.mem_insert] at held
        simp only [apart, ite_false]
        exact positive y key (held.resolve_left apart)
    · rw [reachMark_one_other index k same] at held ⊢
      exact positive scope key held

theorem reachUnmark_positive {index : ReachIndex} (positive : ReachPositive index) (entries : List (ScopeOccurrenceId × ReachKey)) :
    ReachPositive (reachUnmark index entries) := by
  induction entries generalizing index with
  | nil => exact positive
  | cons entry rest ih =>
    obtain ⟨y, k⟩ := entry
    apply ih (index := reachUnmark index [(y, k)])
    intro scope key held
    unfold reachCount
    by_cases same : y = scope
    · subst same
      rw [reachUnmark_one_self] at held ⊢
      split at held <;> rename_i small <;> simp only [small, ite_true, ite_false]
      · rw [Std.ExtTreeMap.mem_erase] at held
        rw [Std.ExtTreeMap.getD_erase]
        simp only [held.1, ite_false]
        exact positive y key held.2
      · by_cases sameKey : k = key
        · subst sameKey; rw [Std.ExtTreeMap.getD_insert_self]; omega
        · have apart : ¬ compare k key = .eq := fun h => sameKey (compare_eq_iff_reachKey.mp h)
          rw [Std.ExtTreeMap.mem_insert] at held
          rw [Std.ExtTreeMap.getD_insert]
          simp only [apart, ite_false]
          exact positive y key (held.resolve_left apart)
    · rw [reachUnmark_one_other index k same] at held ⊢
      exact positive scope key held

@[simp] theorem reachUnmark_nil (index : ReachIndex) : reachUnmark index [] = index := by
  unfold reachUnmark; rfl

theorem reachMark_append (index : ReachIndex) (first second : List (ScopeOccurrenceId × ReachKey)) :
    reachMark index (first ++ second) = reachMark (reachMark index first) second := by
  simp only [reachMark, List.foldl_append]

theorem reachMark_one_comm (index : ReachIndex) (p q : ScopeOccurrenceId × ReachKey) :
    reachMark (reachMark index [p]) [q] = reachMark (reachMark index [q]) [p] := by
  obtain ⟨y, k⟩ := p
  obtain ⟨y', k'⟩ := q
  simp only [reachMark, List.foldl_cons, List.foldl_nil]
  apply Std.ExtTreeMap.ext_getElem?
  intro x
  simp only [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getD_insert, compare_eq_iff_scope]
  by_cases hy : y = x <;> by_cases hy' : y' = x
  · subst hy hy'
    simp only [ite_true, Option.some.injEq]
    apply Std.ExtTreeMap.ext_getElem?
    intro z
    simp only [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getD_insert, compare_eq_iff_reachKey]
    by_cases hk : k = z <;> by_cases hk' : k' = z
    · subst hk hk'; simp
    · subst hk; simp [hk']
    · subst hk'; simp [hk]
    · simp [hk, hk']
  · subst hy
    have apart : ¬ y' = y := hy'
    simp [apart]
  · subst hy'
    simp [hy]
  · simp [hy, hy']

theorem reachMark_one_swap (index : ReachIndex) (p : ScopeOccurrenceId × ReachKey) (entries : List (ScopeOccurrenceId × ReachKey)) :
    reachMark (reachMark index [p]) entries = reachMark (reachMark index entries) [p] := by
  induction entries generalizing index with
  | nil => rfl
  | cons q rest ih =>
    show reachMark (reachMark (reachMark index [p]) [q]) rest = reachMark (reachMark (reachMark index [q]) rest) [p]
    rw [reachMark_one_comm, ih]

/-- Marking two lists of entries in either order leaves one index. -/
theorem reachMark_swap (index : ReachIndex) (first second : List (ScopeOccurrenceId × ReachKey)) :
    reachMark (reachMark index first) second = reachMark (reachMark index second) first := by
  induction first generalizing index with
  | nil => rfl
  | cons p rest ih =>
    show reachMark (reachMark (reachMark index [p]) rest) second = reachMark (reachMark index second) (p :: rest)
    rw [ih, reachMark_one_swap]
    rfl

theorem NoEmptyEntries.reachMark {index : ReachIndex} (full : NoEmptyEntries index)
    (entries : List (ScopeOccurrenceId × ReachKey)) : NoEmptyEntries (reachMark index entries) := by
  unfold Kernel.reachMark
  induction entries generalizing index with
  | nil => exact full
  | cons entry rest ih => exact ih (full.insert _ (insert_ne_empty _ _ _))

theorem NoEmptyEntries.reachUnmark {index : ReachIndex} (full : NoEmptyEntries index)
    (entries : List (ScopeOccurrenceId × ReachKey)) : NoEmptyEntries (reachUnmark index entries) := by
  unfold Kernel.reachUnmark
  induction entries generalizing index with
  | nil => exact full
  | cons entry rest ih => exact ih (full.rest _ _)

/-- A writer that adds the positions `added` and removes `removed`, and moves the index by them, keeps it counted. -/
theorem ReachCounts.shift {index : ReachIndex} {entries after : List (ScopeOccurrenceId × ReachKey)}
    (counted : ReachCounts index entries) (added removed : List (ScopeOccurrenceId × ReachKey))
    (moved : ∀ x, after.count x + removed.count x = entries.count x + added.count x) :
    ReachCounts (reachUnmark (reachMark index added) removed) after := by
  refine ⟨fun scope key => ?_, reachUnmark_positive (reachMark_positive counted.positive added) removed,
    (counted.nonEmpty.reachMark added).reachUnmark removed⟩
  rw [reachUnmark_count, reachMark_count, counted.count]
  have := moved (scope, key)
  omega

/-- Positions counted alike are counted by one index. -/
theorem ReachCounts.congr {index : ReachIndex} {entries after : List (ScopeOccurrenceId × ReachKey)}
    (counted : ReachCounts index entries) (same : ∀ x, after.count x = entries.count x) : ReachCounts index after :=
  ⟨fun scope key => by rw [same]; exact counted.count scope key, counted.positive, counted.nonEmpty⟩

/-- A recount of `entries` counts them (`State.renameState`, and the host's decode in TypeScript). -/
theorem ReachCounts.recount (entries : List (ScopeOccurrenceId × ReachKey)) : ReachCounts (reachMark ∅ entries) entries :=
  ⟨fun scope key => by rw [reachMark_count]; simp [reachCount], reachMark_positive (fun _ _ held => by simp at held) _,
    NoEmptyEntries.reachMark (fun _ _ found => by simp at found) _⟩

/-- A writer that moves the reach index by the positions it adds and removes keeps it counted. -/
theorem ReachCounted.shift {s t : State} (counted : ReachCounted s) (added removed : List (ScopeOccurrenceId × ReachKey))
    (index : t.reachIn = reachUnmark (reachMark s.reachIn added) removed)
    (moved : ∀ x, t.reachEntries.count x + removed.count x = s.reachEntries.count x + added.count x) : ReachCounted t := by
  show ReachCounts t.reachIn t.reachEntries
  rw [index]; exact ReachCounts.shift counted added removed moved

/-- A writer that leaves the reach index and the positions alone keeps it counted. -/
theorem ReachCounted.frame {s t : State} (counted : ReachCounted s) (index : t.reachIn = s.reachIn)
    (entries : t.reachEntries = s.reachEntries) : ReachCounted t := by
  show ReachCounts t.reachIn t.reachEntries
  rw [index, entries]; exact counted

/-- No runs hold no resumes, and the empty index counts them. -/
theorem ReachCounts.none : ReachCounts (∅ : ReachIndex) (resumeEntries ∅) := by
  have empty : resumeEntries (∅ : RunMap) = [] := by simp [resumeEntries]
  rw [empty]
  exact ReachCounts.recount []

end Kernel.Laws.State
