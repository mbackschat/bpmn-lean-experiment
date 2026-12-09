module

public import Kernel.Population.Deploy
import all Kernel.Population.Deploy

/-! # Laws of the population: the compact registry

A host keeps the compact registry (`CompactRegistry`) of its registered deployments instead of their summaries, which grow with
every redeploy (HD2 of the [rewrite proposal](../../../docs/REWRITE-2-PROPOSAL.md)). Each reading of it equals the
reading of the summaries it was built from, registered in order: the current deployments are those no later summary
shares a key with (`Latest`), a key's current deployment is its last registered one, a key's count is the number of
summaries containing it, and the first refusal a reading gives over the registered readings is the same. So
registering a deployment and checking a Timer start over the compact registry answer as over every summary.
-/

@[expose] public section

namespace Kernel.Laws.Population

open Kernel Kernel.Population

/-- The summaries no later summary shares a key with, in registration order: the current deployment of each key. -/
def Latest : List DeploymentSummary → List DeploymentSummary
  | [] => []
  | summary :: later => if later.any (·.key == summary.key) then Latest later else summary :: Latest later

theorem latest_append (summaries : List DeploymentSummary) (summary : DeploymentSummary) :
    Latest (summaries ++ [summary]) = (Latest summaries).filter (·.key != summary.key) ++ [summary] := by
  induction summaries with
  | nil => simp [Latest]
  | cons head rest ih =>
    by_cases shared : head.key = summary.key
    · have : (rest ++ [summary]).any (·.key == head.key) = true := by simp [shared]
      simp only [List.cons_append, Latest, this, ite_true, ih]
      congr 1
      split <;> simp [shared]
    · have same : (rest ++ [summary]).any (·.key == head.key) = rest.any (·.key == head.key) := by
        simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false]
        have : (summary.key == head.key) = false := by simp; exact fun h => shared h.symm
        simp [this]
      simp only [List.cons_append, Latest, same, ih]
      by_cases later : rest.any (·.key == head.key) = true
      · simp [later]
      · have : (head.key != summary.key) = true := by simp [shared]
        simp [later, this]

/-- Induction from the right: a list is empty or a list with one more element at its end. -/
theorem snoc_induction {α : Type} {motive : List α → Prop} (nil : motive [])
    (snoc : ∀ list last, motive list → motive (list ++ [last])) : ∀ list, motive list := by
  intro list
  rw [← List.reverse_reverse list]
  induction list.reverse with
  | nil => exact nil
  | cons last rest ih => simpa using snoc rest.reverse last ih

theorem of_append (summaries : List DeploymentSummary) (summary : DeploymentSummary) :
    CompactRegistry.of (summaries ++ [summary]) = (CompactRegistry.of summaries).withSummary summary := by
  simp [CompactRegistry.of, List.foldl_append]

/-- The compact registry's current deployments are the entries of the latest summaries of their keys. -/
theorem of_current (summaries : List DeploymentSummary) :
    (CompactRegistry.of summaries).current = (Latest summaries).map (·.entry) := by
  induction summaries using snoc_induction with
  | nil => rfl
  | snoc summaries summary ih =>
    rw [of_append, latest_append, List.map_append]
    show (CompactRegistry.of summaries).current.filter (·.key != summary.key) ++ [summary.entry] = _
    rw [ih, List.filter_map]
    rfl

theorem find?_latest (summaries : List DeploymentSummary) (key : String) :
    (Latest summaries).find? (·.key == key) = (summaries.filter (·.key == key)).getLast? := by
  induction summaries using snoc_induction with
  | nil => rfl
  | snoc summaries summary ih =>
    rw [latest_append, List.filter_append]
    by_cases same : summary.key = key
    · subst same
      have : ((Latest summaries).filter (·.key != summary.key)).find? (·.key == summary.key) = none := by
        simp [List.find?_eq_none]
      simp [List.find?_append, this]
    · have kept : ((Latest summaries).filter (·.key != summary.key)).find? (·.key == key) =
          (Latest summaries).find? (·.key == key) := by
        rw [List.find?_filter]
        congr 1
        funext held
        by_cases keyed : held.key = key
        · simp [keyed, Ne.symm same]
        · simp [keyed]
      have dropped : [summary].filter (·.key == key) = [] := by simp [same]
      simp only [List.find?_append, kept, ih, dropped, List.append_nil]
      cases (summaries.filter (·.key == key)).getLast? <;> simp [same]

/-- A key's current deployment in the compact registry is the entry of its last registered summary. -/
theorem of_current? (summaries : List DeploymentSummary) (key : String) :
    (CompactRegistry.of summaries).current? key = ((summaries.filter (·.key == key)).getLast?).map (·.entry) := by
  simp only [CompactRegistry.current?, of_current, List.find?_map]
  rw [← find?_latest]
  rfl

theorem count_pairs (known : List String) (key : String) :
    (((known.map (·, 1)).find? (·.1 == key)).map (·.2)).getD 0 = if key ∈ known then 1 else 0 := by
  induction known with
  | nil => simp
  | cons head rest ih =>
    by_cases same : head = key
    · simp [same]
    · have : (head == key) = false := by simp [same]
      simp only [List.map_cons, List.find?_cons, this, ih, List.mem_cons]
      simp [Ne.symm same]

theorem count_bump (counts : List (String × Nat)) (keys : List String) (key : String) :
    CompactRegistry.count { counts := CompactRegistry.bump counts keys } key =
      CompactRegistry.count { counts } key + if keys.contains key then 1 else 0 := by
  unfold CompactRegistry.count CompactRegistry.bump
  dsimp only
  rw [List.find?_append, List.find?_map]
  have first : (fun entry : String × Nat => entry.1 == key) ∘
      (fun (entry : String × Nat) => (entry.1, if keys.contains entry.1 then entry.2 + 1 else entry.2)) =
      fun entry => entry.1 == key := by
    funext entry; rfl
  rw [first]
  cases held : counts.find? (·.1 == key) with
  | some entry =>
    have same : entry.1 = key := by simpa using List.find?_some held
    simp only [same, Option.map_some, Option.some_or, Option.getD_some]
    split <;> simp
  | none =>
    have absent : counts.any (·.1 == key) = false := by
      simp only [List.any_eq_false]
      intro entry member same
      exact (List.find?_eq_none.mp held) entry member same
    have member : key ∈ (keys.eraseDups.filter fun known => !counts.any (·.1 == known)) ↔ keys.contains key = true := by
      simp [List.mem_filter, List.mem_eraseDups, absent]
    simp only [Option.map_none, Option.none_or, Option.getD_none, Nat.zero_add]
    rw [count_pairs]
    by_cases listed : keys.contains key = true
    · simp only [member.mpr listed, ite_true, listed]
    · have : key ∉ (keys.eraseDups.filter fun known => !counts.any (·.1 == known)) := fun inside => listed (member.mp inside)
      have : keys.contains key = false := by simpa using listed
      simp only [*]

/-- A key's count in the compact registry is the number of summaries containing it. -/
theorem of_count (summaries : List DeploymentSummary) (key : String) :
    (CompactRegistry.of summaries).count key = (summaries.filter fun summary => summary.versions.any (·.1 == key)).length := by
  induction summaries using snoc_induction with
  | nil => rfl
  | snoc summaries summary ih =>
    rw [of_append, List.filter_append, List.length_append, ← ih]
    have contains : (summary.versions.map (·.1)).contains key = summary.versions.any (·.1 == key) := by
      rw [List.contains_eq_any_beq, List.any_map]
      congr 1
      funext entry
      exact BEq.comm
    show CompactRegistry.count { counts := CompactRegistry.bump (CompactRegistry.of summaries).counts (summary.versions.map (·.1)) } key = _
    rw [count_bump, contains]
    cases listed : summary.versions.any (·.1 == key) <;> simp [CompactRegistry.count, listed]

theorem readings_add {α : Type} (refusal : MessageCorrelation → Option α) (readings : List MessageCorrelation)
    (reading : MessageCorrelation) :
    (if readings.contains reading then readings else readings ++ [reading]).findSome? refusal =
      (readings ++ [reading]).findSome? refusal := by
  split
  · rename_i held
    rw [List.findSome?_append]
    cases found : readings.findSome? refusal with
    | some value => rfl
    | none =>
      have : refusal reading = none := List.findSome?_eq_none_iff.mp found reading (by simpa using held)
      simp [this]
  · rfl

/-- The first refusal a reading gives over the compact registry's readings is the one it gives over every summary's. -/
theorem of_readings {α : Type} (refusal : MessageCorrelation → Option α) (summaries : List DeploymentSummary) :
    (CompactRegistry.of summaries).readings.findSome? refusal = (summaries.map (·.messageCorrelation)).findSome? refusal := by
  induction summaries using snoc_induction with
  | nil => rfl
  | snoc summaries summary ih =>
    rw [of_append]
    show (if (CompactRegistry.of summaries).readings.contains summary.messageCorrelation then (CompactRegistry.of summaries).readings
      else (CompactRegistry.of summaries).readings ++ [summary.messageCorrelation]).findSome? refusal = _
    rw [readings_add, List.findSome?_append, ih, List.map_append, List.findSome?_append]
    rfl

end Kernel.Laws.Population
