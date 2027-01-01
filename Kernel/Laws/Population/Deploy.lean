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

A host that keeps each key's count and current entry apart, by key, reads only the part of the compact registry a
registration reads. A part `Agrees` with the registry on `keys` and `names` when it gives each key in `keys` the same
count and current entry, the same current entries subscribing each name in `names` and the same readings, whatever its
order. The registry's own `project` agrees; over any part that agrees, registering a deployment of those keys and names
answers as over the whole registry (a Timer start check alike, `Kernel.Laws.Population`); and registering a
summary keeps the agreement while leaving every other key's count and current entry as they were, so a host writes
back only the records of `keys`.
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

theorem findSome?_filter {α β : Type} (list : List α) (kept : α → Bool) (refusal : α → Option β) :
    (list.filter kept).findSome? refusal = list.findSome? fun a => if kept a then refusal a else none := by
  induction list with
  | nil => rfl
  | cons head rest ih => cases asked : kept head <;> simp [List.filter_cons, List.findSome?_cons, asked, ih]

/-- The same over the readings `kept` leaves, as a publication leaves those its address does not ask
(`Kernel.Population.publicationCriteriaRefusal`). -/
theorem of_readings_kept {α : Type} (kept : MessageCorrelation → Bool) (refusal : MessageCorrelation → Option α)
    (summaries : List DeploymentSummary) :
    ((CompactRegistry.of summaries).readings.filter kept).findSome? refusal =
      ((summaries.map (·.messageCorrelation)).filter kept).findSome? refusal := by
  rw [findSome?_filter, findSome?_filter, of_readings]

/-- `part` answers as `registry` does for `keys` and the Message start `names`. -/
structure Agrees (registry part : CompactRegistry) (keys names : List String) : Prop where
  count : ∀ key ∈ keys, part.count key = registry.count key
  current : ∀ key ∈ keys, part.current? key = registry.current? key
  subscribed : ∀ name ∈ names, ∀ entry : CurrentEntry,
    (entry ∈ part.current ∧ name ∈ entry.messageStartNames) ↔ (entry ∈ registry.current ∧ name ∈ entry.messageStartNames)
  readings : part.readings = registry.readings

/-- A search a weaker filter passes for every match finds the same element in the filtered list. -/
theorem find?_filter_of {α : Type} (list : List α) (keep found : α → Bool) (kept : ∀ a, found a = true → keep a = true) :
    (list.filter keep).find? found = list.find? found := by
  rw [List.find?_filter]
  congr 1
  funext a
  cases hfound : found a
  · simp
  · simp [kept a hfound]

/-- The registry's own projection agrees with it. -/
theorem project_agrees (registry : CompactRegistry) (keys names : List String) :
    Agrees registry (registry.project keys names) keys names where
  count key held := by
    unfold CompactRegistry.count CompactRegistry.project
    dsimp only
    rw [find?_filter_of]
    intro entry same
    have : entry.1 = key := by simpa using same
    simp [this, held]
  current key held := by
    unfold CompactRegistry.current? CompactRegistry.project
    dsimp only
    rw [find?_filter_of]
    intro entry same
    have : entry.key = key := by simpa using same
    simp [this, held]
  subscribed name named entry := by
    unfold CompactRegistry.project
    simp only [List.mem_filter, Bool.or_eq_true, List.any_eq_true, List.contains_iff_mem]
    constructor
    · rintro ⟨⟨member, _⟩, subscribes⟩
      exact ⟨member, subscribes⟩
    · rintro ⟨member, subscribes⟩
      exact ⟨⟨member, Or.inr ⟨name, subscribes, named⟩⟩, subscribes⟩
  readings := rfl

/-- Whether another key's current entry subscribes `name`, read over the registry. -/
theorem taken_contains (registry : CompactRegistry) (key name : String) :
    ((registry.current.filter (·.key != key)).flatMap (·.messageStartNames)).contains name =
      decide (∃ entry ∈ registry.current, entry.key ≠ key ∧ name ∈ entry.messageStartNames) := by
  rw [Bool.eq_iff_iff]
  simp only [List.contains_iff_mem, List.mem_flatMap, List.mem_filter, bne_iff_ne, ne_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨entry, ⟨member, other⟩, subscribes⟩
    exact ⟨entry, member, other, subscribes⟩
  · rintro ⟨entry, member, other, subscribes⟩
    exact ⟨entry, ⟨member, other⟩, subscribes⟩

/-- Over a part that agrees on the candidate's keys and Message start names, registering it answers alike. -/
theorem registerSummary_agrees (registry part : CompactRegistry) (keys names : List String)
    (agrees : Agrees registry part keys names) (deploymentId : Nat) (candidate : DeploymentSummary)
    (keyed : ∀ key ∈ candidate.keys, key ∈ keys) (named : ∀ name ∈ candidate.messageStartNames, name ∈ names) :
    registerSummary part deploymentId candidate = registerSummary registry deploymentId candidate := by
  have versions : summaryVersions part candidate = summaryVersions registry candidate := by
    unfold summaryVersions
    apply List.map_congr_left
    intro key member
    rw [agrees.count key (keyed key member)]
  have clash : summaryClash part candidate = summaryClash registry candidate := by
    unfold summaryClash
    dsimp only
    have same : candidate.messageStartNames.any
        ((part.current.filter (·.key != candidate.key)).flatMap (·.messageStartNames)).contains =
        candidate.messageStartNames.any
          ((registry.current.filter (·.key != candidate.key)).flatMap (·.messageStartNames)).contains := by
      have point : ∀ name ∈ candidate.messageStartNames,
          ((part.current.filter (·.key != candidate.key)).flatMap (·.messageStartNames)).contains name =
            ((registry.current.filter (·.key != candidate.key)).flatMap (·.messageStartNames)).contains name := by
        intro name member
        rw [taken_contains, taken_contains]
        congr 1
        apply propext
        constructor
        · rintro ⟨entry, inside, other, subscribes⟩
          exact ⟨entry, ((agrees.subscribed name (named name member) entry).mp ⟨inside, subscribes⟩).1, other, subscribes⟩
        · rintro ⟨entry, inside, other, subscribes⟩
          exact ⟨entry, ((agrees.subscribed name (named name member) entry).mpr ⟨inside, subscribes⟩).1, other, subscribes⟩
      rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
      constructor
      · rintro ⟨name, member, hit⟩
        exact ⟨name, member, (point name member) ▸ hit⟩
      · rintro ⟨name, member, hit⟩
        exact ⟨name, member, (point name member).symm ▸ hit⟩
    rw [same]
  unfold registerSummary
  rw [clash, versions]

/-- A key's current entry once `summary` is registered: its entry for the summary's key, else as before. -/
theorem withSummary_current? (registry : CompactRegistry) (summary : DeploymentSummary) (key : String) :
    (registry.withSummary summary).current? key = if summary.key = key then some summary.entry else registry.current? key := by
  unfold CompactRegistry.withSummary CompactRegistry.current?
  dsimp only
  rw [List.find?_append]
  by_cases same : summary.key = key
  · subst same
    have : (registry.current.filter (·.key != summary.key)).find? (·.key == summary.key) = none := by
      simp [List.find?_eq_none]
    simp [this, DeploymentSummary.entry]
  · rw [find?_filter_of]
    · have : ([summary.entry].find? (·.key == key)) = none := by simp [DeploymentSummary.entry, same]
      cases registry.current.find? (·.key == key) <;> simp [this, same]
    · intro entry found
      have : entry.key = key := by simpa using found
      simp [this, Ne.symm same]

/-- A key's count once `summary` is registered: one more when the summary contains it. -/
theorem withSummary_count (registry : CompactRegistry) (summary : DeploymentSummary) (key : String) :
    (registry.withSummary summary).count key =
      registry.count key + if (summary.versions.map (·.1)).contains key then 1 else 0 := by
  show CompactRegistry.count { counts := CompactRegistry.bump registry.counts (summary.versions.map (·.1)) } key = _
  rw [count_bump]
  rfl

/-- Registering `summary` in an agreeing part keeps it agreeing on `keys` and `names`. -/
theorem withSummary_agrees (registry part : CompactRegistry) (keys names : List String) (agrees : Agrees registry part keys names)
    (summary : DeploymentSummary) :
    Agrees (registry.withSummary summary) (part.withSummary summary) keys names where
  count key held := by rw [withSummary_count, withSummary_count, agrees.count key held]
  current key held := by rw [withSummary_current?, withSummary_current?, agrees.current key held]
  subscribed name named entry := by
    unfold CompactRegistry.withSummary
    simp only [List.mem_append, List.mem_filter, List.mem_singleton, bne_iff_ne, ne_eq]
    have base := agrees.subscribed name named entry
    constructor
    · rintro ⟨(⟨member, other⟩ | same), subscribes⟩
      · exact ⟨Or.inl ⟨(base.mp ⟨member, subscribes⟩).1, other⟩, subscribes⟩
      · exact ⟨Or.inr same, subscribes⟩
    · rintro ⟨(⟨member, other⟩ | same), subscribes⟩
      · exact ⟨Or.inl ⟨(base.mpr ⟨member, subscribes⟩).1, other⟩, subscribes⟩
      · exact ⟨Or.inr same, subscribes⟩
  readings := by
    unfold CompactRegistry.withSummary
    dsimp only
    rw [agrees.readings]

/-- Registering `summary` leaves the count of every key it does not contain and the current entry of every other key. -/
theorem withSummary_outside (registry : CompactRegistry) (summary : DeploymentSummary) (key : String)
    (other : summary.key ≠ key) (absent : (summary.versions.map (·.1)).contains key = false) :
    (registry.withSummary summary).count key = registry.count key ∧
      (registry.withSummary summary).current? key = registry.current? key := by
  rw [withSummary_count, withSummary_current?, absent]
  simp [other]

/-- Witness: a registry of two keys, its projection on one of them, and a candidate whose Message start name the
other key's current entry subscribes, refused alike over both. -/
def projectionWitness : CompactRegistry :=
  { counts := [("Orders", 2), ("Invoices", 1)]
    current := [{ deploymentId := 2, key := "Orders", messageStartNames := ["order"] },
      { deploymentId := 3, key := "Invoices", messageStartNames := ["invoice"] }] }

def projectionCandidate : DeploymentSummary :=
  { deploymentId := 4, key := "Shipments", keys := ["Shipments"], namesAddress := true, messageCorrelation := .modeledKey,
    messageStartNames := ["invoice"], timerStarts := [] }

example : (projectionWitness.project ["Shipments"] ["invoice"]).current.length = 1 := by decide +kernel

example : registerSummary (projectionWitness.project ["Shipments"] ["invoice"]) 4 projectionCandidate =
    .error "deployment.messageStartName" := rfl

example : registerSummary projectionWitness 4 projectionCandidate = .error "deployment.messageStartName" := rfl

end Kernel.Laws.Population
