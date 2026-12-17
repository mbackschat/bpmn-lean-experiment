module

public import Kernel.Laws.State.Keyed
public import Kernel.Laws.State.Parked

/-! # Laws of the kernel state: a Multi-Instance run's instances and their indexes

A run keeps one instance per item keyed by the item's index (`MultiInstanceRun.iterations`) with four indexes over
them (DC21): how many began (`begun`), how many completed (`completed`), how many were terminated (`terminated`) and the
items running in each scope occurrence (`active`). `Coherent` says they agree with the instances: the items run from `0` below the map's size, the waiting ones
are those from the begun count on, since instances begin in item order and never wait again, the completed and the
terminated count count theirs, and with the running ones they make the begun count, and `active` lists exactly the running
instances, each under its scope occurrence, keeping no empty set. That last clause needs no freshness or standing
premise: the commit renames scope occurrences (`State.renameState`) and keeps only standing ones apart
(`Laws.Step.rename_inj`), and its renaming of the index unites the sets of scope occurrences it merges
(`activeMerge`). So the index's readers equal the list readers they replaced in every coherent run, reachable or not:
whether some instance runs in a scope occurrence (`contains_eq`) and the first one in item order that does
(`activeIndex_eq`). Over a coherent run the list view `MultiInstanceRun.instances`, which the Multi-Instance laws read,
is the map read in item order (`instances_getElem?`, `iterations_slotsOf`), and the owner primitives
`MultiInstanceRun.beginAt`, `MultiInstanceRun.fill` and `MultiInstanceRun.terminate` set one member of it
(`beginAt_instances`, `endedBy_instances`) and keep the run coherent (`beginAt_coherent`, `endedBy_coherent`), as does renaming its scope occurrences (`rename_coherent`).
`SlotsSettled.coherent` holds every held run coherent. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel

/-- The instances `instances` keyed by item: what a run holds for that list view. -/
def Iteration.slotsOf (instances : List Iteration) : TreeMap Nat Iteration compare :=
  (List.range instances.length).foldl (fun slots index => slots.insert index (instances[index]?.getD .waiting)) ∅

/-- Whether an instance completed. -/
def Iteration.isFilled : Iteration → Bool
  | .completed _ => true
  | .waiting => false
  | .active _ => false
  | .terminated => false

/-- Whether an instance was terminated. -/
def Iteration.isTerminated : Iteration → Bool
  | .terminated => true
  | .waiting => false
  | .active _ => false
  | .completed _ => false

/-- Whether an instance runs. -/
def Iteration.isRunning : Iteration → Bool
  | .active _ => true
  | .waiting => false
  | .completed _ => false
  | .terminated => false

end Kernel

namespace Kernel.Laws.State

open Kernel

/-- Every scope occurrence the running-scope index keeps holds an item: none keeps an empty set (`activeDrop` erases it). -/
def ActiveCompact (index : ActiveIndex) : Prop := ∀ scope, scope ∈ index → ∃ item, item ∈ index.getD scope ∅

/-- A scope occurrence holding an item in the index is one of its keys. -/
theorem mem_of_mem_activeGetD {index : ActiveIndex} {scope : ScopeOccurrenceId} {item : Nat}
    (held : item ∈ index.getD scope ∅) : scope ∈ index := by
  rw [Std.ExtTreeMap.getD_eq_getD_getElem?] at held
  cases found : index[scope]? with
  | none => rw [found] at held; simp only [Option.getD_none, Std.ExtTreeMap.not_mem_empty] at held
  | some _ => exact Std.ExtTreeMap.isSome_getElem?_iff_mem.mp (by simp only [found, Option.isSome_some])

theorem mem_activeAdd {index : ActiveIndex} {scope scope' : ScopeOccurrenceId} {item item' : Nat} :
    item' ∈ (activeAdd index scope item).getD scope' ∅ ↔ (scope = scope' ∧ item' = item) ∨ item' ∈ index.getD scope' ∅ := by
  rw [activeAdd_def]
  rw [Std.ExtTreeMap.getD_insert]
  by_cases same : scope = scope'
  · subst same
    simp only [Std.ReflCmp.compare_self, ↓reduceIte, Std.ExtTreeMap.mem_insert, true_and]
    constructor
    · rintro (h | h)
      · exact .inl (Std.LawfulEqCmp.eq_of_compare h).symm
      · exact .inr h
    · rintro (rfl | h)
      · exact .inl Std.ReflCmp.compare_self
      · exact .inr h
  · have apart : ¬ compare scope scope' = .eq := fun h => same (Std.LawfulEqCmp.eq_of_compare h)
    simp only [apart, ↓reduceIte, same, false_and, false_or]

theorem mem_activeDrop {index : ActiveIndex} {scope scope' : ScopeOccurrenceId} {item item' : Nat} :
    item' ∈ (activeDrop index scope item).getD scope' ∅ ↔
      ¬ (scope = scope' ∧ item' = item) ∧ item' ∈ index.getD scope' ∅ := by
  rw [activeDrop_def]
  dsimp only
  by_cases same : scope = scope'
  · subst same
    have rest : item' ∈ (index.getD scope ∅).erase item ↔ ¬ item' = item ∧ item' ∈ index.getD scope ∅ := by
      rw [Std.ExtTreeMap.mem_erase]
      exact and_congr_left' ⟨fun h eq => h (eq ▸ Std.ReflCmp.compare_self), fun h eq => h (Std.LawfulEqCmp.eq_of_compare eq).symm⟩
    simp only [true_and]
    split
    · next empty =>
      rw [Std.ExtTreeMap.getD_erase_self, ← rest, Std.ExtTreeMap.isEmpty_iff.mp empty]
    · rw [Std.ExtTreeMap.getD_insert_self, rest]
  · have apart : ¬ compare scope scope' = .eq := fun h => same (Std.LawfulEqCmp.eq_of_compare h)
    split
    · rw [Std.ExtTreeMap.getD_erase]; simp only [apart, ↓reduceIte, same, false_and, not_false_eq_true, true_and]
    · rw [Std.ExtTreeMap.getD_insert]; simp only [apart, ↓reduceIte, same, false_and, not_false_eq_true, true_and]

theorem mem_activeMerge {index : ActiveIndex} {scope scope' : ScopeOccurrenceId} {items : TreeMap Nat Unit compare}
    {item : Nat} :
    item ∈ (activeMerge index scope items).getD scope' ∅ ↔ (scope = scope' ∧ item ∈ items) ∨ item ∈ index.getD scope' ∅ := by
  rw [activeMerge_def]
  rw [Std.ExtTreeMap.getD_insert]
  by_cases same : scope = scope'
  · subst same
    simp only [Std.ReflCmp.compare_self, ↓reduceIte, Std.ExtTreeMap.mem_union_iff, true_and]
    exact Or.comm
  · have apart : ¬ compare scope scope' = .eq := fun h => same (Std.LawfulEqCmp.eq_of_compare h)
    simp only [apart, ↓reduceIte, same, false_and, false_or]

theorem ActiveCompact.empty : ActiveCompact ∅ := fun _ member => absurd member Std.ExtTreeMap.not_mem_empty

theorem ActiveCompact.add {index : ActiveIndex} (compact : ActiveCompact index) (scope : ScopeOccurrenceId)
    (item : Nat) : ActiveCompact (activeAdd index scope item) := by
  intro scope' member
  by_cases same : scope = scope'
  · exact ⟨item, mem_activeAdd.mpr (.inl ⟨same, rfl⟩)⟩
  · have kept : scope' ∈ index := by
      rw [activeAdd_def] at member
      exact (Std.ExtTreeMap.mem_insert.mp member).resolve_left fun h => same (Std.LawfulEqCmp.eq_of_compare h)
    obtain ⟨inside, held⟩ := compact scope' kept
    exact ⟨inside, mem_activeAdd.mpr (.inr held)⟩

theorem ActiveCompact.drop {index : ActiveIndex} (compact : ActiveCompact index) (scope : ScopeOccurrenceId)
    (item : Nat) : ActiveCompact (activeDrop index scope item) := by
  intro scope' member
  rw [activeDrop_def] at member
  dsimp only at member
  split at member
  · obtain ⟨apart, kept⟩ := Std.ExtTreeMap.mem_erase.mp member
    obtain ⟨inside, held⟩ := compact scope' kept
    exact ⟨inside, mem_activeDrop.mpr ⟨fun ⟨same, _⟩ => apart (same ▸ Std.ReflCmp.compare_self), held⟩⟩
  · next full =>
    by_cases same : scope = scope'
    · subst same
      have : ¬ (index.getD scope ∅).erase item = ∅ := fun h => full (Std.ExtTreeMap.isEmpty_iff.mpr h)
      obtain ⟨inside, held⟩ := Classical.not_forall_not.mp
        (fun none => this (Std.ExtTreeMap.eq_empty_iff_forall_not_mem.mpr none))
      obtain ⟨apart, old⟩ := Std.ExtTreeMap.mem_erase.mp held
      exact ⟨inside, mem_activeDrop.mpr ⟨fun ⟨_, eq⟩ => apart (eq ▸ Std.ReflCmp.compare_self), old⟩⟩
    · have kept : scope' ∈ index :=
        (Std.ExtTreeMap.mem_insert.mp member).resolve_left fun h => same (Std.LawfulEqCmp.eq_of_compare h)
      obtain ⟨inside, held⟩ := compact scope' kept
      exact ⟨inside, mem_activeDrop.mpr ⟨fun ⟨eq, _⟩ => same eq, held⟩⟩

theorem ActiveCompact.merge {index : ActiveIndex} (compact : ActiveCompact index) (scope : ScopeOccurrenceId)
    {items : TreeMap Nat Unit compare} (nonempty : ∃ item, item ∈ items) : ActiveCompact (activeMerge index scope items) := by
  intro scope' member
  by_cases same : scope = scope'
  · obtain ⟨item, inside⟩ := nonempty
    exact ⟨item, mem_activeMerge.mpr (.inl ⟨same, inside⟩)⟩
  · have kept : scope' ∈ index := by
      rw [activeMerge_def] at member
      exact (Std.ExtTreeMap.mem_insert.mp member).resolve_left fun h => same (Std.LawfulEqCmp.eq_of_compare h)
    obtain ⟨inside, held⟩ := compact scope' kept
    exact ⟨inside, mem_activeMerge.mpr (.inr held)⟩

/-- The commit's renaming of a running-scope index (`State.renameSlots`), by the renaming `f` of scope occurrences. -/
abbrev activeRenamed (f : ScopeOccurrenceId → ScopeOccurrenceId) (index : ActiveIndex) : ActiveIndex :=
  index.foldl (fun renamed scope items => activeMerge renamed (f scope) items) ∅

/-- The renamed index lists under a scope occurrence the items of every scope occurrence the renaming maps to it,
whichever scope occurrences it merges. -/
theorem mem_activeRenamed {f : ScopeOccurrenceId → ScopeOccurrenceId} {index : ActiveIndex}
    {scope : ScopeOccurrenceId} {item : Nat} :
    item ∈ (activeRenamed f index).getD scope ∅ ↔ ∃ old, f old = scope ∧ item ∈ index.getD old ∅ := by
  have step : ∀ (entries : List (ScopeOccurrenceId × TreeMap Nat Unit compare)) (acc : ActiveIndex),
      item ∈ (entries.foldl (fun renamed entry => activeMerge renamed (f entry.1) entry.2) acc).getD scope ∅ ↔
        item ∈ acc.getD scope ∅ ∨ ∃ entry ∈ entries, f entry.1 = scope ∧ item ∈ entry.2 := by
    intro entries
    induction entries with
    | nil => intro acc; simp only [List.foldl_nil, List.not_mem_nil, false_and, exists_const, or_false]
    | cons entry rest ih =>
      intro acc
      rw [List.foldl_cons, ih, mem_activeMerge]
      constructor
      · rintro ((⟨same, inside⟩ | old) | ⟨other, mem, named, inside⟩)
        · exact .inr ⟨entry, List.mem_cons_self, same, inside⟩
        · exact .inl old
        · exact .inr ⟨other, List.mem_cons_of_mem _ mem, named, inside⟩
      · rintro (old | ⟨other, mem, named, inside⟩)
        · exact .inl (.inr old)
        · rcases List.mem_cons.mp mem with rfl | later
          · exact .inl (.inl ⟨named, inside⟩)
          · exact .inr ⟨other, later, named, inside⟩
  rw [activeRenamed, Std.ExtTreeMap.foldl_eq_foldl_toList, step, Std.ExtTreeMap.getD_empty]
  simp only [Std.ExtTreeMap.not_mem_empty, false_or]
  constructor
  · rintro ⟨entry, inside, named, held⟩
    refine ⟨entry.1, named, ?_⟩
    rw [Std.ExtTreeMap.getD_eq_getD_getElem?, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp inside]
    exact held
  · rintro ⟨old, named, held⟩
    rw [Std.ExtTreeMap.getD_eq_getD_getElem?] at held
    cases found : index[old]? with
    | none => rw [found] at held; simp only [Option.getD_none, Std.ExtTreeMap.not_mem_empty] at held
    | some items =>
      rw [found] at held
      exact ⟨(old, items), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr found, named, held⟩

/-- The renamed index keeps a scope occurrence the renaming maps some kept one to. -/
theorem mem_keys_activeRenamed {f : ScopeOccurrenceId → ScopeOccurrenceId} {index : ActiveIndex}
    {scope : ScopeOccurrenceId} : scope ∈ activeRenamed f index ↔ ∃ old ∈ index, f old = scope := by
  have step : ∀ (entries : List (ScopeOccurrenceId × TreeMap Nat Unit compare)) (acc : ActiveIndex),
      scope ∈ entries.foldl (fun renamed entry => activeMerge renamed (f entry.1) entry.2) acc ↔
        scope ∈ acc ∨ ∃ entry ∈ entries, f entry.1 = scope := by
    intro entries
    induction entries with
    | nil => intro acc; simp only [List.foldl_nil, List.not_mem_nil, false_and, exists_const, or_false]
    | cons entry rest ih =>
      intro acc
      rw [List.foldl_cons, ih, activeMerge_def, Std.ExtTreeMap.mem_insert]
      constructor
      · rintro ((same | old) | ⟨other, mem, named⟩)
        · exact .inr ⟨entry, List.mem_cons_self, Std.LawfulEqCmp.eq_of_compare same⟩
        · exact .inl old
        · exact .inr ⟨other, List.mem_cons_of_mem _ mem, named⟩
      · rintro (old | ⟨other, mem, named⟩)
        · exact .inl (.inr old)
        · rcases List.mem_cons.mp mem with rfl | later
          · exact .inl (.inl (named ▸ Std.ReflCmp.compare_self))
          · exact .inr ⟨other, later, named⟩
  rw [activeRenamed, Std.ExtTreeMap.foldl_eq_foldl_toList, step]
  simp only [Std.ExtTreeMap.not_mem_empty, false_or]
  constructor
  · rintro ⟨entry, inside, named⟩
    exact ⟨entry.1, Std.ExtTreeMap.isSome_getElem?_iff_mem.mp
      (by simp only [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp inside, Option.isSome_some]), named⟩
  · rintro ⟨old, kept, named⟩
    obtain ⟨items, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.isSome_getElem?_iff_mem.mpr kept)
    exact ⟨(old, items), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr found, named⟩

/-- Renaming an index by the identity rebuilds it, as a commit that renames nothing does. -/
theorem activeRenamed_id (index : ActiveIndex) :
    index.foldl (fun renamed scope items => activeMerge renamed scope items) ∅ = index := by
  change activeRenamed (fun scope => scope) index = index
  apply Std.ExtTreeMap.ext_getElem?
  intro scope
  have sets : (activeRenamed (fun scope => scope) index).getD scope ∅ = index.getD scope ∅ :=
    Std.ExtTreeMap.ext_mem_unit fun item => by
      rw [mem_activeRenamed]; exact ⟨fun ⟨_, same, held⟩ => same ▸ held, fun held => ⟨_, rfl, held⟩⟩
  by_cases kept : scope ∈ index
  · rw [Std.ExtTreeMap.getElem?_eq_some_getD (fallback := ∅) (mem_keys_activeRenamed.mpr ⟨scope, kept, rfl⟩),
      Std.ExtTreeMap.getElem?_eq_some_getD (fallback := ∅) kept, sets]
  · have gone : scope ∉ activeRenamed (fun scope => scope) index := fun inside => by
      obtain ⟨old, member, rfl⟩ := mem_keys_activeRenamed.mp inside
      exact kept member
    rw [Std.ExtTreeMap.getElem?_eq_none gone, Std.ExtTreeMap.getElem?_eq_none kept]

/-- Renaming a compact index keeps it compact: every set it unites holds an item. -/
theorem ActiveCompact.renamed {index : ActiveIndex} (compact : ActiveCompact index) (f : ScopeOccurrenceId → ScopeOccurrenceId) :
    ActiveCompact (activeRenamed f index) := by
  have step : ∀ (entries : List (ScopeOccurrenceId × TreeMap Nat Unit compare)) (acc : ActiveIndex),
      (∀ entry ∈ entries, ∃ item, item ∈ entry.2) → ActiveCompact acc →
        ActiveCompact (entries.foldl (fun renamed entry => activeMerge renamed (f entry.1) entry.2) acc) := by
    intro entries
    induction entries with
    | nil => exact fun _ _ kept => kept
    | cons entry rest ih =>
      intro acc held kept
      rw [List.foldl_cons]
      exact ih _ (fun other inside => held other (List.mem_cons_of_mem _ inside))
        (kept.merge _ (held entry List.mem_cons_self))
  rw [activeRenamed, Std.ExtTreeMap.foldl_eq_foldl_toList]
  refine step _ _ (fun entry inside => ?_) ActiveCompact.empty
  have found := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp inside
  obtain ⟨item, held⟩ := compact entry.1 (Std.ExtTreeMap.isSome_getElem?_iff_mem.mp (by simp only [found,
      Option.isSome_some]))
  rw [Std.ExtTreeMap.getD_eq_getD_getElem?, found] at held
  exact ⟨item, held⟩

/-- A run's indexes agree with its instances. -/
structure Coherent (run : MultiInstanceRun) : Prop where
  /-- The items run from `0` below the map's size. -/
  dense : ∀ i, i ∈ run.iterations ↔ i < run.iterations.size
  /-- The waiting instances are those from the begun count on. -/
  waiting : ∀ index, run.iterations[index]? = some .waiting ↔ run.begun ≤ index ∧ index < run.iterations.size
  /-- The running-scope index lists exactly the running instances, each under the scope occurrence it runs in. -/
  running : ∀ scope index, run.iterations[index]? = some (Iteration.active scope) ↔ index ∈ run.active.getD scope ∅
  /-- No scope occurrence keeps an empty set (`activeDrop` erases it). -/
  compact : ActiveCompact run.active
  /-- The completed count counts the completed instances. -/
  counted : run.completed = (run.instances.filter Iteration.isFilled).length
  /-- The terminated count counts the terminated instances. -/
  ended : run.terminated = (run.instances.filter Iteration.isTerminated).length
  /-- The completed, the terminated and the running instances are the begun ones. -/
  begun : run.completed + run.terminated + (run.instances.filter Iteration.isRunning).length = run.begun
  /-- Every running instance runs in a child of the body's scope occurrence (`beginInstances`). -/
  under : ∀ scope item, item ∈ run.active.getD scope ∅ → scope.parent? = some run.scope
  /-- An instance whose writes the record keeps runs until its `asyncAfter` job counts it (R-04): `endSlot` erases them
  as the instance ends, so no ended or waiting instance keeps writes for a later job to count again. -/
  awaits : ∀ index, index ∈ run.awaiting → ∃ scope, run.iterations[index]? = some (.active scope)

/-- The first `n` instances of `instances`, keyed by item, read back by item. -/
theorem slotsOf_prefix (instances : List Iteration) (n : Nat) :
    ((List.range n).foldl (fun slots index => slots.insert index (instances[index]?.getD .waiting))
        (∅ : TreeMap Nat Iteration compare)).size = n ∧
      ∀ i, ((List.range n).foldl (fun slots index => slots.insert index (instances[index]?.getD .waiting))
        (∅ : TreeMap Nat Iteration compare))[i]? = if i < n then some (instances[i]?.getD .waiting) else none := by
  induction n with
  | zero => exact ⟨by simp only [List.range_zero, List.foldl_nil, Std.ExtTreeMap.size_empty], fun i => by simp only [List.range_zero,
      List.foldl_nil, Std.ExtTreeMap.not_mem_empty, not_false_eq_true, getElem?_neg, Nat.not_lt_zero, ↓reduceIte]⟩
  | succ n ih =>
    obtain ⟨size, get⟩ := ih
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have fresh : ¬ (List.foldl (fun slots index => slots.insert index (instances[index]?.getD .waiting))
        (∅ : TreeMap Nat Iteration compare) (List.range n)).contains n := by
      rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, get n]; simp only [Nat.lt_irrefl, ↓reduceIte, Option.isSome_none,
          Bool.false_eq_true, not_false_eq_true]
    refine ⟨by rw [Std.ExtTreeMap.size_insert, ite_eq_right fresh, size], fun i => ?_⟩
    rw [Std.ExtTreeMap.getElem?_insert, get i]
    by_cases same : n = i
    · subst same; simp only [Std.compare_self, ↓reduceIte, Nat.lt_add_one]
    · have apart : compare n i ≠ .eq := fun eq => same (Std.LawfulEqCmp.eq_of_compare eq)
      rw [ite_eq_right apart]
      by_cases lower : i < n
      · simp only [lower, ↓reduceIte, Nat.lt_succ_of_lt lower]
      · simp only [lower, ↓reduceIte, show ¬i < n + 1 by omega]

/-- The instances keyed by item read back by item. -/
theorem slotsOf_getElem? (instances : List Iteration) (i : Nat) :
    (Iteration.slotsOf instances)[i]? = instances[i]? := by
  rw [Iteration.slotsOf, (slotsOf_prefix instances instances.length).2 i]
  by_cases inside : i < instances.length
  · simp only [inside, ↓reduceIte, getElem?_pos, Option.getD_some]
  · simp only [inside, ↓reduceIte, not_false_eq_true, getElem?_neg]

theorem slotsOf_size (instances : List Iteration) : (Iteration.slotsOf instances).size = instances.length :=
  (slotsOf_prefix instances instances.length).1

/-- A run holding the instances keyed from `instances` lists them. -/
theorem instances_slotsOf (run : MultiInstanceRun) (instances : List Iteration) :
    ({ run with iterations := Iteration.slotsOf instances } : MultiInstanceRun).instances = instances := by
  apply List.ext_getElem?
  intro i
  simp only [instances_def, slotsOf_size, List.getElem?_map]
  by_cases inside : i < instances.length
  · simp only [slotsOf_getElem?, List.getElem?_range inside, Option.map_some, List.getElem?_eq_getElem inside,
      Option.getD_some]
  · rw [List.getElem?_eq_none (by simp only [List.length_range]; omega), List.getElem?_eq_none (by omega)]; rfl

/-- A run literal holding the instances keyed from `instances` lists them. -/
@[simp] theorem instances_mk_slotsOf {scope : ScopeOccurrenceId} {element : ElementId} {occurrence : OccurrenceId}
    {members : Array Value} {strings : Bool} {begun completed terminated : Nat} {active : ActiveIndex}
    {results : List String} {awaiting} {instances : List Iteration} :
    (MultiInstanceRun.mk scope element occurrence members strings (Iteration.slotsOf instances) begun completed
      terminated active results awaiting).instances = instances :=
  instances_slotsOf ⟨scope, element, occurrence, members, strings, ∅, begun, completed, terminated, active, results, awaiting⟩ instances

theorem instances_length (run : MultiInstanceRun) : run.instances.length = run.iterations.size := by
  simp only [instances_def, List.length_map, List.length_range]

/-- Over items from `0` below the map's size, the list view reads the map. -/
theorem instances_getElem? {run : MultiInstanceRun} (dense : ∀ i, i ∈ run.iterations ↔ i < run.iterations.size)
    (i : Nat) : run.instances[i]? = run.iterations[i]? := by
  simp only [instances_def, List.getElem?_map]
  by_cases below : i < run.iterations.size
  · obtain ⟨x, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.isSome_getElem?_iff_mem.mpr ((dense i).mpr below))
    simp only [List.length_range, below, getElem?_pos, List.getElem_range, Option.map_some, found, Option.getD_some]
  · have absent : run.iterations[i]? = none := Std.ExtTreeMap.getElem?_eq_none fun member => below ((dense i).mp member)
    simp only [List.length_range, below, not_false_eq_true, getElem?_neg, Option.map_none, absent]

/-- Over items from `0` below the map's size, the map is the one keyed from the list view. -/
theorem iterations_slotsOf {run : MultiInstanceRun} (dense : ∀ i, i ∈ run.iterations ↔ i < run.iterations.size) :
    run.iterations = Iteration.slotsOf run.instances :=
  Std.ExtTreeMap.ext_getElem? fun i => by rw [slotsOf_getElem?, instances_getElem? dense]

/-- Setting instance `index` of a run whose items run from `0` below its size sets that member of the list view. -/
theorem instances_insert_of {run : MultiInstanceRun} {index : Nat} (mem : index ∈ run.iterations)
    (below : index < run.iterations.size) (slot : Iteration) :
    ({ run with iterations := run.iterations.insert index slot } : MultiInstanceRun).instances =
      run.instances.set index slot := by
  have kept : (run.iterations.insert index slot).size = run.iterations.size := by
    rw [Std.ExtTreeMap.size_insert, ite_eq_left (Std.ExtTreeMap.contains_iff_mem.mpr mem)]
  apply List.ext_getElem?
  intro i
  simp only [instances_def, kept, List.getElem?_set, List.length_map, List.length_range,
    List.getElem?_map]
  by_cases same : index = i
  · subst same; simp only [List.length_range, below, getElem?_pos, List.getElem_range, Option.map_some,
      Std.ExtTreeMap.mem_insert, Std.compare_self, true_or, Std.ExtTreeMap.getElem_insert_self, Option.getD_some,
      ↓reduceIte]
  · simp only [Std.ExtTreeMap.getElem?_insert]
    by_cases inside : i < run.iterations.size
    · simp only [Std.LawfulEqCmp.compare_eq_iff_eq, List.getElem?_range inside, Option.map_some, same, ↓reduceIte]
    · rw [List.getElem?_eq_none (by simp only [List.length_range]; omega)]; simp only [Std.LawfulEqCmp.compare_eq_iff_eq,
        Option.map_none, same, ↓reduceIte]

theorem instances_insert {run : MultiInstanceRun} (dense : ∀ i, i ∈ run.iterations ↔ i < run.iterations.size)
    {index : Nat} (below : index < run.iterations.size) (slot : Iteration) :
    ({ run with iterations := run.iterations.insert index slot } : MultiInstanceRun).instances =
      run.instances.set index slot :=
  instances_insert_of ((dense index).mpr below) below slot

/-- A member of the list view other than a waiting one is held by the map. -/
theorem held_of_instances {run : MultiInstanceRun} {index : Nat} {slot : Iteration}
    (found : run.instances[index]? = some slot) (real : slot ≠ .waiting) :
    index ∈ run.iterations ∧ index < run.iterations.size := by
  simp only [instances_def, List.getElem?_map] at found
  by_cases below : index < run.iterations.size
  · rw [List.getElem?_range below] at found
    refine ⟨Std.ExtTreeMap.isSome_getElem?_iff_mem.mp ?_, below⟩
    cases held : run.iterations[index]? with
    | none => simp only [Option.map_some, held, Option.getD_none, Option.some.injEq] at found; exact absurd found.symm real
    | some _ => rfl
  · rw [List.getElem?_eq_none (by simp only [List.length_range]; omega)] at found
    cases found

/-- Ending a running instance of the list view sets that member of it. -/
theorem endedBy_instances_of {run : MultiInstanceRun} {index : Nat} {scope : ScopeOccurrenceId}
    (found : run.instances[index]? = some (.active scope)) (how : InstanceEnd) :
    (endedBy run index how).instances = run.instances.set index how.slot := by
  obtain ⟨mem, below⟩ := held_of_instances found (by simp only [ne_eq, reduceCtorEq, not_false_eq_true])
  have view : (endedBy run index how).instances =
      ({ run with iterations := run.iterations.insert index how.slot } : MultiInstanceRun).instances :=
    instances_congr (by rw [endedBy_def])
  rw [view]
  exact instances_insert_of mem below how.slot

/-- A coherent run's list view at `index`, read off the map. -/
theorem Coherent.getElem? {run : MultiInstanceRun} (coherent : Coherent run) (i : Nat) :
    run.instances[i]? = run.iterations[i]? :=
  instances_getElem? coherent.dense i

/-- The item `MultiInstanceRun.activeIndex` reads for a scope occurrence of a coherent run runs there. -/
theorem Coherent.held_of {run : MultiInstanceRun} (coherent : Coherent run) {index : Nat} {scope : ScopeOccurrenceId}
    (named : run.activeIndex scope = some index) : run.iterations[index]? = some (.active scope) :=
  (coherent.running scope index).mpr (Std.ExtTreeMap.minKey?_mem (by rwa [activeIndex_def] at named))

/-- The item `MultiInstanceRun.activeIndex` reads for a scope occurrence of a coherent run is a running member of its
list view. -/
theorem Coherent.slot_of {run : MultiInstanceRun} (coherent : Coherent run) {index : Nat} {scope : ScopeOccurrenceId}
    (named : run.activeIndex scope = some index) : run.instances[index]? = some (.active scope) := by
  rw [coherent.getElem?]; exact coherent.held_of named

/-- The completed, the terminated and the running instances are no more than there are, and all of them exactly when
none waits. -/
theorem counts_le (instances : List Iteration) :
    (instances.filter Iteration.isFilled).length + (instances.filter Iteration.isTerminated).length +
      (instances.filter Iteration.isRunning).length ≤ instances.length := by
  induction instances with
  | nil => simp only [List.filter_nil, List.length_nil, Nat.add_zero, Std.le_refl]
  | cons slot rest ih =>
    cases slot <;> simp [List.filter_cons, Iteration.isFilled, Iteration.isTerminated, Iteration.isRunning] <;> omega

/-- As many instances completed or were terminated as there are exactly when each of them did. -/
theorem counts_all (instances : List Iteration) :
    (instances.filter Iteration.isFilled).length + (instances.filter Iteration.isTerminated).length = instances.length ↔
      ∀ slot ∈ instances, ∃ how : InstanceEnd, slot = how.slot := by
  induction instances with
  | nil => simp only [List.filter_nil, List.length_nil, Nat.add_zero, List.not_mem_nil, false_implies, implies_true]
  | cons slot rest ih =>
    have bound := counts_le rest
    rw [List.forall_mem_cons, ← ih]
    cases slot with
    | completed output =>
      have ended : ∃ how : InstanceEnd, Iteration.completed output = how.slot := ⟨.completed output, rfl⟩
      simp only [List.filter_cons, Iteration.isFilled, Iteration.isTerminated, Bool.false_eq_true, ↓reduceIte,
        List.length_cons, ended, true_and]
      omega
    | terminated =>
      have ended : ∃ how : InstanceEnd, Iteration.terminated = how.slot := ⟨.terminated, rfl⟩
      simp only [List.filter_cons, Iteration.isFilled, Iteration.isTerminated, Bool.false_eq_true, ↓reduceIte,
        List.length_cons, ended, true_and]
      omega
    | waiting =>
      have open_ : ¬ ∃ how : InstanceEnd, Iteration.waiting = how.slot := fun ⟨how, eq⟩ => how.slot_ne_waiting eq.symm
      simp only [List.filter_cons, Iteration.isFilled, Iteration.isTerminated, Bool.false_eq_true, ↓reduceIte,
        List.length_cons, open_, false_and, iff_false]
      omega
    | active scope =>
      have open_ : ¬ ∃ how : InstanceEnd, Iteration.active scope = how.slot := fun ⟨how, eq⟩ => how.slot_ne_active scope eq.symm
      simp only [List.filter_cons, Iteration.isFilled, Iteration.isTerminated, Bool.false_eq_true, ↓reduceIte,
        List.length_cons, open_, false_and, iff_false]
      omega

/-- A coherent run's instances all ended (`MultiInstanceRun.allEnded`) exactly when every member of its list view
completed or was terminated. -/
theorem Coherent.full {run : MultiInstanceRun} (coherent : Coherent run) :
    run.allEnded = true ↔ ∀ slot ∈ run.instances, ∃ how : InstanceEnd, slot = how.slot := by
  rw [allEnded_iff, coherent.counted, coherent.ended, ← instances_length, counts_all]

/-- No more instances began than there are. -/
theorem Coherent.begun_le {run : MultiInstanceRun} (coherent : Coherent run) : run.begun ≤ run.iterations.size := by
  rw [← coherent.begun, coherent.counted, coherent.ended, ← instances_length]
  exact counts_le run.instances

/-- A coherent run has a running instance exactly when fewer ended than began. -/
theorem Coherent.idle {run : MultiInstanceRun} (coherent : Coherent run) :
    run.begun = run.completed + run.terminated ↔ ∀ scope, Iteration.active scope ∉ run.instances := by
  rw [← coherent.begun]
  constructor
  · intro none scope member
    have empty : (run.instances.filter Iteration.isRunning).length = 0 := by omega
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at empty
    exact empty _ member (by rfl)
  · intro idle
    have empty : run.instances.filter Iteration.isRunning = [] := List.filter_eq_nil_iff.mpr fun slot member => by
      cases slot with
      | active scope => exact absurd member (idle scope)
      | waiting => simp only [Iteration.isRunning, Bool.false_eq_true, not_false_eq_true]
      | completed _ => simp only [Iteration.isRunning, Bool.false_eq_true, not_false_eq_true]
      | terminated => simp only [Iteration.isRunning, Bool.false_eq_true, not_false_eq_true]
    rw [empty]; rfl

/-- A coherent run began an instance that did not complete (`MultiInstanceRecord.cancelsInstances`) exactly when one is
still running or was terminated: so a loop one of whose instances was terminated is not compensated (BPMN 2.0.2
§13.3.7). -/
theorem Coherent.cancelsInstances_iff {record : MultiInstanceRecord} {occurrence : OccurrenceId}
    (coherent : Coherent (record.asRun occurrence)) :
    record.cancelsInstances = true ↔ (∃ scope, Iteration.active scope ∈ (record.asRun occurrence).instances) ∨
      Iteration.terminated ∈ (record.asRun occurrence).instances := by
  have idle := coherent.idle
  have ended := coherent.ended
  have begun := coherent.begun
  rw [show (record.asRun occurrence).begun = record.begun by rw [run_eq],
    show (record.asRun occurrence).completed = record.completed by rw [run_eq]] at idle begun
  rw [bne_iff_ne, Ne]
  have none : (record.asRun occurrence).terminated = 0 ↔ Iteration.terminated ∉ (record.asRun occurrence).instances := by
    rw [ended, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    constructor
    · exact fun quiet member => quiet _ member rfl
    · intro absent slot member
      cases slot with
      | terminated => exact absurd member absent
      | waiting => simp only [Iteration.isTerminated, Bool.false_eq_true, not_false_eq_true]
      | active _ => simp only [Iteration.isTerminated, Bool.false_eq_true, not_false_eq_true]
      | completed _ => simp only [Iteration.isTerminated, Bool.false_eq_true, not_false_eq_true]
  rw [← Classical.not_forall_not, ← idle, ← Classical.not_not (a := Iteration.terminated ∈ _), ← none]
  omega

/-- The instances of a body just entered, every one waiting. -/
theorem waitingFor_eq (count : Nat) : Iteration.waitingFor count = Iteration.slotsOf (List.replicate count .waiting) :=
  Std.ExtTreeMap.ext_getElem? fun i => by
    rw [slotsOf_getElem?, waitingFor_def]
    have get : ∀ n, ((List.range n).foldl (fun iterations index => iterations.insert index Iteration.waiting)
        (∅ : TreeMap Nat Iteration compare))[i]? = if i < n then some .waiting else none := by
      intro n
      induction n with
      | zero => simp only [List.range_zero, List.foldl_nil, Std.ExtTreeMap.not_mem_empty, not_false_eq_true,
          getElem?_neg, Nat.not_lt_zero, ↓reduceIte]
      | succ n ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Std.ExtTreeMap.getElem?_insert, ih]
        by_cases same : n = i
        · subst same; simp only [Std.compare_self, ↓reduceIte, Nat.lt_add_one]
        · rw [ite_eq_right fun eq => same (Std.LawfulEqCmp.eq_of_compare eq)]
          by_cases lower : i < n
          · simp only [lower, ↓reduceIte, Nat.lt_succ_of_lt lower]
          · simp only [lower, ↓reduceIte, show ¬i < n + 1 by omega]
    rw [get]
    by_cases inside : i < count
    · simp only [inside, ↓reduceIte, List.length_replicate, getElem?_pos, List.getElem_replicate]
    · simp only [inside, ↓reduceIte, List.length_replicate, not_false_eq_true, getElem?_neg]

/-- A body just entered, every instance waiting, none begun, no writes kept, is coherent. -/
theorem waitingFor_coherent (run : MultiInstanceRun) (count : Nat) (idle : run.awaiting = ∅) :
    Coherent { run with iterations := Iteration.waitingFor count, begun := 0, completed := 0, terminated := 0, active := ∅ } := by
  rw [waitingFor_eq]
  have size := slotsOf_size (List.replicate count Iteration.waiting)
  rw [List.length_replicate] at size
  refine ⟨fun i => ?_, fun index => ?_, fun scope index => ?_, ActiveCompact.empty, ?_, ?_, ?_,
    fun _ _ listed => by simp at listed, fun _ kept => by rw [idle] at kept; simp at kept⟩ <;> dsimp only at *
  · rw [size, ← Std.ExtTreeMap.isSome_getElem?_iff_mem, slotsOf_getElem?]
    simp only [List.getElem?_replicate, Option.isSome_ite]
  · rw [size, slotsOf_getElem?, List.getElem?_replicate]
    simp only [ite_eq_left_iff, Nat.not_lt, reduceCtorEq, imp_false, Nat.not_le, Nat.zero_le, true_and]
  · rw [slotsOf_getElem?, List.getElem?_replicate]
    simp only [Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq, and_false, Std.ExtTreeMap.getD_empty,
        Std.ExtTreeMap.not_mem_empty]
  · rw [instances_mk_slotsOf]
    simp only [Iteration.isFilled, Bool.false_eq_true, not_false_eq_true, List.filter_replicate_of_neg, List.length_nil]
  · rw [instances_mk_slotsOf]
    simp only [Iteration.isTerminated, Bool.false_eq_true, not_false_eq_true, List.filter_replicate_of_neg, List.length_nil]
  · rw [instances_mk_slotsOf]
    simp only [Iteration.isRunning, Bool.false_eq_true, not_false_eq_true, List.filter_replicate_of_neg,
        List.length_nil, Nat.add_zero]

/-- A body just entered, its instances `instances` all waiting, none begun, no writes kept, is coherent. -/
theorem waiting_coherent {run : MultiInstanceRun} {instances : List Iteration}
    (waiting : ∀ slot ∈ instances, slot = .waiting) (keyed : run.iterations = Iteration.slotsOf instances)
    (begun : run.begun = 0) (completed : run.completed = 0) (terminated : run.terminated = 0) (active : run.active = ∅) (idle : run.awaiting = ∅) :
    Coherent run := by
  cases run with
  | mk scope element occurrence members strings iterations b c t a results awaiting =>
    simp only at keyed begun completed terminated active idle
    subst keyed begun completed terminated active idle
    have coherent := waitingFor_coherent ⟨scope, element, occurrence, members, strings, ∅, 0, 0, 0, ∅, results, ∅⟩
      instances.length rfl
    rw [waitingFor_eq, ← List.eq_replicate_iff.mpr ⟨rfl, waiting⟩] at coherent
    exact ⟨coherent.dense, coherent.waiting, coherent.running, coherent.compact, coherent.counted, coherent.ended,
      coherent.begun, coherent.under, coherent.awaits⟩

/-- Setting the waiting instance `index` to `slot` adds `slot` to the instances that a predicate false of a waiting
one counts. -/
theorem count_set_waiting {instances : List Iteration} {index : Nat} (below : index < instances.length)
    (waits : instances[index] = .waiting) (p : Iteration → Bool) (quiet : p .waiting = false) (slot : Iteration) :
    ((instances.set index slot).filter p).length = (instances.filter p).length + (if p slot then 1 else 0) := by
  rw [← List.countP_eq_length_filter, List.countP_set below, List.countP_eq_length_filter, waits, quiet]
  cases p slot <;> simp

/-- Setting the running instance `index` to `slot` takes it from the running ones and adds `slot` where a predicate
counts it. -/
theorem count_set {instances : List Iteration} {index : Nat} (below : index < instances.length)
    (p : Iteration → Bool) (slot : Iteration) :
    ((instances.set index slot).filter p).length + (if p instances[index] then 1 else 0) =
      (instances.filter p).length + (if p slot then 1 else 0) := by
  rw [← List.countP_eq_length_filter, List.countP_set below, List.countP_eq_length_filter]
  have : (if p instances[index] then 1 else 0) ≤ (instances.filter p).length := by
    rw [← List.countP_eq_length_filter]
    split
    · exact List.countP_pos_iff.mpr ⟨_, List.getElem_mem below, by assumption⟩
    · exact Nat.zero_le _
  omega

/-- Beginning instance `index` sets that member of the list view. -/
theorem beginAt_instances {run : MultiInstanceRun} (coherent : Coherent run) {index : Nat}
    (below : index < run.iterations.size) (scope : ScopeOccurrenceId) :
    (run.beginAt index scope).instances = run.instances.set index (.active scope) :=
  (instances_congr (by rw [beginAt_def])).trans (instances_insert coherent.dense below (.active scope))

/-- Beginning the next instance in item order keeps a run coherent. -/
theorem beginAt_coherent {run : MultiInstanceRun} (coherent : Coherent run) {index : Nat}
    (first : run.begun = index) (below : index < run.iterations.size) (scope : ScopeOccurrenceId)
    (parent : scope.parent? = some run.scope) : Coherent (run.beginAt index scope) := by
  have mem : index ∈ run.iterations := (coherent.dense index).mpr below
  have waits : run.iterations[index]? = some .waiting := (coherent.waiting index).mpr ⟨by omega, below⟩
  have size : (run.iterations.insert index (.active scope)).size = run.iterations.size := by
    rw [Std.ExtTreeMap.size_insert, ite_eq_left (Std.ExtTreeMap.contains_iff_mem.mpr mem)]
  have inst := beginAt_instances coherent below scope
  have length : index < run.instances.length := by rw [instances_length]; exact below
  have at_ : run.instances[index] = .waiting := by
    have := coherent.getElem? index
    rw [waits] at this
    exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans this)
  rw [beginAt_def] at inst ⊢
  refine ⟨fun i => ?_, fun i => ?_, fun s i => ?_, coherent.compact.add scope index, ?_, ?_, ?_,
    fun s i listed => ?_, fun i kept => ?_⟩ <;> dsimp only at *
  rotate_left 6
  · rcases mem_activeAdd.mp listed with ⟨rfl, -⟩ | listed
    · exact parent
    · exact coherent.under s i listed
  · rw [Std.ExtTreeMap.getElem?_insert]
    split
    · exact ⟨scope, rfl⟩
    · exact coherent.awaits i kept
  · rw [Std.ExtTreeMap.mem_insert, size, ← coherent.dense i]
    constructor
    · rintro (same | member)
      · exact (Std.LawfulEqCmp.eq_of_compare same) ▸ mem
      · exact member
    · exact .inr
  · rw [Std.ExtTreeMap.getElem?_insert, size]
    by_cases same : index = i
    · subst same
      simp only [Std.ReflCmp.compare_self, ↓reduceIte, Option.some.injEq, reduceCtorEq, false_iff]
      omega
    · rw [ite_eq_right fun eq => same (Std.LawfulEqCmp.eq_of_compare eq), coherent.waiting i]
      omega
  · rw [Std.ExtTreeMap.getElem?_insert, mem_activeAdd]
    by_cases same : index = i
    · subst same
      have unlisted : index ∉ run.active.getD s ∅ := fun listed => by
        rw [← coherent.running, waits] at listed; cases listed
      simp only [Std.ReflCmp.compare_self, ↓reduceIte, Option.some.injEq, Iteration.active.injEq, and_true,
        unlisted, or_false]
    · rw [ite_eq_right fun eq => same (Std.LawfulEqCmp.eq_of_compare eq), coherent.running]
      exact ⟨.inr, fun | .inl ⟨_, eq⟩ => absurd eq.symm same | .inr listed => listed⟩
  · rw [inst, count_set_waiting length at_ _ (by rfl), coherent.counted]
    simp only [Iteration.isFilled, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  · rw [inst, count_set_waiting length at_ _ (by rfl), coherent.ended]
    simp only [Iteration.isTerminated, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  · rw [inst, count_set_waiting length at_ _ (by rfl)]
    have := coherent.begun
    simp only [Iteration.isRunning, ↓reduceIte]
    omega

/-- Ending instance `index` sets that member of the list view. -/
theorem endedBy_instances {run : MultiInstanceRun} (coherent : Coherent run) {index : Nat}
    (below : index < run.iterations.size) (how : InstanceEnd) :
    (endedBy run index how).instances = run.instances.set index how.slot := by
  have view : (endedBy run index how).instances =
      ({ run with iterations := run.iterations.insert index how.slot } : MultiInstanceRun).instances :=
    instances_congr (by rw [endedBy_def])
  rw [view]
  exact instances_insert coherent.dense below how.slot

/-- Ending a running instance keeps a run coherent. -/
theorem endedBy_coherent {run : MultiInstanceRun} (coherent : Coherent run) {scope : ScopeOccurrenceId} {index : Nat}
    (held : run.iterations[index]? = some (.active scope)) (how : InstanceEnd) : Coherent (endedBy run index how) := by
  have mem : index ∈ run.iterations := Std.ExtTreeMap.isSome_getElem?_iff_mem.mp (by simp only [held, Option.isSome_some])
  have below := (coherent.dense index).mp mem
  have size : (run.iterations.insert index how.slot).size = run.iterations.size := by
    rw [Std.ExtTreeMap.size_insert, ite_eq_left (Std.ExtTreeMap.contains_iff_mem.mpr mem)]
  have inst := endedBy_instances coherent below how
  have length : index < run.instances.length := by rw [instances_length]; exact below
  have at_ : run.instances[index] = .active scope := by
    have := coherent.getElem? index
    rw [held] at this
    exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans this)
  have filledCount := count_set length Iteration.isFilled how.slot
  have terminatedCount := count_set length Iteration.isTerminated how.slot
  have runningCount := count_set length Iteration.isRunning how.slot
  rw [at_] at filledCount terminatedCount runningCount
  rw [endedBy_def] at inst ⊢
  rw [held] at inst ⊢
  dsimp only at inst ⊢
  refine ⟨fun i => ?_, fun i => ?_, fun s i => ?_, coherent.compact.drop scope index, ?_, ?_, ?_,
    fun s i listed => coherent.under s i (mem_activeDrop.mp listed).2, fun i kept => ?_⟩ <;> dsimp only
  rotate_left 6
  · obtain ⟨apart, kept⟩ := Std.ExtTreeMap.mem_erase.mp kept
    rw [Std.ExtTreeMap.getElem?_insert, ite_eq_right fun eq => apart eq]
    exact coherent.awaits i kept
  · rw [Std.ExtTreeMap.mem_insert, size, ← coherent.dense i]
    constructor
    · rintro (same | member)
      · exact (Std.LawfulEqCmp.eq_of_compare same) ▸ mem
      · exact member
    · exact .inr
  · rw [Std.ExtTreeMap.getElem?_insert, size]
    by_cases same : index = i
    · subst same
      simp only [Std.ReflCmp.compare_self, ↓reduceIte, Option.some.injEq, how.slot_ne_waiting, false_iff]
      have notWaiting : ¬ (run.begun ≤ index ∧ index < run.iterations.size) :=
        fun inside => by have := (coherent.waiting index).mpr inside; rw [held] at this; cases this
      omega
    · rw [ite_eq_right fun eq => same (Std.LawfulEqCmp.eq_of_compare eq), coherent.waiting i]
  · rw [Std.ExtTreeMap.getElem?_insert, mem_activeDrop]
    by_cases same : index = i
    · subst same
      simp only [Std.ReflCmp.compare_self, ↓reduceIte, Option.some.injEq, how.slot_ne_active, false_iff]
      rintro ⟨apart, listed⟩
      rw [← coherent.running, held] at listed
      exact apart ⟨Iteration.active.inj (Option.some.inj listed), trivial⟩
    · rw [ite_eq_right fun eq => same (Std.LawfulEqCmp.eq_of_compare eq), coherent.running]
      exact ⟨fun listed => ⟨fun ⟨_, eq⟩ => same eq.symm, listed⟩, (·.2)⟩
  all_goals
    rw [inst]
    have := coherent.counted
    have := coherent.ended
    have := coherent.begun
    cases how <;>
      simp only [InstanceEnd.slot, Iteration.isFilled, Iteration.isTerminated, Iteration.isRunning, Bool.false_eq_true,
        ↓reduceIte] at filledCount terminatedCount runningCount ⊢ <;>
      omega

/-- Mapping a run's instances by a map that keeps a waiting instance waiting maps its list view. -/
theorem instances_map {run next : MultiInstanceRun} (g : Iteration → Iteration) (waiting : g .waiting = .waiting)
    (mapped : next.iterations = run.iterations.map fun _ => g) : next.instances = run.instances.map g := by
  apply List.ext_getElem?
  intro i
  simp only [instances_def, mapped, Std.ExtTreeMap.size_map, List.getElem?_map,
    Std.ExtTreeMap.getElem?_map]
  cases (List.range run.iterations.size)[i]? with
  | none => rfl
  | some k =>
    simp only [Option.map_some]
    cases run.iterations[k]? with
    | none => simp only [Option.map_none, Option.getD_none, waiting]
    | some slot => rfl

/-- Renaming the scope occurrences a run's instances run in, as the commit does (`State.renameSlots`), keeps it
coherent: what the renamed index names is a renamed running instance, whatever two scope occurrences the renaming
merges, no instance changes whether it waits, runs or how it ended, and the instances awaiting their `asyncAfter` job are
among those of the run. -/
theorem rename_coherent {run next : MultiInstanceRun} (coherent : Coherent run) (f : ScopeOccurrenceId → ScopeOccurrenceId)
    (g : Iteration → Iteration) (waiting : g .waiting = .waiting) (active : ∀ scope, g (.active scope) = .active (f scope))
    (ended : ∀ how : InstanceEnd, g how.slot = how.slot)
    (mapped : next.iterations = run.iterations.map fun _ => g) (begun : next.begun = run.begun)
    (count : next.completed = run.completed) (lost : next.terminated = run.terminated)
    (rekeyed : next.active = activeRenamed f run.active)
    (under : ∀ s i, i ∈ run.active.getD s ∅ → (f s).parent? = some next.scope)
    (awaiting : ∀ i, i ∈ next.awaiting → i ∈ run.awaiting) :
    Coherent next := by
  have size : next.iterations.size = run.iterations.size := by rw [mapped]; exact Std.ExtTreeMap.size_map
  have get : ∀ i, next.iterations[i]? = run.iterations[i]?.map g := fun i => by
    rw [mapped]; exact Std.ExtTreeMap.getElem?_map
  have view := instances_map g waiting mapped
  have kept : ∀ (p : Iteration → Bool), (∀ slot, p (g slot) = p slot) →
      ((run.instances.map g).filter p).length = (run.instances.filter p).length := by
    intro p same
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter, List.countP_map]
    congr 1
    funext slot
    exact same slot
  have keptOutput : ∀ output, g (.completed output) = .completed output := fun output => ended (.completed output)
  have lostSlot : g .terminated = .terminated := ended .terminated
  have filledKept : ∀ slot, Iteration.isFilled (g slot) = Iteration.isFilled slot := fun slot => by
    cases slot <;> simp [waiting, active, keptOutput, lostSlot, Iteration.isFilled]
  have terminatedKept : ∀ slot, Iteration.isTerminated (g slot) = Iteration.isTerminated slot := fun slot => by
    cases slot <;> simp [waiting, active, keptOutput, lostSlot, Iteration.isTerminated]
  have runningKept : ∀ slot, Iteration.isRunning (g slot) = Iteration.isRunning slot := fun slot => by
    cases slot <;> simp [waiting, active, keptOutput, lostSlot, Iteration.isRunning]
  refine ⟨fun i => ?_, fun i => ?_, fun s i => ?_, rekeyed ▸ coherent.compact.renamed f, ?_, ?_, ?_,
    fun s i listed => ?_, fun i writes => ?_⟩
  rotate_left 6
  · rw [rekeyed, mem_activeRenamed] at listed
    obtain ⟨old, rfl, listed⟩ := listed
    exact under old i listed
  · obtain ⟨scope, held⟩ := coherent.awaits i (awaiting i writes)
    exact ⟨f scope, by rw [get, held, Option.map_some, active]⟩
  · rw [← Std.ExtTreeMap.isSome_getElem?_iff_mem, get, size, Option.isSome_map, Std.ExtTreeMap.isSome_getElem?_iff_mem]
    exact coherent.dense i
  · rw [get, size, begun, ← coherent.waiting i]
    cases run.iterations[i]? with
    | none => simp only [Option.map_none, reduceCtorEq]
    | some slot => cases slot <;> simp [waiting, active, keptOutput, lostSlot]
  · rw [rekeyed, mem_activeRenamed, get]
    constructor
    · intro found
      cases was : run.iterations[i]? with
      | none => rw [was] at found; cases found
      | some slot =>
        rw [was] at found
        cases slot with
        | active old =>
          rw [Option.map_some, active, Option.some.injEq, Iteration.active.injEq] at found
          exact ⟨old, found, (coherent.running old i).mp was⟩
        | waiting => rw [Option.map_some, waiting] at found; cases found
        | completed output => rw [Option.map_some, keptOutput] at found; cases found
        | terminated => rw [Option.map_some, lostSlot] at found; cases found
    · rintro ⟨old, rfl, listed⟩
      rw [(coherent.running old i).mpr listed, Option.map_some, active]
  · rw [view, kept _ filledKept, count]
    exact coherent.counted
  · rw [view, kept _ terminatedKept, lost]
    exact coherent.ended
  · rw [view, kept _ runningKept, count, lost, begun]
    exact coherent.begun

/-- Whether some instance of a coherent run runs in `scope`, read off the running-scope index (`Step.scopeRole`), is
whether one of its list view does, the list reader the index replaced. -/
theorem Coherent.contains_eq {run : MultiInstanceRun} (coherent : Coherent run) (scope : ScopeOccurrenceId) :
    run.active.contains scope = run.instances.any (·.runningIn? == some scope) := by
  apply Bool.eq_iff_iff.mpr
  rw [Std.ExtTreeMap.contains_iff_mem, List.any_eq_true]
  constructor
  · intro member
    obtain ⟨index, listed⟩ := coherent.compact scope member
    refine ⟨.active scope, List.mem_iff_getElem?.mpr ⟨index, ?_⟩, beq_iff_eq.mpr (runningIn?_active scope)⟩
    rw [coherent.getElem?]
    exact (coherent.running scope index).mpr listed
  · rintro ⟨slot, inside, holds⟩
    obtain rfl := runningIn?_eq.mp (beq_iff_eq.mp holds)
    obtain ⟨index, at_⟩ := List.mem_iff_getElem?.mp inside
    rw [coherent.getElem?] at at_
    exact mem_of_mem_activeGetD ((coherent.running _ index).mp at_)

/-- The item a coherent run's running-scope index reads for `scope` (`MultiInstanceRun.activeIndex`, which
`MultiInstance.instanceCompleted` completes) is the first instance of its list view running there, the list reader the
index replaced. -/
theorem Coherent.activeIndex_eq {run : MultiInstanceRun} (coherent : Coherent run) (scope : ScopeOccurrenceId) :
    run.activeIndex scope = run.instances.findIdx? (·.runningIn? == some scope) := by
  have holds : ∀ slot : Iteration, (slot.runningIn? == some scope) = true ↔ slot = .active scope := fun slot => by
    rw [beq_iff_eq, runningIn?_eq]
  rw [activeIndex_def]
  cases least : (run.active.getD scope ∅).minKey? with
  | none =>
    refine (List.findIdx?_eq_none_iff.mpr fun slot inside => Bool.eq_false_iff.mpr fun matched => ?_).symm
    obtain rfl := (holds slot).mp matched
    obtain ⟨index, at_⟩ := List.mem_iff_getElem?.mp inside
    rw [coherent.getElem?] at at_
    have listed := (coherent.running scope index).mp at_
    rw [Std.ExtTreeMap.minKey?_eq_none_iff.mp least] at listed
    exact Std.ExtTreeMap.not_mem_empty listed
  | some first =>
    obtain ⟨listed, below⟩ := Std.ExtTreeMap.minKey?_eq_some_iff_mem_and_forall.mp least
    have at_ : run.instances[first]? = some (.active scope) := by
      rw [coherent.getElem?]; exact (coherent.running scope first).mpr listed
    obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp at_
    refine (List.findIdx?_eq_some_iff_getElem.mpr ⟨inside, (holds _).mpr eq, fun j earlier matched => ?_⟩).symm
    have other : run.iterations[j]? = some (.active scope) := by
      rw [← coherent.getElem?, List.getElem?_eq_getElem (by omega)]; exact congrArg some ((holds _).mp matched)
    have := Nat.isLE_compare.mp (below j ((coherent.running scope j).mp other))
    omega

/-- **Reading the run of a scope's parent by its owner is the pass over every run** (`Step.scopeRole`), for coherent
runs (`Coherent.under`: an instance's scope occurrence is a child of its body's) each keyed by the occurrence that owns
its body's scope occurrence (`BodiesOwned`). -/
theorem instanceRunning_eq {owner : ScopeOccurrenceId → Option OccurrenceId} {runs : MultiInstanceMap}
    (coherent : ∀ run ∈ multiInstanceList runs, Coherent run) (owned : BodiesOwned owner runs)
    (scope : ScopeOccurrenceId) :
    instanceRunning owner runs scope = (multiInstanceList runs).any (·.active.contains scope) := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  rw [instanceRunning_def]
  constructor
  · intro running
    split at running
    · cases running
    · rename_i key _
      cases found : runs[key]? with
      | none => rw [found] at running; cases running
      | some v =>
        rw [found] at running
        refine ⟨v.asRun key, mem_multiInstanceList.mpr (by simp [found]), ?_⟩
        simpa using running
  · rintro ⟨run, member, holds⟩
    have formed := coherent run member
    obtain ⟨item, listed⟩ := formed.compact scope (Std.ExtTreeMap.contains_iff_mem.mp holds)
    have parent := formed.under scope item listed
    have found := mem_multiInstanceList.mp member
    have up : owner run.scope = some run.occurrence := by
      have := owned _ _ found; rwa [record_scope] at this
    rw [parent, Option.bind_some, up]
    have same : run.asRecord.active = run.active := by
      conv => rhs; rw [← run_record run]
      rw [asRun_active]
    simp only [found, Option.any_some]
    simpa [same] using holds

end Kernel.Laws.State
