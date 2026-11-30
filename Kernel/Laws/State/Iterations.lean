module

public import Kernel.Laws.State.Keyed
public import Kernel.Laws.State.Slots

/-! # Laws of the kernel state: a Multi-Instance run's instances and their indexes

A run keeps one instance per item keyed by the item's index (`MultiInstanceRun.iterations`) with three indexes over
them (DC21): how many began (`begun`), how many completed (`completed`) and the item each running instance's scope
occurrence holds (`active`). `Coherent` says they agree with the instances: the items run from `0` below the map's size,
the waiting ones are those from the begun count on, since instances begin in item order and never wait again, the
completed count counts the completed ones, and with the running ones it makes the begun count, and what `active` names
is a running instance in that scope occurrence. That last clause is one-way: the commit renames scope occurrences
(`State.renameState`) and keeps only standing ones apart (`Laws.Step.rename_inj`), so `Coherent` asks nothing that two
running instances renamed alike would break, and the readers count running instances off `begun` and `completed`, not
off `active`'s size. Over a coherent run the list view `MultiInstanceRun.instances`, which the Multi-Instance laws
read, is the map read in item order (`instances_getElem?`, `iterations_slotsOf`), and the owner primitives
`MultiInstanceRun.beginAt` and `MultiInstanceRun.fill` set one member of it (`beginAt_instances`, `fill_instances`) and keep
the run coherent (`beginAt_coherent`, `fill_coherent`), as does renaming its scope occurrences (`rename_coherent`).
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

/-- Whether an instance runs. -/
def Iteration.isRunning : Iteration → Bool
  | .active _ => true
  | .waiting => false
  | .completed _ => false

end Kernel

namespace Kernel.Laws.State

open Kernel

/-- A run's indexes agree with its instances. -/
structure Coherent (run : MultiInstanceRun) : Prop where
  /-- The items run from `0` below the map's size. -/
  dense : ∀ i, i ∈ run.iterations ↔ i < run.iterations.size
  /-- The waiting instances are those from the begun count on. -/
  waiting : ∀ index, run.iterations[index]? = some .waiting ↔ run.begun ≤ index ∧ index < run.iterations.size
  /-- What the running-scope index names runs in that scope occurrence. -/
  named : ∀ scope index, run.active[scope]? = some index → run.iterations[index]? = some (Iteration.active scope)
  /-- The completed count counts the completed instances. -/
  counted : run.completed = (run.instances.filter Iteration.isFilled).length
  /-- The completed and the running instances are the begun ones. -/
  begun : run.completed + (run.instances.filter Iteration.isRunning).length = run.begun

/-- The first `n` instances of `instances`, keyed by item, read back by item. -/
theorem slotsOf_prefix (instances : List Iteration) (n : Nat) :
    ((List.range n).foldl (fun slots index => slots.insert index (instances[index]?.getD .waiting))
        (∅ : TreeMap Nat Iteration compare)).size = n ∧
      ∀ i, ((List.range n).foldl (fun slots index => slots.insert index (instances[index]?.getD .waiting))
        (∅ : TreeMap Nat Iteration compare))[i]? = if i < n then some (instances[i]?.getD .waiting) else none := by
  induction n with
  | zero => exact ⟨by simp [Std.ExtTreeMap.size_empty], fun i => by simp⟩
  | succ n ih =>
    obtain ⟨size, get⟩ := ih
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have fresh : ¬ (List.foldl (fun slots index => slots.insert index (instances[index]?.getD .waiting))
        (∅ : TreeMap Nat Iteration compare) (List.range n)).contains n := by
      rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, get n]; simp
    refine ⟨by rw [Std.ExtTreeMap.size_insert, ite_eq_right fresh, size], fun i => ?_⟩
    rw [Std.ExtTreeMap.getElem?_insert, get i]
    by_cases same : n = i
    · subst same; simp
    · have apart : compare n i ≠ .eq := fun eq => same (Std.LawfulEqCmp.eq_of_compare eq)
      rw [ite_eq_right apart]
      by_cases lower : i < n
      · simp [lower, Nat.lt_succ_of_lt lower]
      · simp [lower, show ¬ i < n + 1 by omega]

/-- The instances keyed by item read back by item. -/
theorem slotsOf_getElem? (instances : List Iteration) (i : Nat) :
    (Iteration.slotsOf instances)[i]? = instances[i]? := by
  rw [Iteration.slotsOf, (slotsOf_prefix instances instances.length).2 i]
  by_cases inside : i < instances.length
  · simp [inside]
  · simp [inside]

theorem slotsOf_size (instances : List Iteration) : (Iteration.slotsOf instances).size = instances.length :=
  (slotsOf_prefix instances instances.length).1

/-- A run holding the instances keyed from `instances` lists them. -/
theorem instances_slotsOf (run : MultiInstanceRun) (instances : List Iteration) :
    ({ run with iterations := Iteration.slotsOf instances } : MultiInstanceRun).instances = instances := by
  apply List.ext_getElem?
  intro i
  simp only [MultiInstanceRun.instances, slotsOf_size, List.getElem?_map]
  by_cases inside : i < instances.length
  · simp [List.getElem?_range inside, slotsOf_getElem?, List.getElem?_eq_getElem inside]
  · rw [List.getElem?_eq_none (by simp only [List.length_range]; omega), List.getElem?_eq_none (by omega)]; rfl

/-- A run literal holding the instances keyed from `instances` lists them. -/
@[simp] theorem instances_mk_slotsOf {scope : ScopeOccurrenceId} {element : ElementId} {occurrence : OccurrenceId}
    {members : Array Value} {strings : Bool} {begun completed : Nat} {active : TreeMap ScopeOccurrenceId Nat compare}
    {results : List String} {instances : List Iteration} :
    (MultiInstanceRun.mk scope element occurrence members strings (Iteration.slotsOf instances) begun completed
      active results).instances = instances :=
  instances_slotsOf ⟨scope, element, occurrence, members, strings, ∅, begun, completed, active, results⟩ instances

theorem instances_length (run : MultiInstanceRun) : run.instances.length = run.iterations.size := by
  simp [MultiInstanceRun.instances]

/-- Over items from `0` below the map's size, the list view reads the map. -/
theorem instances_getElem? {run : MultiInstanceRun} (dense : ∀ i, i ∈ run.iterations ↔ i < run.iterations.size)
    (i : Nat) : run.instances[i]? = run.iterations[i]? := by
  simp only [MultiInstanceRun.instances, List.getElem?_map]
  by_cases below : i < run.iterations.size
  · obtain ⟨x, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.isSome_getElem?_iff_mem.mpr ((dense i).mpr below))
    simp [below, found]
  · have absent : run.iterations[i]? = none := Std.ExtTreeMap.getElem?_eq_none fun member => below ((dense i).mp member)
    simp [below, absent]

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
  simp only [MultiInstanceRun.instances, kept, List.getElem?_set, List.length_map, List.length_range,
    List.getElem?_map]
  by_cases same : index = i
  · subst same; simp [below]
  · simp only [Std.ExtTreeMap.getElem?_insert]
    by_cases inside : i < run.iterations.size
    · simp [List.getElem?_range inside, same]
    · rw [List.getElem?_eq_none (by simp only [List.length_range]; omega)]; simp [same]

theorem instances_insert {run : MultiInstanceRun} (dense : ∀ i, i ∈ run.iterations ↔ i < run.iterations.size)
    {index : Nat} (below : index < run.iterations.size) (slot : Iteration) :
    ({ run with iterations := run.iterations.insert index slot } : MultiInstanceRun).instances =
      run.instances.set index slot :=
  instances_insert_of ((dense index).mpr below) below slot

/-- A member of the list view other than a waiting one is held by the map. -/
theorem held_of_instances {run : MultiInstanceRun} {index : Nat} {slot : Iteration}
    (found : run.instances[index]? = some slot) (real : slot ≠ .waiting) :
    index ∈ run.iterations ∧ index < run.iterations.size := by
  simp only [MultiInstanceRun.instances, List.getElem?_map] at found
  by_cases below : index < run.iterations.size
  · rw [List.getElem?_range below] at found
    refine ⟨Std.ExtTreeMap.isSome_getElem?_iff_mem.mp ?_, below⟩
    cases held : run.iterations[index]? with
    | none => simp [held] at found; exact absurd found.symm real
    | some _ => rfl
  · rw [List.getElem?_eq_none (by simp only [List.length_range]; omega)] at found
    cases found

/-- Completing a running instance of the list view sets that member of it. -/
theorem fill_instances_of {run : MultiInstanceRun} {index : Nat} {scope : ScopeOccurrenceId}
    (found : run.instances[index]? = some (.active scope)) (output : Option Value) :
    (run.fill index output).instances = run.instances.set index (.completed output) := by
  obtain ⟨mem, below⟩ := held_of_instances found (by simp)
  have view : (run.fill index output).instances =
      ({ run with iterations := run.iterations.insert index (.completed output) } : MultiInstanceRun).instances := rfl
  rw [view]
  exact instances_insert_of mem below (.completed output)

/-- A coherent run's list view at `index`, read off the map. -/
theorem Coherent.getElem? {run : MultiInstanceRun} (coherent : Coherent run) (i : Nat) :
    run.instances[i]? = run.iterations[i]? :=
  instances_getElem? coherent.dense i

/-- What the running-scope index of a coherent run names is a running member of its list view. -/
theorem Coherent.slot_of {run : MultiInstanceRun} (coherent : Coherent run) {index : Nat} {scope : ScopeOccurrenceId}
    (named : run.active[scope]? = some index) : run.instances[index]? = some (.active scope) := by
  rw [coherent.getElem?]; exact coherent.named scope index named

/-- A coherent run's completed count is its size exactly when every member of its list view completed. -/
theorem Coherent.full {run : MultiInstanceRun} (coherent : Coherent run) :
    run.completed = run.iterations.size ↔ ∀ slot ∈ run.instances, ∃ output, slot = .completed output := by
  rw [coherent.counted, ← instances_length]
  constructor
  · intro all slot member
    have := List.filter_eq_self.mp (List.filter_sublist.eq_of_length all) slot member
    cases slot <;> simp_all [Iteration.isFilled]
  · intro each
    rw [List.filter_eq_self.mpr fun slot member => by obtain ⟨_, rfl⟩ := each slot member; rfl]

/-- No more instances completed or run than there are. -/
theorem filled_running_le (instances : List Iteration) :
    (instances.filter Iteration.isFilled).length + (instances.filter Iteration.isRunning).length ≤ instances.length := by
  induction instances with
  | nil => simp
  | cons slot rest ih => cases slot <;> simp [List.filter_cons, Iteration.isFilled, Iteration.isRunning] <;> omega

/-- No more instances began than there are. -/
theorem Coherent.begun_le {run : MultiInstanceRun} (coherent : Coherent run) : run.begun ≤ run.iterations.size := by
  rw [← coherent.begun, coherent.counted, ← instances_length]
  exact filled_running_le run.instances

/-- A coherent run has a running instance exactly when fewer completed than began. -/
theorem Coherent.idle {run : MultiInstanceRun} (coherent : Coherent run) :
    run.begun = run.completed ↔ ∀ scope, Iteration.active scope ∉ run.instances := by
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
      | waiting => simp [Iteration.isRunning]
      | completed _ => simp [Iteration.isRunning]
    rw [empty]; rfl

/-- The instances of a body just entered, every one waiting. -/
theorem waitingFor_eq (count : Nat) : Iteration.waitingFor count = Iteration.slotsOf (List.replicate count .waiting) :=
  Std.ExtTreeMap.ext_getElem? fun i => by
    rw [slotsOf_getElem?, Iteration.waitingFor]
    have get : ∀ n, ((List.range n).foldl (fun iterations index => iterations.insert index Iteration.waiting)
        (∅ : TreeMap Nat Iteration compare))[i]? = if i < n then some .waiting else none := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Std.ExtTreeMap.getElem?_insert, ih]
        by_cases same : n = i
        · subst same; simp
        · rw [ite_eq_right fun eq => same (Std.LawfulEqCmp.eq_of_compare eq)]
          by_cases lower : i < n
          · simp [lower, Nat.lt_succ_of_lt lower]
          · simp [lower, show ¬ i < n + 1 by omega]
    rw [get]
    by_cases inside : i < count
    · simp [inside]
    · simp [inside]

/-- A body just entered, every instance waiting, none begun, is coherent. -/
theorem waitingFor_coherent (run : MultiInstanceRun) (count : Nat) :
    Coherent { run with iterations := Iteration.waitingFor count, begun := 0, completed := 0, active := ∅ } := by
  rw [waitingFor_eq]
  have size := slotsOf_size (List.replicate count Iteration.waiting)
  rw [List.length_replicate] at size
  refine ⟨fun i => ?_, fun index => ?_, fun scope index named => ?_, ?_, ?_⟩ <;> dsimp only at *
  · rw [size, ← Std.ExtTreeMap.isSome_getElem?_iff_mem, slotsOf_getElem?]
    simp [List.getElem?_replicate]
  · rw [size, slotsOf_getElem?, List.getElem?_replicate]
    simp
  · simp at named
  · rw [instances_mk_slotsOf]
    simp [Iteration.isFilled]
  · rw [instances_mk_slotsOf]
    simp [Iteration.isRunning]

/-- A body just entered, its instances `instances` all waiting, none begun, is coherent. -/
theorem waiting_coherent {run : MultiInstanceRun} {instances : List Iteration}
    (waiting : ∀ slot ∈ instances, slot = .waiting) (keyed : run.iterations = Iteration.slotsOf instances)
    (begun : run.begun = 0) (completed : run.completed = 0) (active : run.active = ∅) : Coherent run := by
  cases run with
  | mk scope element occurrence members strings iterations b c a results =>
    simp only at keyed begun completed active
    subst keyed begun completed active
    have coherent := waitingFor_coherent ⟨scope, element, occurrence, members, strings, ∅, 0, 0, ∅, results⟩
      instances.length
    rw [waitingFor_eq, ← List.eq_replicate_iff.mpr ⟨rfl, waiting⟩] at coherent
    exact ⟨coherent.dense, coherent.waiting, coherent.named, coherent.counted, coherent.begun⟩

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
  instances_insert coherent.dense below (.active scope)

/-- Beginning the next instance in item order keeps a run coherent. -/
theorem beginAt_coherent {run : MultiInstanceRun} (coherent : Coherent run) {index : Nat}
    (first : run.begun = index) (below : index < run.iterations.size) (scope : ScopeOccurrenceId) :
    Coherent (run.beginAt index scope) := by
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
  unfold MultiInstanceRun.beginAt at inst ⊢
  refine ⟨fun i => ?_, fun i => ?_, fun s i named => ?_, ?_, ?_⟩ <;> dsimp only at *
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
  · rw [Std.ExtTreeMap.getElem?_insert] at named ⊢
    split at named
    · rename_i same
      obtain rfl := Std.LawfulEqCmp.eq_of_compare same
      obtain rfl := Option.some.inj named
      simp
    · have old := coherent.named s i named
      have apart : index ≠ i := fun same => by subst same; rw [waits] at old; cases old
      rw [ite_eq_right fun eq => apart (Std.LawfulEqCmp.eq_of_compare eq)]
      exact old
  · rw [inst, count_set_waiting length at_ _ (by rfl), coherent.counted]
    simp [Iteration.isFilled]
  · rw [inst, count_set_waiting length at_ _ (by rfl), coherent.counted, ← coherent.counted]
    have := coherent.begun
    simp only [Iteration.isRunning, ↓reduceIte]
    omega

/-- Completing instance `index` sets that member of the list view. -/
theorem fill_instances {run : MultiInstanceRun} (coherent : Coherent run) {index : Nat}
    (below : index < run.iterations.size) (output : Option Value) :
    (run.fill index output).instances = run.instances.set index (.completed output) := by
  have view : (run.fill index output).instances =
      ({ run with iterations := run.iterations.insert index (.completed output) } : MultiInstanceRun).instances := rfl
  rw [view]
  exact instances_insert coherent.dense below (.completed output)

/-- Completing a running instance keeps a run coherent. -/
theorem fill_coherent {run : MultiInstanceRun} (coherent : Coherent run) {scope : ScopeOccurrenceId} {index : Nat}
    (held : run.iterations[index]? = some (.active scope)) (output : Option Value) : Coherent (run.fill index output) := by
  have mem : index ∈ run.iterations := Std.ExtTreeMap.isSome_getElem?_iff_mem.mp (by simp [held])
  have below := (coherent.dense index).mp mem
  have size : (run.iterations.insert index (.completed output)).size = run.iterations.size := by
    rw [Std.ExtTreeMap.size_insert, ite_eq_left (Std.ExtTreeMap.contains_iff_mem.mpr mem)]
  have inst := fill_instances coherent below output
  have length : index < run.instances.length := by rw [instances_length]; exact below
  have at_ : run.instances[index] = .active scope := by
    have := coherent.getElem? index
    rw [held] at this
    exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans this)
  have filledCount := count_set length Iteration.isFilled (.completed output)
  have runningCount := count_set length Iteration.isRunning (.completed output)
  rw [at_] at filledCount runningCount
  unfold MultiInstanceRun.fill at inst ⊢
  rw [held] at inst ⊢
  dsimp only at inst ⊢
  refine ⟨fun i => ?_, fun i => ?_, fun s i named => ?_, ?_, ?_⟩ <;> dsimp only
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
      have notWaiting : ¬ (run.begun ≤ index ∧ index < run.iterations.size) :=
        fun inside => by have := (coherent.waiting index).mpr inside; rw [held] at this; cases this
      omega
    · rw [ite_eq_right fun eq => same (Std.LawfulEqCmp.eq_of_compare eq), coherent.waiting i]
  · rw [Std.ExtTreeMap.getElem?_erase] at named
    split at named
    · cases named
    · have old := coherent.named s i named
      rw [Std.ExtTreeMap.getElem?_insert]
      split
      · rename_i same
        obtain rfl := Std.LawfulEqCmp.eq_of_compare same
        rw [held] at old
        obtain rfl := Iteration.active.inj (Option.some.inj old)
        rename_i apart
        exact absurd Std.ReflCmp.compare_self apart
      · exact old
  · rw [inst]
    simp only [Iteration.isFilled, Bool.false_eq_true, ↓reduceIte] at filledCount
    have := coherent.counted
    omega
  · rw [inst]
    simp only [Iteration.isFilled, Iteration.isRunning, Bool.false_eq_true, ↓reduceIte] at filledCount runningCount
    have := coherent.counted
    have := coherent.begun
    omega

/-- Mapping a run's instances by a map that keeps a waiting instance waiting maps its list view. -/
theorem instances_map {run next : MultiInstanceRun} (g : Iteration → Iteration) (waiting : g .waiting = .waiting)
    (mapped : next.iterations = run.iterations.map fun _ => g) : next.instances = run.instances.map g := by
  apply List.ext_getElem?
  intro i
  simp only [MultiInstanceRun.instances, mapped, Std.ExtTreeMap.size_map, List.getElem?_map,
    Std.ExtTreeMap.getElem?_map]
  cases (List.range run.iterations.size)[i]? with
  | none => rfl
  | some k =>
    simp only [Option.map_some]
    cases run.iterations[k]? with
    | none => simp [waiting]
    | some slot => rfl

/-- Renaming the scope occurrences a run's instances run in, as the commit does (`State.renameSlots`), keeps it
coherent: what the renamed index names is a renamed running instance, whatever two scope occurrences the renaming
merges, and no instance changes whether it waits, runs or completed. -/
theorem rename_coherent {run next : MultiInstanceRun} (coherent : Coherent run) (f : ScopeOccurrenceId → ScopeOccurrenceId)
    (g : Iteration → Iteration) (waiting : g .waiting = .waiting) (active : ∀ scope, g (.active scope) = .active (f scope))
    (ended : ∀ output, g (.completed output) = .completed output)
    (mapped : next.iterations = run.iterations.map fun _ => g) (begun : next.begun = run.begun)
    (count : next.completed = run.completed)
    (rekeyed : next.active = run.active.foldl (fun renamed scope index => renamed.insert (f scope) index) ∅) :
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
  have filledKept : ∀ slot, Iteration.isFilled (g slot) = Iteration.isFilled slot := fun slot => by
    cases slot <;> simp [waiting, active, ended, Iteration.isFilled]
  have runningKept : ∀ slot, Iteration.isRunning (g slot) = Iteration.isRunning slot := fun slot => by
    cases slot <;> simp [waiting, active, ended, Iteration.isRunning]
  refine ⟨fun i => ?_, fun i => ?_, fun s i named => ?_, ?_, ?_⟩
  · rw [← Std.ExtTreeMap.isSome_getElem?_iff_mem, get, size, Option.isSome_map, Std.ExtTreeMap.isSome_getElem?_iff_mem]
    exact coherent.dense i
  · rw [get, size, begun, ← coherent.waiting i]
    cases run.iterations[i]? with
    | none => simp
    | some slot => cases slot <;> simp [waiting, active, ended]
  · rw [rekeyed] at named
    obtain ⟨k, v, found, same⟩ := Keyed.rekey_getElem? (g := fun index => index) named
    obtain ⟨renamed, rfl⟩ := same
    rw [get, coherent.named k v found, ← renamed]
    simp [active]
  · rw [view, kept _ filledKept, count]
    exact coherent.counted
  · rw [view, kept _ runningKept, count, begun]
    exact coherent.begun

end Kernel.Laws.State
