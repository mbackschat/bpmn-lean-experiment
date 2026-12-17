module

public import Kernel.Feature.MultiInstance.Opening
public import Kernel.Laws.State.Iterations
import all Kernel.Feature.MultiInstance.Opening

/-! # Laws of Multi-Instance Activities: the instances to begin

What `Kernel.Feature.MultiInstance.Opening` names, read from its body: the waiting slots in index order, all of them for
a parallel body (`opening_parallel`) and for a sequential one none while an instance runs (`opening_running`), else the
first (`opening_idle`), for a run whose indexes agree with its instances, as a coherent one's do (`Coherent.indexed`),
from the begun count on (`opening_range`). `Kernel.Laws.MultiInstance` re-exports these facts. Nothing executable imports
this module.
-/

@[expose] public section

namespace Kernel.Laws.MultiInstance

open Kernel
open Kernel.Laws.State (Coherent)

/-- The slots of `instances` whose index the waiting-slot list `MultiInstance.opening` picks from lists are the waiting
ones. -/
theorem waiting_mem {instances : List Iteration} {index : Nat} :
    index ∈ (instances.zipIdx.filterMap fun (slot, index) =>
      match slot with
      | .waiting => some index
      | .active _ => none
      | .completed _ => none
      | .terminated => none) ↔ instances[index]? = some .waiting := by
  constructor
  · intro member
    obtain ⟨⟨slot, at_⟩, inside, picked⟩ := List.mem_filterMap.mp member
    have found := List.mem_zipIdx_iff_getElem?.mp inside
    cases slot <;> simp at picked
    subst picked
    exact found
  · intro found
    exact List.mem_filterMap.mpr ⟨(.waiting, index), List.mem_zipIdx_iff_getElem?.mpr found, rfl⟩

/-- The waiting-slot list `MultiInstance.opening` picks from is in increasing index order. -/
theorem waiting_ordered (instances : List Iteration) :
    (instances.zipIdx.filterMap fun (slot, index) =>
      match slot with
      | .waiting => some index
      | .active _ => none
      | .completed _ => none
      | .terminated => none).Pairwise (· < ·) := by
  refine List.Pairwise.filterMap (R := fun a b : Iteration × Nat => a.2 < b.2) _ ?_ ?_
  · intro first second lower one picked two picked'
    obtain ⟨slot, at_⟩ := first
    obtain ⟨slot', at'⟩ := second
    cases slot <;> cases slot' <;> simp at picked picked'
    subst picked picked'
    exact lower
  · have := List.pairwise_map (R := (· < ·)) (f := Prod.snd) (l := instances.zipIdx) |>.mp
    apply this
    rw [List.zipIdx_map_snd]
    exact List.pairwise_lt_range'

/-- The first member of a list in increasing order is its member no smaller member precedes. -/
theorem take_one_ordered {l : List Nat} (ordered : l.Pairwise (· < ·)) {x : Nat} :
    x ∈ l.take 1 ↔ x ∈ l ∧ ∀ y < x, y ∉ l := by
  cases l with
  | nil => simp
  | cons first rest =>
    have later := (List.pairwise_cons.mp ordered).1
    rw [List.take_succ_cons, List.take_zero, List.mem_singleton]
    constructor
    · rintro rfl
      refine ⟨List.mem_cons_self .., fun y lower member => ?_⟩
      rcases List.mem_cons.mp member with rfl | inside
      · exact Nat.lt_irrefl _ lower
      · exact Nat.lt_asymm lower (later y inside)
    · rintro ⟨member, least⟩
      rcases List.mem_cons.mp member with same | inside
      · exact same
      · exact absurd (List.mem_cons_self ..) (least first (later x inside))

/-! ### Opening instances

`MultiInstance.opening` names the waiting slots in index order, all of them for a parallel body (`opening_parallel`)
and for a sequential one none while an instance runs (`opening_running`), else the first (`opening_idle`), for a run
whose indexes agree with its instances (`MultiInstanceRun.Indexed`). -/

/-- What `MultiInstance.opening` reads of a run's indexes, stated over its instances' list view: the waiting instances
are those from the begun count on, and an instance runs exactly when fewer ended than began. A coherent run has them
(`Laws.MultiInstance.Coherent.indexed`). -/
structure _root_.Kernel.MultiInstanceRun.Indexed (run : MultiInstanceRun) : Prop where
  waiting : ∀ index, run.instances[index]? = some .waiting ↔ run.begun ≤ index ∧ index < run.iterations.size
  running : run.completed + run.terminated < run.begun ↔ ∃ scope, Iteration.active scope ∈ run.instances

/-- The instances `MultiInstance.opening` names, in increasing index order. -/
theorem opening_ordered (mode : MultiInstanceMode) (run : MultiInstanceRun) :
    (Feature.MultiInstance.opening mode run).Pairwise (· < ·) := by
  unfold Feature.MultiInstance.opening
  cases mode with
  | parallel =>
    exact (List.pairwise_map (R := (· < ·))).mpr (List.pairwise_lt_range.imp fun lower => by omega)
  | sequential =>
    dsimp only
    split
    · exact List.Pairwise.nil
    · exact List.pairwise_singleton _ _

/-- `MultiInstance.opening` names each slot once. -/
theorem opening_nodup (mode : MultiInstanceMode) (run : MultiInstanceRun) :
    (Feature.MultiInstance.opening mode run).Nodup :=
  (opening_ordered mode run).imp Nat.ne_of_lt

/-- A parallel body opens every waiting slot. -/
theorem opening_parallel {run : MultiInstanceRun} (indexed : run.Indexed) {index : Nat} :
    index ∈ Feature.MultiInstance.opening .parallel run ↔ run.instances[index]? = some .waiting := by
  unfold Feature.MultiInstance.opening
  rw [indexed.waiting]
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨offset, lower, rfl⟩; omega
  · rintro ⟨from_, below⟩; exact ⟨index - run.begun, by omega, by omega⟩

/-- A sequential body opens no slot while an instance runs. -/
theorem opening_running {run : MultiInstanceRun} (indexed : run.Indexed)
    (running : ∃ scope, Iteration.active scope ∈ run.instances) :
    Feature.MultiInstance.opening .sequential run = [] := by
  unfold Feature.MultiInstance.opening
  dsimp only
  rw [ite_eq_left (by simp only [decide_eq_true_eq, Bool.or_eq_true]; exact .inl (indexed.running.mpr running))]

/-- A body that opens a slot runs in parallel or has no running instance. -/
theorem opening_quiet {mode : MultiInstanceMode} {run : MultiInstanceRun} (indexed : run.Indexed)
    (opened : Feature.MultiInstance.opening mode run ≠ []) :
    mode = .parallel ∨ ∀ scope, Iteration.active scope ∉ run.instances := by
  cases mode with
  | parallel => exact .inl rfl
  | sequential => exact .inr fun scope active => opened (opening_running indexed ⟨scope, active⟩)

/-- A sequential body with no running instance opens its first waiting slot. -/
theorem opening_idle {run : MultiInstanceRun} (indexed : run.Indexed)
    (idle : ∀ scope, Iteration.active scope ∉ run.instances) {index : Nat} :
    index ∈ Feature.MultiInstance.opening .sequential run ↔
      run.instances[index]? = some .waiting ∧ ∀ earlier < index, run.instances[earlier]? ≠ some .waiting := by
  have quiet : ¬ run.completed + run.terminated < run.begun := fun busy =>
    let ⟨scope, active⟩ := indexed.running.mp busy; idle scope active
  unfold Feature.MultiInstance.opening
  dsimp only
  constructor
  · intro named
    split at named
    · cases named
    · rename_i open_
      have same := List.mem_singleton.mp named
      simp at open_
      refine ⟨(indexed.waiting index).mpr ⟨by omega, by omega⟩, fun earlier lower found => ?_⟩
      have := ((indexed.waiting earlier).mp found).1
      omega
  · rintro ⟨found, least⟩
    obtain ⟨from_, below⟩ := (indexed.waiting index).mp found
    split
    · rename_i full; simp at full; omega
    · apply List.mem_singleton.mpr
      by_cases equal : index = run.begun
      · exact equal
      · exact absurd ((indexed.waiting run.begun).mpr ⟨by omega, by omega⟩) (least _ (by omega))

/-- The instances `MultiInstance.opening` names wait. -/
theorem opening_waiting {mode : MultiInstanceMode} {run : MultiInstanceRun} (indexed : run.Indexed) {index : Nat}
    (named : index ∈ Feature.MultiInstance.opening mode run) : run.instances[index]? = some .waiting := by
  cases mode with
  | parallel => exact (opening_parallel indexed).mp named
  | sequential =>
    have quiet : ∀ scope, Iteration.active scope ∉ run.instances := fun scope active =>
      by rw [opening_running indexed ⟨scope, active⟩] at named; cases named
    exact ((opening_idle indexed quiet).mp named).1

/-- A coherent run gives `MultiInstance.opening` what it reads. -/
theorem Coherent.indexed {run : MultiInstanceRun} (coherent : Coherent run) : run.Indexed where
  waiting index := by rw [coherent.getElem?]; exact coherent.waiting index
  running := by
    have counted := coherent.begun
    constructor
    · intro busy
      apply Classical.byContradiction
      intro none
      have := coherent.idle.mpr fun scope member => none ⟨scope, member⟩
      omega
    · rintro ⟨scope, member⟩
      have : run.begun ≠ run.completed + run.terminated := fun same => coherent.idle.mp same scope member
      omega

/-- `MultiInstance.opening` names a run of instances from the begun count on, within the instances. -/
theorem opening_range (mode : MultiInstanceMode) {run : MultiInstanceRun} (begun : run.begun ≤ run.iterations.size) :
    ∃ k, Feature.MultiInstance.opening mode run = List.range' run.begun k ∧ run.begun + k ≤ run.iterations.size := by
  unfold Feature.MultiInstance.opening
  cases mode with
  | parallel =>
    refine ⟨run.iterations.size - run.begun, ?_, by omega⟩
    dsimp only
    rw [List.range'_eq_map_range]
  | sequential =>
    dsimp only
    split
    · exact ⟨0, rfl, by omega⟩
    · rename_i open_
      simp at open_
      exact ⟨1, rfl, by omega⟩

end Kernel.Laws.MultiInstance
