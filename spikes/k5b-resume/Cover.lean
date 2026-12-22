module

public import Kernel.Proofs.MultiInstance.Registered
import all Kernel.Laws.MultiInstance

/-! Trial T1, second half: a scope occurrence without an owner belongs to a running loop. While a loop enters its
instances this is false, so it is a fact of the hook contract, proved per Multi-Instance hook, and not of the frame. -/

@[expose] public section
namespace K5bCover
open Kernel Kernel.Laws.State
open Kernel.Laws.MultiInstance (Shaped begunRun recorded leftWith LoopOf)
open Kernel.Proofs.MultiInstance (RunsFramed cleared_bodies)

variable {program : Program} {s t : State} {le : Issue → Issue → Bool}

/-- A scope occurrence below another without an owner is an active instance of a run. -/
def Covered (s : State) : Prop :=
  ∀ entry ∈ s.scopes, entry.occurrence = none → entry.parent.isSome = true →
    ∃ run ∈ s.slots.multiInstances, run.scope ∈ scopeIds s ∧ entry.parent = some run.scope ∧
      Iteration.active entry.id ∈ run.instances

/-- What the search reads (`K5bSplit.search_level`). -/
theorem Covered.running (covered : Covered s) (formed : WellFormed program s) {entry : ScopeOccurrence}
    (inside : entry ∈ s.scopes) (unowned : entry.occurrence = none) (below : entry.parent.isSome = true) :
    instanceRunning (fun body => (s.scopeOf? body).bind (·.occurrence)) s.slots.multiInstanceMap entry.id = true := by
  obtain ⟨run, held, -, -, active⟩ := covered entry inside unowned below
  rw [instanceRunning_eq formed.settled.coherent formed.bodiesOwned, List.any_eq_true]
  refine ⟨run, held, ?_⟩
  rw [(formed.settled.coherent run held).contains_eq, List.any_eq_true]
  exact ⟨_, active, beq_iff_eq.mpr (runningIn?_active _)⟩

/-- Neither the scope occurrences nor the runs changed. -/
theorem Covered.same (covered : Covered s) (scopes : t.scopes = s.scopes)
    (runs : t.slots.multiInstances = s.slots.multiInstances) : Covered t := fun entry inside unowned below => by
  obtain ⟨run, held, stands, rest⟩ := covered entry (scopes ▸ inside) unowned below
  exact ⟨run, runs ▸ held, by simpa only [scopeIds, scopes] using stands, rest⟩

/-- **Entering a scope occurrence for an owner** keeps it: what every feature but Multi-Instance and Compensation does. -/
theorem Covered.enterOwned {frame : Bool} (covered : Covered s) (formed : WellFormed program s) {element : ElementId}
    {parent : ScopeOccurrenceId} {owner : OccurrenceId} (locals : List (String × Value)) :
    Covered (s.enterScope element parent locals (some owner) frame).1 := by
  have fresh := scopes_fresh formed (parent := parent) (element := element)
  rw [enterScope_eq]
  intro entry inside unowned below
  rw [scopes_eq] at inside
  rcases mem_scopeList_insert_sub inside with rfl | old
  · cases unowned
  · obtain ⟨run, held, stands, rest⟩ := covered entry (by rw [scopes_eq]; exact old) unowned below
    refine ⟨run, held, ?_, rest⟩
    obtain ⟨body, member, named⟩ := List.mem_map.mp stands
    exact List.mem_map.mpr ⟨body, by
      rw [scopes_eq] at member ⊢
      exact mem_scopeList_insert_of formed.distinct.scopesKeyed member (fresh body (by rw [scopes_eq]; exact member)), named⟩

/-- **Clearing a scope occurrence's inside** keeps it: a run goes only with what lies below its body's scope occurrence. -/
theorem Covered.cleared (covered : Covered s) (formed : WellFormed program s) {scope : ScopeOccurrenceId}
    (present : scope ∈ scopeIds s) {keep : List OccurrenceId} (cleared : Cleared s t scope keep) : Covered t := by
  intro entry inside unowned below
  obtain ⟨old, outside⟩ := (cleared.scopes entry).mp inside
  obtain ⟨run, held, stands, linked, active⟩ := covered entry old unowned below
  have away : ¬ Within s run.scope scope := fun within =>
    outside ⟨.parent entry run.scope scope old linked within, fun same =>
      parent_not_within formed old linked (same ▸ within)⟩
  obtain ⟨body, member, named⟩ := List.mem_map.mp stands
  refine ⟨run, ?_, List.mem_map.mpr ⟨body, (cleared.scopes body).mpr ⟨member, fun strictly => away (named ▸ strictly.1)⟩, named⟩,
    linked, active⟩
  rw [cleared.bodies]
  refine List.mem_filter.mpr ⟨held, ?_⟩
  simp only [Bool.not_eq_true']
  exact Bool.eq_false_iff.mpr fun contains => away ((inside_iff formed present _).mp (List.contains_iff_mem.mp contains))

/-- **Storing a body's run once its instances are entered** covers each of them, and keeps the others covered. -/
theorem shaped_covered {ctx : Ctx} {loop : MultiInstance} {queued : State} {base : MultiInstanceRun}
    {instances : List Iteration} {count : Nat} {running : ActiveIndex} (covered : Covered s)
    (shaped : Shaped ctx loop s base queued instances count running)
    (body : base.scope ∈ scopeIds s)
    (parents : ∀ entry ∈ queued.scopes, Iteration.active entry.id ∈ instances → entry.parent = some base.scope)
    (only : ∀ run ∈ s.slots.multiInstances, run.occurrence = base.occurrence → run = base) :
    Covered (Feature.MultiInstance.setRun queued (begunRun base instances count running)) := by
  have scopes : (Feature.MultiInstance.setRun queued (begunRun base instances count running)).scopes = queued.scopes := by
    rw [Laws.MultiInstance.setRun_eq]
  have stay : ∀ {x}, x ∈ scopeIds s →
      x ∈ scopeIds (Feature.MultiInstance.setRun queued (begunRun base instances count running)) := fun stands => by
    obtain ⟨entry, member, named⟩ := List.mem_map.mp stands
    exact List.mem_map.mpr ⟨entry, scopes ▸ shaped.kept entry member, named⟩
  have mine : begunRun base instances count running ∈
      (Feature.MultiInstance.setRun queued (begunRun base instances count running)).slots.multiInstances := by
    rw [multiInstances_eq, Laws.MultiInstance.setRun_runs, mem_multiInstanceList_insert]; exact .inl rfl
  have view : (begunRun base instances count running).instances = instances := by
    unfold begunRun; exact instances_mk_slotsOf
  have entered : ∀ entry ∈ queued.scopes, Iteration.active entry.id ∈ instances →
      ∃ run ∈ (Feature.MultiInstance.setRun queued (begunRun base instances count running)).slots.multiInstances,
        run.scope ∈ scopeIds (Feature.MultiInstance.setRun queued (begunRun base instances count running)) ∧
        entry.parent = some run.scope ∧ Iteration.active entry.id ∈ run.instances :=
    fun entry inside active => ⟨_, mine, stay body, parents entry inside active, by rw [view]; exact active⟩
  intro entry inside unowned below
  rw [scopes] at inside
  rcases shaped.covered entry inside with old | active
  · obtain ⟨run, held, stands, linked, active⟩ := covered entry old unowned below
    by_cases same : run.occurrence = base.occurrence
    · obtain rfl := only run held same
      refine entered entry inside ?_
      obtain ⟨index, slot⟩ := List.mem_iff_getElem?.mp active
      have closed : index ∉ Feature.MultiInstance.opening loop.mode run := fun opening => by
        rw [shaped.opens.waits index opening] at slot; cases slot
      have kept := shaped.opens.unopened index closed
      rw [view, slot] at kept
      exact List.mem_of_getElem? kept
    · refine ⟨run, ?_, stay stands, linked, active⟩
      rw [multiInstances_eq, Laws.MultiInstance.setRun_runs, mem_multiInstanceList_insert, ← multiInstances_eq, shaped.slots]
      exact .inr ⟨held, same⟩
  · exact entered entry inside active

/-- **Leaving a scope occurrence** keeps it. -/
theorem Covered.left (covered : Covered s) (formed : WellFormed program s) {scope : ScopeOccurrenceId}
    (present : scope ∈ scopeIds s) : Covered (s.leaveScope le scope) := by
  have left := leaveScope_left (le := le) formed present
  have cleared := clearInside_cleared (le := le) formed present []
  intro entry inside unowned below
  obtain ⟨old, outside⟩ := (left.scopes entry).mp inside
  obtain ⟨run, held, stands, linked, active⟩ := covered entry old unowned below
  have away : ¬ Within s run.scope scope := fun within => outside (.parent entry run.scope scope old linked within)
  obtain ⟨body, member, named⟩ := List.mem_map.mp stands
  refine ⟨run, ?_, List.mem_map.mpr ⟨body, (left.scopes body).mpr ⟨member, fun within => away (named ▸ within)⟩, named⟩,
    linked, active⟩
  rw [(leaveScope_slots s scope).2.1, cleared.bodies]
  refine List.mem_filter.mpr ⟨held, ?_⟩
  simp only [Bool.not_eq_true']
  exact Bool.eq_false_iff.mpr fun contains => away ((inside_iff formed present _).mp (List.contains_iff_mem.mp contains))

/-- Setting a body's run that keeps every slot of a scope occurrence that stands keeps it. -/
theorem Covered.setRun (covered : Covered s) {next : MultiInstanceRun}
    (kept : ∀ run ∈ s.slots.multiInstances, run.occurrence = next.occurrence → next.scope = run.scope ∧
      ∀ entry ∈ s.scopes, Iteration.active entry.id ∈ run.instances → Iteration.active entry.id ∈ next.instances) :
    Covered (Feature.MultiInstance.setRun s next) := by
  have scopes : (Feature.MultiInstance.setRun s next).scopes = s.scopes := by rw [Laws.MultiInstance.setRun_eq]
  intro entry inside unowned below
  rw [scopes] at inside
  obtain ⟨run, held, stands, linked, active⟩ := covered entry inside unowned below
  have stands' : ∀ {x}, x ∈ scopeIds s → x ∈ scopeIds (Feature.MultiInstance.setRun s next) := fun stands => by
    simpa only [scopeIds, scopes] using stands
  by_cases same : run.occurrence = next.occurrence
  · obtain ⟨scope, slots⟩ := kept run held same
    refine ⟨next, ?_, scope ▸ stands' stands, scope ▸ linked, slots entry inside active⟩
    rw [multiInstances_eq, Laws.MultiInstance.setRun_runs, mem_multiInstanceList_insert]; exact .inl rfl
  · refine ⟨run, ?_, stands' stands, linked, active⟩
    rw [multiInstances_eq, Laws.MultiInstance.setRun_runs, mem_multiInstanceList_insert, ← multiInstances_eq]
    exact .inr ⟨held, same⟩

/-- **An instance that ends leaves the others covered**: its own scope occurrence is gone, the rest keep their slots. -/
theorem leftWith_covered (covered : Covered s) (formed : WellFormed program s) {run : MultiInstanceRun}
    (held : run ∈ s.slots.multiInstances) {index : Nat} {scope : ScopeOccurrenceId} (present : scope ∈ scopeIds s)
    (slot : run.instances[index]? = some (.active scope)) {how : InstanceEnd} {results : List String} :
    Covered (leftWith le s scope (recorded run index how results)) := by
  have left := leaveScope_left (le := le) formed present
  refine (covered.left formed present).setRun fun other inside same => ?_
  have old : other ∈ s.slots.multiInstances := by
    rw [(leaveScope_slots s scope).2.1, (clearInside_cleared (le := le) formed present []).bodies] at inside
    exact (List.mem_filter.mp inside).1
  obtain rfl : other = run := Proofs.MultiInstance.runs_unique old held same
  refine ⟨rfl, fun entry stands active => ?_⟩
  obtain ⟨at_, found⟩ := List.mem_iff_getElem?.mp active
  have differs : index ≠ at_ := fun equal => by
    rw [← equal, slot] at found
    exact ((left.scopes entry).mp stands).2 (Iteration.active.inj (Option.some.inj found) ▸ .refl _)
  rw [(Laws.MultiInstance.recorded_instances other index how results).trans (endedBy_instances_of slot how)]
  exact List.mem_of_getElem? (i := at_) (by rw [List.getElem?_set_ne differs]; exact found)

end K5bCover

#print axioms K5bCover.shaped_covered
#print axioms K5bCover.leftWith_covered
#print axioms K5bCover.Covered.running
