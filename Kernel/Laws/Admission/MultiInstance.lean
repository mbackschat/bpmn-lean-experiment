module

public import Kernel.Admission.MultiInstance
import Kernel.Laws.IL.Types.Options
import all Kernel.Admission.MultiInstance

/-! # Laws of Multi-Instance admission: what a loop's readings say it does

KD4's bridge for the loop readings the closure walk takes from `Kernel.Admission.MultiInstance`
(`Kernel.AdmissionRegistry.reading`): a loop the law's walk lets run no instance (`Kernel.Laws.Flow.MayRunNone`), or
whose instance's completion may begin the next (`Kernel.Laws.Flow.NextInstance`), is one the readings mark so; and what
the loop check `activityLoop` enforces of an admitted loop's items and outputs (`itemApart_of_activityLoop`,
`outputsNamed_of_activityLoop`).
-/

public section

namespace Kernel.Laws.Admission.MultiInstance

open Kernel Kernel.Admission.MultiInstance

/-- A loop whose count is no literal positive integer may run no instance. -/
theorem mayRunNone_of {loop : MultiInstance}
    (none : ∀ count carrier, loop.count = .cardinality (.literal (.int count carrier)) → count ≤ 0) : mayRunNone loop = true := by
  unfold Kernel.Admission.MultiInstance.mayRunNone
  split
  · split
    · rename_i count carrier counted
      exact decide_eq_true (none count carrier counted)
    all_goals rfl
  all_goals rfl

/-- A loop the reading says may run no instance may (`Laws.Flow.MayRunNone`). -/
theorem of_mayRunNone {loop : MultiInstance} (none : mayRunNone loop = true) :
    ∀ count carrier, loop.count = .cardinality (.literal (.int count carrier)) → count ≤ 0 := by
  intro count carrier counted
  unfold Kernel.Admission.MultiInstance.mayRunNone at none
  simpa only [counted, decide_eq_true_eq] using none

/-- A sequential loop, and under `declarationDepthFirst` any, may begin its next instance as one completes. -/
theorem beginsNext_of {options : ProfileOptions} {loop : MultiInstance}
    (next : loop.mode ≠ .parallel ∨ options.branchSchedule = .declarationDepthFirst) :
    beginsNext options loop = true := by
  unfold Kernel.Admission.MultiInstance.beginsNext Kernel.Admission.MultiInstance.runsAtOnce
  rcases next with sequential | depthFirst
  · cases mode : loop.mode with
    | sequential => rfl
    | parallel => exact absurd mode sequential
  · simp only [depthFirst, Bool.or_true]

/-- Only a sequential loop or the depth-first schedule begins another instance on a completion. -/
theorem of_beginsNext {options : ProfileOptions} {loop : MultiInstance} (next : beginsNext options loop = true) :
    loop.mode ≠ .parallel ∨ options.branchSchedule = .declarationDepthFirst := by
  unfold Kernel.Admission.MultiInstance.beginsNext Kernel.Admission.MultiInstance.runsAtOnce at next
  cases mode : loop.mode <;> cases schedule : options.branchSchedule <;> simp_all

/-- What `concurrentInstances` admits of a parallel loop under `orderInvariant`: instances that do not race and, with a
completion condition, none that completes in the closure beginning them. -/
theorem instances_of_concurrentInstances {options : ProfileOptions} {loop : MultiInstance} {races completes : Bool}
    (free : concurrentInstances options loop races completes = none) (scheduled : options.branchSchedule = .orderInvariant)
    (parallel : loop.mode = .parallel) :
    races = false ∧ ¬ (loop.completionCondition.isSome = true ∧ completes = true) := by
  unfold Kernel.Admission.MultiInstance.concurrentInstances Kernel.Admission.MultiInstance.runsAtOnce at free
  cases races <;> cases completes <;> cases ended : loop.completionCondition.isSome <;> simp_all

/-- Under `MultiInstanceCounters.cibLocals` a loop `activityLoop` admits names no item `loopCounter`
(`multiInstance.itemNamedLikeCounter`), whatever its work submits. -/
theorem itemApart_of_activityLoop {options : ProfileOptions} {juel : Bool → Expression → Option String}
    {cardinality : Expression → Option String} {submits : Option Bool} {envelope : Envelope} {loop : MultiInstance}
    (passed : activityLoop options juel cardinality submits envelope loop = none)
    (counters : options.multiInstanceCounters = .cibLocals) :
    loop.inputDataItem ≠ some "loopCounter" ∧ loop.inputDataItemName ≠ some "loopCounter" ∧
      loop.elementVariable ≠ some "loopCounter" := by
  simp only [activityLoop, Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff] at passed
  obtain ⟨-, -, -, rest⟩ := passed
  have named : ¬ [loop.inputDataItem, loop.inputDataItemName, loop.elementVariable].any
      (·.any multiInstanceCounterNames.contains) := by
    intro named
    simp only [counters, beq_self_eq_true, named, Bool.and_true] at rest
    simp only [apply_ite (· = none), reduceCtorEq, ite_false_left, Option.or_eq_none_iff] at rest
    simp_all
  refine ⟨fun same => named ?_, fun same => named ?_, fun same => named ?_⟩ <;>
    simp [same, Laws.IL.multiInstanceCounterNames_eq]

/-- Under the standards binding a loop `activityLoop` admits has no input mapping of its own (`multiInstance.mappings`), so an
instance that is its own frame binds nothing as it enters (`Feature.Work.enterLocal`). -/
theorem inputs_of_activityLoop {options : ProfileOptions} {juel : Bool → Expression → Option String}
    {cardinality : Expression → Option String} {submits : Option Bool} {envelope : Envelope} {loop : MultiInstance}
    (passed : activityLoop options juel cardinality submits envelope loop = none)
    (binding : options.multiInstanceBinding = .dataAssociations) : envelope.inputs = [] := by
  simp only [activityLoop, Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff] at passed
  obtain ⟨-, -, -, rest⟩ := passed
  simp only [apply_ite (· = none), reduceCtorEq, ite_false_left, Option.or_eq_none_iff] at rest
  cases inputs : envelope.inputs with
  | nil => rfl
  | cons first others => simp_all [ownInputNames]

/-- Under `MultiInstanceOutputs.aggregates` a loop `activityLoop` admits for work that submits or not, with an output
collection, names its output data item (`multiInstance.outputDataItem`, `multiInstance.instanceResult`). -/
theorem outputsNamed_of_activityLoop {options : ProfileOptions} {juel : Bool → Expression → Option String}
    {cardinality : Expression → Option String} {submits : Bool} {envelope : Envelope} {loop : MultiInstance}
    (passed : activityLoop options juel cardinality (some submits) envelope loop = none)
    (aggregates : options.multiInstanceOutputs = .aggregates) (collection : loop.outputCollection.isSome) :
    loop.outputDataItem.isSome := by
  simp only [activityLoop, Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff] at passed
  obtain ⟨-, -, -, rest⟩ := passed
  have result : instanceResult options submits loop = none := by
    simp only [apply_ite (· = none), reduceCtorEq, ite_false_left, Option.or_eq_none_iff] at rest
    simp_all
  clear rest
  unfold Kernel.Admission.MultiInstance.instanceResult at result
  cases submits <;> cases item : loop.outputDataItem <;> simp_all

end Kernel.Laws.Admission.MultiInstance
