module

public import Kernel.Laws.State.SlotScopes

/-! # Multi-Instance's reservations that continue into a body

The reservations a Multi-Instance element makes of its own, each continuing into its body. The frame a property carried
beside `WellFormed` passes through (`Proofs.Frame.ReservationAdmitted`) admits them as one case and reads no slot: a
proof reads the one fact it needs of them, so a further shape those facts hold of is a constructor here and its case in
them, and what a relation owes its opener is this reservation's (`Proofs.Frame.InstancesAlongside`).
-/

@[expose] public section

namespace Kernel.Laws.MultiInstance

open Kernel
open Kernel.Laws.State (OccurrenceIssued)

/-- The instance active in `scope` of the body `body` keeps its writes for its `asyncAfter` job (R-04,
`MultiInstanceRun.awaiting`), at the slot `Hooks.instanceCompleted` reads (`MultiInstanceRun.activeIndex`). -/
def SlotAwaits (s : State) (scope : ScopeOccurrenceId) (body : OccurrenceId) : Prop :=
  ∃ run ∈ s.slots.multiInstances, run.occurrence = body ∧ ∃ index, run.activeIndex scope = some index ∧
    (run.awaiting[index]?).isSome

/-- A reservation of `element` in `scope`, on the counter `role`, that continues into the issued body `body`. -/
inductive InstanceReserved (program : Program) (s : State) (element : ElementId) (scope : ScopeOccurrenceId)
    (body : OccurrenceId) : ActivationRole → Prop where
  /-- An instance staged behind its `asyncBefore` job on its looping element's own counter, in a scope occurrence whose
  slot has not opened yet (R-01, `State.openInstanceJob`). -/
  | staged (issued : OccurrenceIssued s body) (looping : program.stagesInstances element = true)
      (unslotted : ∀ run ∈ s.slots.multiInstances, Iteration.active scope ∉ run.instances) :
      InstanceReserved program s element scope body .element
  /-- An instance's `asyncAfter` anchor on its element's job counter, whose instance, active in the anchor's scope
  occurrence, awaits it (R-04, `State.openInstanceAfterJob`). -/
  | awaited (issued : OccurrenceIssued s body) (anchorable : Laws.IL.JobAnchorable program element)
      (awaits : SlotAwaits s scope body) : InstanceReserved program s element scope body .job

namespace InstanceReserved

variable {program : Program} {s : State} {element : ElementId} {scope : ScopeOccurrenceId} {body : OccurrenceId}
  {role : ActivationRole}

theorem issued (reserved : InstanceReserved program s element scope body role) : OccurrenceIssued s body := by
  cases reserved <;> assumption

/-- On its element's own counter it is an instance's begin, of an element that stages its instances. -/
theorem stages (reserved : InstanceReserved program s element scope body role) (begins : role = .element) :
    program.stagesInstances element = true := by
  cases reserved with
  | staged _ looping _ => exact looping
  | awaited => exact absurd begins nofun

/-- On its element's own counter it lies in a scope occurrence no instance is active in. -/
theorem unslotted (reserved : InstanceReserved program s element scope body role) (begins : role = .element) :
    ∀ run ∈ s.slots.multiInstances, Iteration.active scope ∉ run.instances := by
  cases reserved with
  | staged _ _ unslotted => exact unslotted
  | awaited => exact absurd begins nofun

/-- On the job counter it is an instance's anchor, which its instance awaits. -/
theorem awaits (reserved : InstanceReserved program s element scope body role) (anchors : role = .job) :
    SlotAwaits s scope body := by
  cases reserved with
  | staged => exact absurd anchors nofun
  | awaited _ _ awaits => exact awaits

end InstanceReserved

end Kernel.Laws.MultiInstance
