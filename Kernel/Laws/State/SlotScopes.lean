module

public import Kernel.Laws.State.Invariant

/-! # Laws of the kernel state: the scope occurrences the feature slots hold

Which scope occurrences a feature slot holds (`SlotScope`): a compensation run's running contexts (`RunningContext`) and
a Multi-Instance body's active instances'. Both features' law fields state what they write in these terms
(`Laws.Compensation.RunsOps`, `Laws.MultiInstance.MultiInstanceOps`), and the Multi-Instance proofs reach the
compensation slot only through this module's lemmas (`SlotsSettled.inactive`, `SlotsSettled.apart_of`), so neither
feature's laws name the other's slot. `SlotsSettled.apart`, which keeps every standing running context off the active
instances, is preserved through them: a holder adds only what no slot holds (`SlotsSettled.apart_store`,
`SlotsSettled.apart_of`), Compensation's writes keep the instance slot within what it was (`InstanceSlotWithin`), and a
frame keeps the separation with the contexts that still stand (`ContextsApart.shrink`). Nothing executable imports this
module.
-/

@[expose] public section

namespace Kernel.Laws.State

open Kernel

/-- `scope` is the context of a handler or group a compensation run of `s` holds running. -/
def RunningContext (s : State) (scope : ScopeOccurrenceId) : Prop :=
  ∃ run ∈ s.slots.compensation.runs, scope ∈ run.running.keys

/-- A feature slot holds the scope occurrence `scope`: a compensation run's running handler or group context, or a
Multi-Instance body's active instance's. Each holder enters what it holds afresh (`Compensation.beginHandler`,
`MultiInstance.beginInstances`), so what a slot holds was issued (`SlotsSettled.slotScope_issued`) and a scope
occurrence entered later is held by none; a standing running context is no active instance's (`SlotsSettled.apart`). -/
def SlotScope (s : State) (scope : ScopeOccurrenceId) : Prop :=
  RunningContext s scope ∨ ∃ body ∈ s.slots.multiInstances, Iteration.active scope ∈ body.instances

/-- A state with the same slots holds the same scope occurrences. -/
theorem SlotScope.ofSlots {s t : State} (same : t.slots = s.slots) {scope : ScopeOccurrenceId} (held : SlotScope t scope) :
    SlotScope s scope := by
  rw [SlotScope, RunningContext, same] at held
  exact held

/-- A standing running context of a settled state is no active instance's scope occurrence. -/
theorem SlotsSettled.inactive {s : State} (settled : SlotsSettled s) {scope : ScopeOccurrenceId}
    (running : RunningContext s scope) (stands : scope ∈ scopeIds s) {body : MultiInstanceRun}
    (member : body ∈ s.slots.multiInstances) : Iteration.active scope ∉ body.instances :=
  let ⟨run, inside, held⟩ := running
  settled.apart body member run inside scope held stands

/-- A body each of whose active instances is active in a body of `s` or held by no slot of `s` is apart from `s`'s
running contexts. -/
theorem SlotsSettled.apart_of {s : State} (settled : SlotsSettled s) {body : MultiInstanceRun}
    (fresh : ∀ scope, Iteration.active scope ∈ body.instances →
      (∃ other ∈ s.slots.multiInstances, Iteration.active scope ∈ other.instances) ∨ ¬ SlotScope s scope) :
    ContextsApart s body := fun run member context running stands active => by
  rcases fresh context active with ⟨other, otherIn, was⟩ | unheld
  · exact settled.inactive ⟨run, member, running⟩ stands otherIn was
  · exact unheld (.inl ⟨run, member, running⟩)

/-- The frame Compensation's writes keep over the instance slot (`Laws.Compensation.Follows`): every Multi-Instance body
of `after` was one of `before`'s, so what a slot of `after` holds is a running context of `after` or was held in
`before` (`SlotScope.within`). It is one-sided: the compensation slot may gain contexts. -/
def InstanceSlotWithin (before after : State) : Prop :=
  ∀ body ∈ after.slots.multiInstances, body ∈ before.slots.multiInstances

theorem InstanceSlotWithin.refl (s : State) : InstanceSlotWithin s s := fun _ member => member

theorem InstanceSlotWithin.trans {first second third : State} (one : InstanceSlotWithin first second)
    (two : InstanceSlotWithin second third) : InstanceSlotWithin first third :=
  fun body member => one body (two body member)

/-- A change that keeps the slots keeps what they hold. -/
theorem InstanceSlotWithin.ofSlots {before after : State} (slots : after.slots = before.slots) :
    InstanceSlotWithin before after :=
  fun _ member => by rw [slots] at member; exact member

/-- A change that writes no slot but the compensation runs keeps what the other slots hold. -/
theorem InstanceSlotWithin.ofCompensation {before after : State} {compensation : Compensations}
    (slots : after.slots = { before.slots with compensation }) : InstanceSlotWithin before after :=
  fun _ member => by rw [slots] at member; exact member

/-- What a slot of `after` holds is a running context of `after` or was held in `before`. -/
theorem SlotScope.within {before after : State} (kept : InstanceSlotWithin before after) {scope : ScopeOccurrenceId}
    (held : SlotScope after scope) : RunningContext after scope ∨ SlotScope before scope :=
  held.imp_right fun ⟨body, member, active⟩ => .inr ⟨body, kept body member, active⟩

/-- What a slot holds was issued. -/
theorem SlotsSettled.slotScope_issued {s : State} (settled : SlotsSettled s) {scope : ScopeOccurrenceId}
    (held : SlotScope s scope) : ScopeIssued s scope := by
  rcases held with ⟨run, member, running⟩ | ⟨body, member, active⟩
  · exact ((settled.runsPlaced run member).2 scope running).1
  · exact (settled.placed body member scope active).1

/-- A compensation run of `s` that holds a context no slot held before keeps the slots apart. -/
theorem SlotsSettled.apart_store {s : State} (settled : SlotsSettled s) {compensation : Compensations}
    (fresh : ∀ run ∈ compensation.runs, ∀ context ∈ run.running.keys, RunningContext s context ∨ ¬ SlotScope s context) :
    ∀ body ∈ s.slots.multiInstances, ContextsApart { s with slots := { s.slots with compensation } } body :=
  fun body inside run member context running stands active => by
  rcases fresh run member context running with held | unheld
  · exact settled.inactive held stands inside active
  · exact unheld (.inr ⟨body, inside, active⟩)

/-- A body apart from some compensation runs keeps fewer active instances apart from fewer runs, whose contexts that
stand stood. -/
theorem ContextsApart.shrink {s t : State} {body fewer : MultiInstanceRun} (apart : ContextsApart s body)
    (runs : ∀ run ∈ t.slots.compensation.runs, run ∈ s.slots.compensation.runs)
    (stood : ∀ run ∈ t.slots.compensation.runs, ∀ context ∈ run.running.keys, context ∈ scopeIds t →
      context ∈ scopeIds s)
    (instances : ∀ scope, Iteration.active scope ∈ fewer.instances → Iteration.active scope ∈ body.instances) :
    ContextsApart t fewer := fun run member context running stands active =>
  apart run (runs run member) context running (stood run member context running stands) (instances context active)

/-- A running context of a settled state's run that stands after a change adding only scope occurrences it issues stood
before. -/
theorem SlotsSettled.contextStood {s t : State} (settled : SlotsSettled s)
    (scopes : ∀ entry ∈ t.scopes, entry ∈ s.scopes ∨ ¬ ScopeIssued s entry.id) {run : CompensationRun}
    (member : run ∈ s.slots.compensation.runs) {context : ScopeOccurrenceId} (running : context ∈ run.running.keys)
    (stands : context ∈ scopeIds t) : context ∈ scopeIds s := by
  obtain ⟨entry, inside, named⟩ := List.mem_map.mp stands
  rcases scopes entry inside with old | fresh
  · exact List.mem_map.mpr ⟨entry, old, named⟩
  · exact absurd (named ▸ ((settled.runsPlaced run member).2 context running).1) fresh

end Kernel.Laws.State
