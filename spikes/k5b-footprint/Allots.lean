module

public import Crossing
public import Born
import all Crossing
import all Exits
import all Closers
import all EqualWriter
import all Kernel.Step.Outputs
import all Kernel.IL.Footprint
import all Kernel.Hooks

/-! # Spike (K5b, third pilot): from admission's check of concurrent writes to what the exchange asks of two writers

A Sub-Process whose completion a unit's walk reaches is charged with the names its output mappings write, so the account bounds the completion's
effect. Two completions whose lineages part at branches of one fan-out are such a pair as `flow.concurrentWrite` checks, so they write no common
name: `Apart'`. -/

@[expose] public section

namespace K5bClosers

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Bridge
open Kernel.Proofs.Concurrency.Ghost
open Kernel.Laws.Flow (WorkUnit Account Shared Walked)
open K5bAccuracy (Wired)

local instance waitsAllots : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {o o' : Occurrence} {header header' : Header} {payload payload' : ScopePayload} {type_ type' : String} {writes writes' : List (String × Value)} {flows flows' : List FlowId}

/-- What the completion writes, its output mappings name. -/
theorem Model.targets (model : Model ctx o header payload type_ writes flows) : ∀ entry ∈ writes, ∃ mapping ∈ payload.envelope.outputs, mapping.target = entry.1 := by
  have made := model.resolves { instanceId := default } State.root (by simp)
  unfold resolveOutputs at made
  simp only [model.declared, Option.bind_some, Element.envelope?, Option.map_some, Option.getD_some] at made
  rw [ite_eq_right (by simp)] at made
  unfold Ctx.requireMappingsWith at made
  obtain ⟨found, evaluated, made⟩ := Laws.Step.bind_ok made
  cases found with
  | none => cases made
  | some bindings => cases made; exact Kernel.Proofs.Concurrency.Equal.evaluateMappingsWith_targets evaluated

/-- **A unit whose walk completes the Sub-Process is charged with every name it writes.** -/
theorem Model.charged (model : Model ctx o header payload type_ writes flows) {unit : WorkUnit} (reached : Shared ctx.program unit (.completes (.scope header payload))) :
    ∀ entry ∈ writes, ∃ found, (unit.account ctx.program).footprint found ∧ Laws.IL.Holds found.writes entry.1 := fun entry inside => by
  obtain ⟨mapping, listed, same⟩ := model.targets entry inside
  refine ⟨_, ⟨_, _, reached, .inl rfl⟩, .inr ?_⟩
  simp only [Laws.Flow.runFootprint, footprint, NameSet.union, Element.envelope?, Option.map_some, Option.getD_some, List.mem_append]
  exact .inl (.inl (List.mem_map.mpr ⟨mapping, listed, same⟩))

/-- **The account bounds the effect.** -/
theorem Model.sound (model : Model ctx o header payload type_ writes flows) {bounded : Laws.Flow.Region → (Place → Prop) → Prop} {unit : WorkUnit} (reached : Shared ctx.program unit (.completes (.scope header payload))) :
    Kernel.Proofs.Concurrency.Bridge.Sound ctx.program bounded (unit.account ctx.program) (closerEffect o writes) := by
  refine ⟨fun _ read => read.elim, ?_, fun _ no => no.elim, fun _ no => no.elim, fun _ no => no.elim, fun _ no => no.elim⟩
  rintro ⟨scope, name⟩ ⟨_, inside⟩
  obtain ⟨entry, among, rfl⟩ := List.mem_map.mp inside
  exact model.charged reached entry among

/-- A completion that writes withdraws nothing, so it exposes nothing to the other. -/
theorem closer_exposes {program : Program} {bounded : Laws.Flow.Region → (Place → Prop) → Prop} {own rival : Account} {e : Effect} : ExposedApart program bounded own rival (closerEffect o writes) e :=
  fun _ _ _ _ removes _ _ _ => removes.elim

/-- **From admission's check to the exchange's premise**: two completions covered by two accounts of one unordered fan-out write apart. -/
theorem closers_admitted (admitted : AdmissionRegistry.admit ctx.program = none) (scheduled : ctx.program.options.branchSchedule = .orderInvariant) (model : Model ctx o header payload type_ writes flows)
    (model' : Model ctx o' header' payload' type' writes' flows') {mechanism : QueuingMechanism} {unit unit' : WorkUnit}
    (reached : Shared ctx.program unit (.completes (.scope header payload))) (reached' : Shared ctx.program unit' (.completes (.scope header' payload')))
    (pair : Laws.Flow.Concurrent ctx.program mechanism (unit.account ctx.program) (unit'.account ctx.program) ∨ Laws.Flow.Concurrent ctx.program mechanism (unit'.account ctx.program) (unit.account ctx.program)) :
    Apart' (closerEffect o writes) (closerEffect o' writes') := by
  have apart := Laws.AdmissionRegistry.apart_of_admit admitted (Laws.AdmissionRegistry.grounded_of_admit admitted fun _ _ _ _ typed => Laws.Step.scope?_header typed) scheduled
  have bounds := fun (region : Laws.Flow.Region) (_ : Place → Prop) => True
  rcases pair with pair | pair
  · exact apart'_of_concurrent (bounded := bounds) apart pair (model.sound reached) (model'.sound reached') closer_exposes closer_exposes
  · exact (apart'_of_concurrent (bounded := bounds) apart pair (model'.sound reached') (model.sound reached) closer_exposes closer_exposes).symm

end K5bClosers

#print axioms K5bClosers.closers_admitted
