module

public import Neighbours
public import Allots
import all Allots
import all Neighbours
import all Hearing
import all Overheard
import all Crossing
import all Mixing
import all Waking
import all Offered
import all Offer
import all Bounded
import all Ends
import all Accuracy
import all AccuracyLaws
import all Stands
import all Kernel.Feature.Subscriptions.Conditions
import all Closers
import all Scribes
import all Exits
import all Batch
import all Survive
import all Bound
import all Needs
import all Kinds
import all Raised
import all Tells
import all Stretch
import all EqualLeave
import all EqualBound
import all EqualIndex
import all Kernel.Proofs.Concurrency.Absence
import all Tallied
import all Writes
import all Strangers
import all Siblings
import all Passes
import all Counts
import all Settles
import all Removes
import all Works
import all Cancels
import all Crosses
import all Fired
import all Signalled
import all Stages
import all Unit
import all Leaves
import all Mixed
import all Lineage
import all EqualWrite
import all EqualNames
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Wait
import all Kernel.State.Token
import all Kernel.State.Removal
import all Kernel.State.Busy
import all Kernel.State.Draft
import all Kernel.Hooks
import all Kernel.IL.Types
import all Kernel.Step
import all Kernel.Step.Begin
import all Kernel.Step.Stale
import all Kernel.Step.Outputs
import all Kernel.Step.Release
import all Kernel.Registry
import all Kernel.Feature.Flow
import all Kernel.Feature.Data
import all Kernel.Feature.Compensation
import all Kernel.Feature.Subscriptions
import all Kernel.Laws.Step
import all Kernel.Step.Finish
import all Kernel.State.Tree
import all Kernel.Feature.Scopes
import all Kernel.Laws.Hooks
import all Bared
import all Standing
import all Arrived
import all Hosts
import all Guarded
import all Pair
import all Batches
import all Grid
import all Begun
import all Stays
import all Exchange

/-! # Spike (K5b, sixth pilot): from admission's check to what the exchange asks of completions conditions hear

The account of the unit that completes a Sub-Process charges it with the names it writes, with what every condition on one of them reads, and with the
visits those conditions resume. So two such completions of concurrent branches of an admitted program lie apart: `Apart'` of `heardEffect`. -/

@[expose] public section

namespace K5bClosers

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge
open Kernel.Laws.Flow (WorkUnit Account Shared Walked)
open Kernel.Laws.State hiding ordered HangsOn Fired
open K5bWaking (Charged)
open K5bAccuracy (Wired)

local instance waitsAudible : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s : State} {o o' : Occurrence} {header header' : Header} {payload payload' : ScopePayload} {type_ type' : String} {writes writes' : List (String × Value)} {flows flows' : List FlowId}

/-- One visit of the unit writes each name in its run. -/
theorem Frame.visited (frame : Frame ctx o header payload type_ writes flows) {unit : WorkUnit} (reached : Shared ctx.program unit (.completes (.scope header payload))) :
    ∀ entry ∈ writes, Charged ctx.program unit entry.1 := fun entry inside => by
  obtain ⟨mapping, listed, same⟩ := frame.targets entry inside
  refine ⟨_, _, _, reached, rfl, .inr ?_⟩
  simp only [Laws.Flow.runFootprint, footprint, NameSet.union, Element.envelope?, Option.map_some, Option.getD_some, List.mem_append]
  exact .inl (.inl (List.mem_map.mpr ⟨mapping, listed, same⟩))

/-- **The account bounds the effect of a completion conditions hear.** -/
theorem heard_sound (wired : Wired ctx) (formed : WellFormed ctx.program s) (frame : Frame ctx o header payload type_ writes flows) {bounded : Laws.Flow.Region → (Place → Prop) → Prop} {unit : WorkUnit}
    (reached : Shared ctx.program unit (.completes (.scope header payload))) : Kernel.Proofs.Concurrency.Bridge.Sound ctx.program bounded (unit.account ctx.program) (heardEffect ctx o writes s) := by
  have offers : ∀ {events : List WriteEvent}, events.map (·.name) = writes.map (·.1) → Kernel.Proofs.Concurrency.Bridge.Sound ctx.program bounded (unit.account ctx.program) (K5bWaking.wakingEffect ctx events s) := fun {events} named =>
    K5bWaking.waking_sound wired (fun write inside => by
      have listed : write.name ∈ writes.map (·.1) := named ▸ List.mem_map_of_mem (f := WriteEvent.name) inside
      obtain ⟨entry, among, same⟩ := List.mem_map.mp listed
      have charged := frame.visited reached entry among
      rw [same] at charged; exact charged) formed
  have named : (writes.map fun write => (⟨o.scope, write.1, .create⟩ : WriteEvent)).map (·.name) = writes.map (·.1) := by simp
  refine ⟨fun cell read => ?_, ?_, fun _ no => no.elim, fun used ⟨events, same, uses⟩ => (offers same).uses used uses, fun _ no => no.elim, fun _ no => no.elim⟩
  · obtain ⟨item, woken, reads⟩ := read
    exact (offers named).reads cell ⟨item, by rw [named]; exact woken, reads⟩
  · rintro ⟨scope, name⟩ ⟨_, inside⟩
    obtain ⟨entry, among, rfl⟩ := List.mem_map.mp inside
    exact frame.charged reached entry among

/-- A completion that writes withdraws nothing, whoever hears it. -/
theorem heard_exposes {program : Program} {bounded : Laws.Flow.Region → (Place → Prop) → Prop} {own rival : Account} {e : Effect} : ExposedApart program bounded own rival (heardEffect ctx o writes s) e :=
  fun _ _ _ _ removes _ _ _ => removes.elim

/-- **From admission's check to `heard_meet`'s premise**: two completions covered by two accounts of one unordered fan-out lie apart, what hears them included. -/
theorem heards_admitted (wired : Wired ctx) (formed : WellFormed ctx.program s) (admitted : AdmissionRegistry.admit ctx.program = none) (scheduled : ctx.program.options.branchSchedule = .orderInvariant)
    (frame : Frame ctx o header payload type_ writes flows) (frame' : Frame ctx o' header' payload' type' writes' flows') {mechanism : QueuingMechanism} {unit unit' : WorkUnit}
    (reached : Shared ctx.program unit (.completes (.scope header payload))) (reached' : Shared ctx.program unit' (.completes (.scope header' payload')))
    (pair : Laws.Flow.Concurrent ctx.program mechanism (unit.account ctx.program) (unit'.account ctx.program) ∨ Laws.Flow.Concurrent ctx.program mechanism (unit'.account ctx.program) (unit.account ctx.program)) :
    Apart' (heardEffect ctx o writes s) (heardEffect ctx o' writes' s) := by
  have apart := Laws.AdmissionRegistry.apart_of_admit admitted (Laws.AdmissionRegistry.grounded_of_admit admitted fun _ _ _ _ typed => Laws.Step.scope?_header typed) scheduled
  have bounds := fun (region : Laws.Flow.Region) (_ : Place → Prop) => True
  rcases pair with pair | pair
  · exact apart'_of_concurrent (bounded := bounds) apart pair (heard_sound wired formed frame reached) (heard_sound wired formed frame' reached') heard_exposes heard_exposes
  · exact (apart'_of_concurrent (bounded := bounds) apart pair (heard_sound wired formed frame' reached') (heard_sound wired formed frame reached) heard_exposes heard_exposes).symm

end K5bClosers

#print axioms K5bClosers.heards_admitted
