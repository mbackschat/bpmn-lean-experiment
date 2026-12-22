module

public import Kernel.Laws.Scopes
public import Kernel.Proofs.Step.Queue
import Kernel.Laws.State.Begin

/-! # Proofs: Scopes' operations record of `WellFormed`

`Laws.Scopes.ScopesOps` filled for `Laws.State.WellFormed`, which `Kernel.Proofs.Step` composes with the other feature
records; split from it along that record (guard 10). Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.Step

variable {program : Program}

open Kernel

/-- Scopes' operations record (`Laws.Scopes.ScopesOps`) of `WellFormed`. -/
theorem scopesOps : Laws.Scopes.ScopesOps program (Laws.State.WellFormed program) where
  recordWrites _ facts formed := Laws.State.recordWrites_wellFormed formed facts
  hold _ _ formed member := hold_wellFormed formed member
  cancel _ _ formed := queue_wellFormed formed trivial
  owner _ _ _ formed member owned link := owner_begun formed member owned link
  complete _ _ leave writes rule formed member begun _ := complete_wellFormed formed member begun leave writes rule
  disarm _ host formed := Laws.State.disarm_wellFormed formed host
  clear le _ _ _ formed member begun ready := Laws.State.clearInside_inner formed member begun ready
  clearFired le s scope formed present := by
    refine ⟨Laws.State.clearAll_wellFormed formed present, ?_⟩
    obtain ⟨entry, member, same⟩ := List.mem_map.mp present
    exact List.mem_map.mpr ⟨entry, (Laws.State.clearInside_mem_scopes formed.distinct.scopesKeyed scope [] entry).mpr
      ⟨member, by simp [same]⟩, same⟩
  enter _ element locals _ _ formed member begun _ claimable :=
    Laws.State.enterScope_inner formed element locals member begun claimable
  begin _ request formed stands inner flow _ nodup admitted _ :=
    Laws.State.signal_named_wellFormed formed stands nodup (fun id named => ⟨(admitted id named).1.1, (admitted id named).2⟩)
      (by simp [Laws.State.InnerPlaced, inner]) (Laws.State.InnerStarted.none inner) (fun id named => (admitted id named).1.fits request)
      ⟨by rw [flow]; exact .flow, fun _ => by rw [flow]; exact .flow⟩
      (Laws.State.signal_queueSound formed
        (fun _ _ same => by simp at same) (fun _ _ _ _ same => by simp at same)
        (fun _ _ _ _ _ same => by simp at same) (fun _ _ same => by simp at same) (fun _ _ same => by simp at same))
      (fun _ _ _ _ same => by simp at same) (fun _ _ _ _ _ same => by simp at same) fun _ _ same => by simp at same
  endInstance _ _ _ formed recorded := queue_wellFormed formed recorded
  handling _ handledError formed := Laws.State.handling_wellFormed formed handledError
  interrupt _ interrupted formed := Laws.State.interrupt_wellFormed formed interrupted
  signalScopes _ _ := by rw [Laws.State.signal_eq]

end Kernel.Proofs.Step
