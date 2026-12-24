module

public import Mixed
public import Stands
import all Stands
import all Accuracy

/-! # Spike (K5b, repricing): the grid's edge keeps the accuracy every run has -/

@[expose] public section

namespace K5bMixed

open Kernel K5bAccuracy

/-- **Accuracy in any of the modes the run keeps is accuracy between two stretches**, where every queued firing may excuse a stale condition. -/
theorem rests_edge {ctx : Ctx} {s : State} {one : Waits} (rests : @Rests one ctx s) : @Rests .all ctx s :=
  K5bStands.Rests.mode (one := one) (two := .all) (fun _ _ _ _ => trivial)
    (fun signal _ sorted => @Sorted.mk .all ctx signal (@Sorted.begins one _ _ sorted) (@Sorted.offered one _ _ sorted) (@Sorted.firing one _ _ sorted)
      (fun request same => ⟨(@Sorted.early one _ _ sorted request same).1, (@Sorted.early one _ _ sorted request same).2.imp_right fun ⟨_, rest⟩ => ⟨trivial, rest⟩⟩) (@Sorted.bare one _ _ sorted)) rests

end K5bMixed
