module

public import EqualTask
public import Kernel.AdmissionRegistry
import all Kernel.Laws.Registry
import all Kernel.Laws.AdmissionRegistry

/-! Scratch (K5b Q3, second half): the hooks that do nothing for an admitted program, which declares no listener. -/

@[expose] public section

namespace K5bSilent

open Kernel Kernel.Proofs.Concurrency.Equal

/-- **`listen`, `take`, `processListen` and `cancelled` return the state they are given**, whatever it is. -/
theorem silent {ctx : Ctx} (admitted : Kernel.AdmissionRegistry.admit ctx.program = none) : Unlistened ctx := by
  have unheard := Laws.AdmissionRegistry.unheard_of_admit admitted
  refine unlistened_of (Laws.AdmissionRegistry.silent_of_admit admitted) (Laws.AdmissionRegistry.takeSilent_of_admit admitted) (fun listener inside => ?_)
    fun process member listener inside => ?_
  · rw [unheard.1] at inside; cases inside
  · rw [unheard.2 process member] at inside; cases inside

/-- A process's start runs no listener either. -/
theorem started {ctx : Ctx} (admitted : Kernel.AdmissionRegistry.admit ctx.program = none) (event : ListenerEvent) (root : ScopeOccurrenceId) (t : State) :
    Registry.hooks.processListen ctx event root t = .ok t := by
  have unheard := Laws.AdmissionRegistry.unheard_of_admit admitted
  rw [Laws.Registry.hooks_processListen]
  exact Laws.Listeners.processListen_silent unheard.1 unheard.2

end K5bSilent

#print axioms K5bSilent.silent
