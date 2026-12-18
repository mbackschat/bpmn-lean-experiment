module

public import Kernel.Proofs.Concurrency.EqualLink
public import Kernel.Proofs.Concurrency.EqualScopeEnd
public import Kernel.Laws.Registry

/-! # Spike: the clauses of the registered hooks, assembled from the fills

Each fill proves its bound over its feature's body and imports only that feature's laws; this module alone reads
`Registry.hooks`, rewriting each field to its body (`Laws.Registry.hooks_*`, guard 6), so editing one feature rebuilds
its fill and this module, not every other fill. Nothing executable imports this module. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Laws.Flow Kernel.Proofs.Concurrency.Bridge
open Kernel.Laws.Hooks (Declared)

/-- **The clause `HookSound.arriveLink` of the registered hooks**, from any state. -/
theorem arriveLink_bound {Holds : Program → State → Prop} {bounded : State → Region → (Place → Prop) → Prop} (ctx : Ctx)
    (header : Header) (payload : EventPayload) (occurrence : Occurrence) (s : State) :
    HookBound ctx.program (Holds ctx.program) bounded (EntersAt ctx.program header.id) NoExtra
      (asStep (Registry.hooks.arriveLink ctx header payload occurrence)) s := by
  rw [Laws.Registry.hooks_arriveLink]
  exact link_bound ctx header payload occurrence s

/-- **The clause `HookSound.completeScope` of the registered hooks.** -/
theorem completeScope_bound {Holds : Program → State → Prop} {bounded : State → Region → (Place → Prop) → Prop} (ctx : Ctx)
    (header : Header) (payload : ScopePayload) (scope : ScopeOccurrence) (owner : Occurrence) (s : State)
    (declared : Declared ctx) (_ : Holds ctx.program s) (stands : scope.id ∈ s.scopeMap)
    (parents : ∀ parent, scope.parent = some parent → parent ∈ s.scopeMap) :
    HookBound ctx.program (Holds ctx.program) bounded (Completes ctx.program (.scope header payload)) NoExtra
      (asStep (Registry.hooks.completeScope ctx header payload scope owner)) s := by
  rw [Laws.Registry.hooks_completeScope]
  exact scopeEnd_bound declared header payload scope owner stands parents

end Kernel.Proofs.Concurrency.Equal
