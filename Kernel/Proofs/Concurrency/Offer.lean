module

public import Kernel.Laws.Hooks.Cells

/-! # What a commit asks of the hook that offers its writes

The premise the concurrency proofs take of `hooks.written`, over any hooks. `Kernel.Proofs.Step` proves it of the registered
hooks from `Kernel.Laws.Subscriptions.Conditions`. -/

public section

namespace Kernel.Proofs.Concurrency

open Kernel Kernel.Laws.State Kernel.Laws.Cells
open Kernel.Laws.Hooks (Ready)

/-- What a commit asks of the hook that offers its writes to the open conditions. `value` is what a condition says of a state, as
the hook evaluates it. -/
structure OfferHook (hooks : Hooks) (ctx : Ctx) (value : State → ScopeOccurrenceId → Expression → Except Failure Bool) : Prop where
  /-- Where every item the batch does not wake records what its condition says now, or lies outside the writes' subtrees, the hook
  reads and writes the cells of the items it wakes, and it fails from every such state that agrees on them alike. -/
  offers : ctx.program.options.conditionalRetrigger = .edge → ∃ wakes : List String → OpenItem → Bool, ∀ writes s,
    WellFormed ctx.program s → Ready value ctx writes s →
      PilotOffered.Runs (fun s => WellFormed ctx.program s ∧ Ready value ctx writes s) (fun u => (hooks.written ctx writes u).map (·, ()))
        (Laws.Hooks.offerCells ctx (writes.map (·.name)) (wakes (writes.map (·.name))) s) s

end Kernel.Proofs.Concurrency
