module

public import Kernel.State

/-! # Laws of the step function: where a queued signal's work lies

The view K5b's groups read to place a queued signal (`Proofs.Concurrency.Equal.sites`), kept under the owner of `Signal`
so the proofs that read it match no `Signal` (guard 1). Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.Step

open Kernel

/-- The scope occurrence a queued signal's work lies in, read off the signal alone: `none` for the instance's end, which
lies in none. -/
def signalScope? : Signal → Option ScopeOccurrenceId
  | .raise _ origin => some origin.scope
  | .begin request => some request.scope
  | .complete occurrence _ _ _ => some occurrence.scope
  | .write scope _ _ => some scope
  | .remove scope _ => some scope
  | .occur _ scope _ _ _ => some scope
  | .cancel occurrence => some occurrence.scope
  | .fire item _ => some item.occurrence.scope
  | .endInstance _ _ => none
  | .compensate scope _ _ _ _ => some scope
  | .compensationReady scope _ _ => some scope
  | .release occurrence => some occurrence.scope

end Kernel.Laws.Step
