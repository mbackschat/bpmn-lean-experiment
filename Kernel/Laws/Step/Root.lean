module

public import Kernel.Step.Root
import all Kernel.Step.Root

/-! # Laws of the step function: the root start's work

`Kernel.Step.Root`'s bodies restated, the one module that sees them; `Kernel.Laws.Step` re-exports these facts and
`Kernel.Laws.Step.Inputs` reads a start input's work through them. Nothing executable imports this module.
-/

public section

namespace Kernel.Laws.Step

open Kernel Kernel.Step

/-- `Step.standRoot` restated. -/
theorem standRoot_eq {hooks : Hooks} {ctx : Ctx} {start : ElementId} {payload : StartPayload} {trigger : StartTrigger}
    {state : State} : standRoot hooks ctx start payload trigger state =
      (openRootStart hooks ctx payload trigger state >>= hooks.standBefore ctx start none State.root) := by rfl

/-- `Step.beginRoot` restated. -/
theorem beginRoot_eq {hooks : Hooks} {ctx : Ctx} {start : ElementId} {trigger : StartTrigger} {state : State} :
    beginRoot hooks ctx start trigger state = match ctx.program.rootStart? start with
      | none => .error (.rejected "no-start-event")
      | some payload =>
        if payload.envelope.asyncBefore then standRoot hooks ctx start payload trigger state
        else openRootStart hooks ctx payload trigger state >>= fun opened =>
          hooks.processListen ctx .start opened >>= fun heard =>
          hooks.evaluateRoot ctx (heard.writes.drop heard.draft.offered) heard >>= fun (evaluated, interrupted) =>
          if interrupted then .ok (markOffered .ran heard evaluated)
          else begin hooks ctx { element := start, scope := State.root } (markOffered .ran heard evaluated) := by
  rfl

end Kernel.Laws.Step
