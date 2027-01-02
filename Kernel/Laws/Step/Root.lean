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
      (openRootStart hooks ctx payload trigger state >>= fun opened =>
        hooks.standBefore ctx start none State.root (markOffered .ran opened opened)) := by rfl

/-- `Step.beginRoot` restated. -/
theorem beginRoot_eq {hooks : Hooks} {ctx : Ctx} {start : ElementId} {trigger : StartTrigger} {state : State} :
    beginRoot hooks ctx start trigger state = match ctx.program.rootStart? start with
      | none => .error (.rejected "no-start-event")
      | some payload =>
        if payload.envelope.asyncBefore then standRoot hooks ctx start payload trigger state
        else openRootStart hooks ctx payload trigger state >>= fun opened =>
          openInstance hooks ctx State.root opened >>= fun (started, interrupted) =>
          if interrupted then .ok started
          else begin hooks ctx { element := start, scope := State.root } started := by
  rfl

end Kernel.Laws.Step
