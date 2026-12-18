module

public import Kernel.Step.Begin

/-! # Step: the root start's work

What a start input runs in the fresh instance (`beginRoot`): once the root is open (`Step.openRootStart`, a begin-pipeline
stage), the start Event begun, or stood as its `asyncBefore` job (`standRoot`). `Kernel.Step.input` runs it as the
input's transition; none matches a guarded type here.
-/

public section

namespace Kernel.Step

/-- Stand the root's start Event `start` as its `asyncBefore` job (R-37) once the root is open (`openRootStart`); the
job's run evaluates the root's Conditional starts first, as a job reloads the instance without its delayed events. -/
def standRoot (hooks : Hooks) (ctx : Ctx) (start : ElementId) (payload : StartPayload) (trigger : StartTrigger)
    (state : State) : Outcome := do
  hooks.standBefore ctx start none State.root (← openRootStart hooks ctx payload trigger state)

/-- What a start input runs: the root's start Event `start`, begun or stood as its job (`standRoot`) once the root is
open (`openRootStart`). The start is one `Hooks.startsFired` named, and a name no root start carries is rejected as
`chooseStart` rejects an unfired one. -/
def beginRoot (hooks : Hooks) (ctx : Ctx) (start : ElementId) (trigger : StartTrigger) (state : State) : Outcome :=
  match ctx.program.rootStart? start with
  | none => .error (.rejected "no-start-event")
  | some payload =>
    if payload.envelope.asyncBefore then standRoot hooks ctx start payload trigger state
    else do begin hooks ctx { element := start, scope := State.root } (← openRootStart hooks ctx payload trigger state)

end Kernel.Step
