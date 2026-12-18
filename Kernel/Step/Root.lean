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
`chooseStart` rejects an unfired one. Before a start that begins, the process's start listeners run
(`Hooks.processListen`, R-18, `PvmAtomicOperationProcessStart.java:41-43`), then the root's Conditional starts are
evaluated, their writes included (`Hooks.evaluateRoot`, R-69), and a firing that interrupts the root leaves the start
Event unbegun, as CIB dispatches the delayed variable events before it starts the start activity
(`PvmAtomicOperationProcessStart.java:67`, `:75`). -/
def beginRoot (hooks : Hooks) (ctx : Ctx) (start : ElementId) (trigger : StartTrigger) (state : State) : Outcome :=
  match ctx.program.rootStart? start with
  | none => .error (.rejected "no-start-event")
  | some payload =>
    if payload.envelope.asyncBefore then standRoot hooks ctx start payload trigger state
    else do
      let opened ← openRootStart hooks ctx payload trigger state
      let heard ← hooks.processListen ctx .start opened
      let (evaluated, interrupted) ← hooks.evaluateRoot ctx (heard.writes.drop heard.draft.offered) heard
      let marked := markOffered .ran heard evaluated
      if interrupted then .ok marked else begin hooks ctx { element := start, scope := State.root } marked

end Kernel.Step
