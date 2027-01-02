module

public import Kernel.Hooks

/-! # Step: the closure's budget

The bounds an input's closure runs within (CIB-LIM-0016, O-T65): `closureBound` units after the input's own micro-step,
which together scan at most `closureWorkBound` state entries. `Step.settle` and its twins charge both through `spend`,
in front of each unit and nowhere else, so a closure is refused only when a unit would run beyond a bound, never when its
budget is spent but nothing is left to run. None matches a guarded type.
-/

public section

namespace Kernel.Step

/-- The units an input's closure runs at most after the input's own micro-step: its program's `Bounds.closureSteps`
(O-T65). -/
def closureBound (ctx : Ctx) : Nat := ctx.program.options.bounds.closureSteps

/-- The state entries (`State.entryCount`) an input's closure's units may run over together: its program's
`Bounds.closureWork`. -/
def closureWorkBound (ctx : Ctx) : Nat := ctx.program.options.bounds.closureWork

/-- Run a closure's next unit from `state` within its bounds: `more` is the closure after one more unit, `none` once
`closureBound` leaves none, and `work` the state entries its units may still run over, of which the unit's scan of
`state` takes `State.entryCount`; `run` goes on with the closure and the work left. -/
def spend {α β : Type} (more : Option α) (work : Nat) (state : State) (run : α → Nat → Except Failure β) :
    Except Failure β :=
  match more with
  | none => .error (.unsupported "closure-bound") -- dynamic-only(capacity CIB-LIM-0016): a closure's length depends on the run
  | some more =>
    if work < state.entryCount then .error (.unsupported "closure-bound") -- dynamic-only(capacity CIB-LIM-0016): so does its size
    else run more (work - state.entryCount)

end Kernel.Step
