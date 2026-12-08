module

public import Kernel.Step.Commit

/-! # Step: the context

The `Ctx` every hook of a program reads, its queries filled from `Hooks`: the evaluator and the structured-value
constructor, both fixed to the running input's issuer for the input's closure, and the scope role read from the slots.
`Kernel.Step` builds one per input (`issuerContext`), the population per publication, broadcast or evaluation.
-/

public section

namespace Kernel.Step

/-- `Ctx.scopeRole`: read from the slots, since the occurrences that ended there may be gone when an event arrives. -/
def scopeRole (state : State) (scope : ScopeOccurrenceId) : ScopeRole :=
  let ownedByInstance := (((state.scopeOf? scope).bind (·.occurrence)).bind state.occurrence?).any fun owner =>
    owner.continuation.body?.isSome
  if state.slots.compensation.held scope then .compensationHandler
  else if ownedByInstance || instanceRunning (fun body => (state.scopeOf? body).bind (·.occurrence))
      state.slots.multiInstanceMap scope then .multiInstanceInstance
  else .ordinary

/-- The context every hook of `program` reads, its queries filled from `hooks`, for an unauthenticated call. -/
def context (hooks : Hooks) (program : Program) : Ctx :=
  { program, evaluate := hooks.evaluate none, construct := hooks.construct none, catches := hooks.catches,
    eventStart := hooks.eventStart, scopeRole }

/-- `context` for a call `issuer` makes with the script `answers` its input carries: the evaluator reads both, so
`Ctx.evaluate` keeps its type and every law over it holds for every issuer and answer set. The one place answers enter
evaluation: it sets them on every context a hook evaluates in, so no hook passes or drops them. -/
def issuerContext (hooks : Hooks) (program : Program) (issuer : Option Issuer) (answers : Answers) : Ctx :=
  { context hooks program with
    issuer
    evaluate := fun reads => hooks.evaluate issuer { reads with answers }
    construct := fun reads => hooks.construct issuer { reads with answers } }

end Kernel.Step
