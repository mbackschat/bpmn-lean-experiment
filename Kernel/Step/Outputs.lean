module

public import Kernel.Hooks

/-! # Step: resolving a completion's outputs

A completion carries what it writes as `Outputs`: the values its feature resolved, or the output parameters of the
Activity or idle Scope it completes, which `Kernel.Step`'s completion pipeline evaluates as the completion runs
(`resolveOutputs`), so that what the pipeline runs before them is read by them (R-18). This module owns matching on
`Outputs`.
-/

public section

namespace Kernel.Step

/-- What the completing `occurrence` writes as it leaves (`Outputs`), evaluated on the state the completion runs on:
an Activity's output parameters over its frame (`Ctx.activityScope`) behind the values it installed and submitted
(`Ctx.completionOutputs`), an idle Scope's over its own variables, then the chain of its parent they are written into
(`Ctx.outputReads`), a source without a value failing the command (`Ctx.requireMappingsWith`). -/
def resolveOutputs (ctx : Ctx) (occurrence : Occurrence) (outputs : Outputs) (state : State) :
    Except Failure (List (String × Value)) :=
  match outputs with
  | .values writes => .ok writes
  | .activity unconsumed installed values =>
    ctx.completionOutputs state.logicalTimeMs unconsumed
      ((((ctx.program.element? occurrence.element).bind (·.envelope?)).map (·.outputs)).getD [])
      (ctx.activityScope state occurrence.id occurrence.scope) installed values
  | .scope scope =>
    if state.interrupted.contains scope then .ok [] else
    let outer := (((state.scopeOf? scope).bind (·.parent)).map (state.visible ctx.program)).getD []
    ctx.requireMappingsWith (ctx.outputReads state.logicalTimeMs (state.ownVariables scope) [] outer)
      ((((ctx.program.element? occurrence.element).bind (·.envelope?)).map (·.outputs)).getD [])

end Kernel.Step
