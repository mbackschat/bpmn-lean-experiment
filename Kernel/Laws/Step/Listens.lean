module

public import Kernel.Laws.Step.Begin
public import Kernel.Laws.State

/-! # Laws of the step function: a completion's end listeners

What `Step.complete` does with what its end listeners did (`Hooks.listen`): where one raised the completion ends
(`ListensOut`); otherwise it goes on from their writes, offered to the open Conditionals first (`ListensThrough`), and
either keeps an invariant the hooks' contract keeps, with the begin's frame and every item hung where it was. Nothing
executable imports this module.
-/

public section

namespace Kernel.Laws.Step

open Kernel Kernel.Step

section Listens

variable {hooks : Hooks} {hookWrites : PipelineWrites} {inv : Program → State → Prop}

/-- A begin's offer of its writes keeps `inv` and the begin's frame. -/
theorem offerBegun_keeps {src : Program → State → Prop} (contract : HookContract hooks hookWrites inv src)
    (offers : ∀ program state count, inv program state → inv program { state with draft := { state.draft with offered := count } })
    {ctx : Ctx} {state after : State} (holds : inv ctx.program state) (ran : offerBegun hooks ctx state = .ok after) :
    inv ctx.program after ∧ BeginFrame state after := by
  obtain ⟨written, wrote, rfl⟩ := offerBegun_ok ran
  exact ⟨offers _ _ state.writes.length (contract.written _ _ _ _ holds wrote),
    (contract.writtenFrame _ _ _ _ wrote).trans
      (BeginFrame.of_eqs rfl rfl rfl rfl rfl rfl rfl (Laws.State.instanceOf_congr rfl rfl) rfl rfl)⟩

/-- What the end listeners do keeps `inv` where they end the completion (`ListensOut`). -/
theorem listensOut_keeps {src : Program → State → Prop} (contract : HookContract hooks hookWrites inv src)
    (offers : ∀ program state count, inv program state → inv program { state with draft := { state.draft with offered := count } })
    {ctx : Ctx} {occurrence : Occurrence} {leave : Leave} {left after : State} (holds : inv ctx.program left)
    (member : occurrence ∈ left.occurrences) (begun : occurrence.begun = true)
    (out : ListensOut hooks ctx occurrence leave left after) : inv ctx.program after := by
  rcases out with raised | ⟨heard, evaluated, rest⟩
  · exact (contract.listen _ _ _ _ _ _ holds member begun raised).1
  obtain ⟨listening, evaluation, rfl⟩ := rest
  obtain ⟨kept, -⟩ := contract.listen _ _ _ _ _ _ holds member begun listening
  rw [markOffered_ran]
  exact offers _ _ _ (contract.evaluateBegun _ _ _ _ _ _ _ _ kept evaluation).1

/-- Where the end listeners let the completion go on (`ListensThrough`), they keep `inv`, the begin's frame and every
item. -/
theorem listensThrough_keeps {src : Program → State → Prop} (contract : HookContract hooks hookWrites inv src)
    (offers : ∀ program state count, inv program state → inv program { state with draft := { state.draft with offered := count } })
    {ctx : Ctx} {occurrence : Occurrence} {leave : Leave} {left offered : State} (holds : inv ctx.program left)
    (member : occurrence ∈ left.occurrences) (begun : occurrence.begun = true)
    (through : ListensThrough hooks ctx occurrence leave left offered) :
    inv ctx.program offered ∧ BeginFrame left offered ∧ Hung left offered := by
  rcases through with silent | ⟨heard, evaluated, rest⟩
  · obtain ⟨kept, frame⟩ := contract.listen _ _ _ _ _ _ holds member begun silent
    exact ⟨kept, frame nofun⟩
  obtain ⟨listening, evaluation, rfl⟩ := rest
  obtain ⟨kept, frame⟩ := contract.listen _ _ _ _ _ _ holds member begun listening
  obtain ⟨frame, hung⟩ := frame nofun
  obtain ⟨made, more, moreHung⟩ := contract.evaluateBegun _ _ _ _ _ _ _ _ kept evaluation
  rw [markOffered_ran]
  exact ⟨offers _ _ _ made, (frame.trans more).trans
      (BeginFrame.of_eqs rfl rfl rfl rfl rfl rfl rfl (Laws.State.instanceOf_congr rfl rfl) rfl rfl),
    (hung.trans moreHung).trans (c := { evaluated with draft := _ }) fun item inside => ⟨item, inside, rfl, rfl⟩⟩

end Listens

end Kernel.Laws.Step
