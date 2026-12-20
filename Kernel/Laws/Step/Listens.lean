module

public import Kernel.Laws.Step.Begin
public import Kernel.Laws.State

/-! # Laws of the step function: a completion's end listeners and a flow's take listeners

What `Step.complete` does with what its end listeners did (`Hooks.listen`): where one raised the completion ends
(`ListensOut`); otherwise it goes on from their writes, offered to the open Conditionals first (`ListensThrough`), and
either keeps an invariant the hooks' contract keeps, with the begin's frame and every item hung where it was. A flow's
take (`TookTo`) keeps it as well, and where the arrival goes on the begin's frame. Nothing executable imports this
module.
-/

public section

namespace Kernel.Laws.Step

open Kernel Kernel.Step

section Listens

variable {hooks : Hooks} {hookWrites : PipelineWrites} {inv : Program → State → Prop}

/-- A begin's stage 4a keeps `inv` and the begin's frame, as the first evaluation does (`HookContract.evaluateBegun`). -/
theorem offerEntry_keeps {src : Program → State → Prop} (contract : HookContract hooks hookWrites inv src)
    (offers : ∀ program state count, inv program state → inv program { state with draft := { state.draft with offered := count } })
    {ctx : Ctx} {occurrence : Occurrence} {carried : List WriteEvent} {state after : State} {interrupted : Bool}
    (holds : inv ctx.program state) (ran : offerEntry hooks ctx occurrence carried state = .ok (after, interrupted)) :
    inv ctx.program after ∧ BeginFrame state after := by
  obtain ⟨offered, offering, rfl⟩ := offerEntry_ok ran
  obtain ⟨made, frame, -⟩ := contract.evaluateBegun _ _ _ _ _ _ _ _ holds offering
  exact ⟨offers _ _ _ made, frame.trans (BeginFrame.of_eqs rfl rfl rfl rfl rfl rfl rfl (Laws.State.instanceOf_congr rfl rfl) rfl rfl)⟩

/-- An offer of the writes no stage offered (`Step.offerBegun`) keeps `inv` and the begin's frame. -/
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

/-- A flow's take keeps `inv`, from a state in which the closure took the flow's token (`TakenFlow`), and where the
arrival goes on the begin's frame. -/
theorem tookTo_keeps {src : Program → State → Prop} (contract : HookContract hooks hookWrites inv src)
    (offers : ∀ program state count, inv program state → inv program { state with draft := { state.draft with offered := count } })
    {ctx : Ctx} {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {target : ElementId}
    {state taken : State} {goes : Bool} (holds : inv ctx.program state) (ends : ctx.program.target? flow = some target)
    (present : TakenFlow (inv ctx.program) ctx.program flow scope source state)
    (took : TookTo hooks ctx flow scope source state taken goes) :
    inv ctx.program taken ∧ (goes = true → BeginFrame state taken) := by
  obtain ⟨stands, took⟩ := took
  rcases took with ⟨raised, rfl⟩ | ⟨silent, rfl⟩ | ⟨heard, evaluated, interrupted, ⟨listening, evaluation, rfl, -⟩⟩
  · exact ⟨(contract.take _ _ _ _ _ _ _ _ holds stands ends present raised).1, nofun⟩
  · obtain ⟨kept, frame⟩ := contract.take _ _ _ _ _ _ _ _ holds stands ends present silent
    exact ⟨kept, fun _ => frame nofun⟩
  obtain ⟨kept, frame⟩ := contract.take _ _ _ _ _ _ _ _ holds stands ends present listening
  obtain ⟨made, more⟩ := contract.evaluateTaken _ _ _ _ _ _ kept evaluation
  rw [markOffered_ran]
  exact ⟨offers _ _ _ made, fun _ => ((frame nofun).trans more).trans
    (BeginFrame.of_eqs rfl rfl rfl rfl rfl rfl rfl (Laws.State.instanceOf_congr rfl rfl) rfl rfl)⟩

end Listens

end Kernel.Laws.Step
