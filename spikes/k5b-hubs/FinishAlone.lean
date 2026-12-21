module

public import Kernel.Laws.MultiInstance
public import Kernel.Proofs.Step.Contract
import all Kernel.Feature.MultiInstance

/-! Scratch (K5b hubs calibration, task 1): the owner-local halves of "the Multi-Instance finish root stands alone".
Multi-Instance's half: under `multiInstanceCounters = none` (what `standards_of_admit` gives under `orderInvariant`), a
committed `instanceCompleted`, `instanceEnded` or `completeBody` that queues the body's finish queues it and nothing else.
Step's half: the completion pipeline's phases `leave`, `writeOutputs` and `completed` queue no signal, from the
`PipelineFrame` the hook contract already gives each (their registered write sets hold no signal part). What neither half
gives is the conclude's offers and releases and `listen`'s untriggered signals: see the calibration report. -/

@[expose] public section

namespace K5bHubs.FinishAlone

open Kernel

/-- `sig` completes some occurrence by its outgoing flows, outward: the shape of a body's finish. -/
def FinishShape (sig : Signal) : Prop := ∃ o outputs, sig = .complete o .outgoing outputs .outward

/-- What a Multi-Instance completion hook appends to the running batch: nothing, one finish and nothing else, or what
beginning the next instances appends (`generate`), which queues no finish. -/
def Appended (before after : State) : Prop :=
  after.batchSignals = before.batchSignals ∨ (∃ sig, after.batchSignals = before.batchSignals ++ [sig] ∧ FinishShape sig) ∨
    ∃ ctx loop items run priorities mid, after = Feature.MultiInstance.generate ctx loop items run priorities mid ∧
      mid.batchSignals = before.batchSignals

theorem counters_none {ctx : Ctx} (none_ : ctx.program.options.multiInstanceCounters = .none) (counts : List (String × Nat)) :
    Feature.MultiInstance.counterLocals ctx counts = [] := by
  unfold Feature.MultiInstance.counterLocals
  rw [none_]

theorem finish_appends (ctx : Ctx) (loop : MultiInstance) (run : MultiInstanceRun) (state : State) :
    ∃ sig, (Feature.MultiInstance.finish ctx loop run state).batchSignals = state.batchSignals ++ [sig] ∧ FinishShape sig := by
  unfold Feature.MultiInstance.finish
  rw [Laws.State.signal_eq]
  exact ⟨_, rfl, _, _, rfl⟩

theorem setRun_signals (state : State) (run : MultiInstanceRun) :
    (Feature.MultiInstance.setRun state run).batchSignals = state.batchSignals := by
  unfold Feature.MultiInstance.setRun
  rfl

theorem recordWrites_signals (state : State) (facts : List WriteFact) : (state.recordWrites facts).batchSignals = state.batchSignals := by
  rw [Laws.State.recordWrites_eq]

/-- **Multi-Instance's half for a counted instance**: without counter locals, `countInstance` appends one finish and
nothing else, or begins the next instances. -/
theorem countInstance_appended {ctx : Ctx} (none_ : ctx.program.options.multiInstanceCounters = .none) {loop : MultiInstance}
    {run : MultiInstanceRun} {index : Nat} {scope : ScopeOccurrenceId} {writes : List (String × Value)} {state after : State}
    (ran : Feature.MultiInstance.countInstance ctx loop run index scope writes state = .ok after) : Appended state after := by
  unfold Feature.MultiInstance.countInstance at ran
  simp only [counters_none none_, bind, Except.bind] at ran
  repeat' split at ran
  all_goals first
    | (cases ran; done)
    | (cases ran
       obtain ⟨sig, made, shape⟩ := finish_appends ctx loop _ _
       exact .inr (.inl ⟨sig, by rw [made, setRun_signals, Laws.State.leaveScope_signals], shape⟩))
    | (cases ran
       exact .inr (.inr ⟨_, _, _, _, _, _, rfl, by rw [recordWrites_signals, setRun_signals, Laws.State.leaveScope_signals]⟩))

/-- **Multi-Instance's half for an instance raised away**: `instanceEnded` appends one finish and nothing else, or
begins the next instances. -/
theorem instanceEnded_appended {ctx : Ctx} {body : OccurrenceId} {occurrence : Occurrence} {state after : State}
    (ran : Feature.MultiInstance.instanceEnded ctx body occurrence state = .ok after) : Appended state after := by
  unfold Feature.MultiInstance.instanceEnded at ran
  simp only [bind, Except.bind] at ran
  repeat' split at ran
  all_goals first
    | (cases ran; done)
    | (cases ran
       obtain ⟨sig, made, shape⟩ := finish_appends ctx _ _ _
       exact .inr (.inl ⟨sig, by rw [made, setRun_signals, Laws.State.leaveScope_signals], shape⟩))
    | (cases ran
       exact .inr (.inr ⟨_, _, _, _, _, _, rfl, by rw [recordWrites_signals, setRun_signals, Laws.State.leaveScope_signals]⟩))

/-- **Multi-Instance's half for `Hooks.instanceCompleted`**: counted at once or at its `asyncAfter` job's anchor
(`countInstance_appended`), or its job stood, which queues nothing; an `.interrupted` completion only checks the
instance (`countOrCheck`) or skips its job, and leaves the state as it was. -/
theorem instanceCompleted_appended {ctx : Ctx} (none_ : ctx.program.options.multiInstanceCounters = .none) {body : OccurrenceId}
    {occurrence : Occurrence} {writes : List (String × Value)} {completion : InstanceCompletion} {state after : State}
    (ran : Feature.MultiInstance.instanceCompleted ctx body occurrence writes completion state = .ok after) : Appended state after := by
  unfold Feature.MultiInstance.instanceCompleted Feature.MultiInstance.countOrCheck at ran
  simp only [bind, Except.bind, Functor.map, Except.map] at ran
  repeat' split at ran
  all_goals first
    | (cases ran; done)
    | (cases ran; exact .inl rfl)
    | exact countInstance_appended none_ ran
    | (cases ran
       refine .inl ?_
       rw [Laws.MultiInstance.stand_eq, (Laws.State.openInstanceAfterJob_kept _ _ _ _ _ _).2.2.2, setRun_signals])

/-- **Multi-Instance's half for an idle body**: `completeBody` appends its finish alone. -/
theorem completeBody_appended {ctx : Ctx} {header : Header} {envelope : Envelope} {loop : MultiInstance} {occurrence : Occurrence}
    {state after : State} (ran : Feature.MultiInstance.completeBody ctx header envelope loop occurrence state = .ok after) :
    Appended state after := by
  unfold Feature.MultiInstance.completeBody at ran
  split at ran
  · cases ran
  · cases ran
    exact .inr (.inl (finish_appends ctx loop _ _))

/-! ## Step's half: the pipeline phases between the closing and the continuation -/

/-- The registered completion phases' write set holds no signal part. -/
theorem registered_unsignalled : Laws.State.Part.batchSignals ∉ Proofs.Step.registeredWrites.parts := by decide +kernel

/-- A pipeline phase that keeps its frame under a write set with no signal part queues no signal. -/
theorem frame_signals {writes : Laws.Step.PipelineWrites} {before after : State} (frame : Laws.Step.PipelineFrame writes before after)
    (unsignalled : Laws.State.Part.batchSignals ∉ writes.parts) : after.batchSignals = before.batchSignals :=
  frame.within .batchSignals unsignalled

/-- **Step's half**: under the registered hooks' contract for any invariant, `leave`, `writeOutputs` and `completed` queue
no signal; `listen`'s contract allows untriggered signals (`StagesKept.signals`), so it is not covered here. -/
theorem phases_unsignalled {inv : Program → State → Prop}
    (contract : Laws.Step.HookContract Registry.hooks Proofs.Step.registeredWrites inv) {ctx : Ctx} {state after : State} :
    (∀ occurrence, inv ctx.program state → occurrence ∈ state.occurrences → Registry.hooks.leave ctx occurrence state = .ok after →
      after.batchSignals = state.batchSignals) ∧
    (∀ scope writes writer, inv ctx.program state → Laws.Step.ScopeStands state scope →
      Registry.hooks.writeOutputs ctx scope writes writer state = .ok after → after.batchSignals = state.batchSignals) ∧
    (∀ occurrence, inv ctx.program state → occurrence ∈ state.occurrences → Registry.hooks.completed ctx occurrence state = .ok after →
      after.batchSignals = state.batchSignals) :=
  ⟨fun occurrence holds member ran => frame_signals (contract.leave ctx occurrence state after holds member ran).2.1 registered_unsignalled,
   fun scope writes writer holds stands ran =>
     frame_signals (contract.writeOutputs ctx scope writes writer state after holds stands ran).2 registered_unsignalled,
   fun occurrence holds member ran => frame_signals (contract.completed ctx occurrence state after holds member ran).2 registered_unsignalled⟩

end K5bHubs.FinishAlone
