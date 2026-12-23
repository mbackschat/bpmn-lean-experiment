module

public import Kernel.Proofs.Concurrency.Agreement
public import Kernel.Proofs.Concurrency.MeteredRuns
public import Kernel.Laws.Step.Commits

/-! # Proofs: `Step.step` answers under its own schedule (P6)

`step_answers`: for hooks that keep their contract, what `Step.step` returns on a state at rest is exactly what the
agreement statements call the input's answer under the kernel's schedule (`Agreement.Answers` at `Metered.kernelSched`).
So `Agreement.inputs_agree` and `Agreement.histories_agree` speak of the kernel itself. Nothing executable imports this
module.
-/

public section

namespace Kernel.Proofs.Concurrency.Agreement

open Kernel Kernel.Laws.State Kernel.Laws.Step Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Metered

variable {hooks : Hooks} {hookWrites : PipelineWrites} {program : Program} {before : Option State} {input : Input}
  {clocked start : State}

/-- **What an input's own micro-step runs from**: a well-formed state between two micro-steps that queues nothing, by a body
that keeps every invariant the hooks and phases keep. -/
structure Began (hooks : Hooks) (hookWrites : PipelineWrites) (ctx : Ctx) (clocked start : State) (cause : Cause)
    (element : Option ElementId) (body : State → Outcome) : Prop where
  formed : WellFormed ctx.program clocked
  between : Between clocked
  unqueued : clocked.queuedTokens = ∅ ∧ clocked.transitions = ∅ ∧ IdleTracked clocked
  unsignalled : clocked.queuedSignals = ∅
  seeded : Seeded hooks ctx clocked
  byBody : ∀ {pick : Pick} (keep : Program → State → Prop), HookContract hooks hookWrites keep → BodyPhases keep pick →
    keep ctx.program { clocked with issuing := .ofRoot .input, issueNext := 0 } →
    ∀ next, body { clocked with issuing := .ofRoot .input, issueNext := 0 } = .ok next → keep ctx.program next
  stepped : Step.microStep hooks ctx (.ofRoot .input) cause element State.root body clocked = .ok start

theorem inputOpening_began (phases : ClosurePhases WellFormed) (facts : StateFacts) (framing : Framing hooks hookWrites WellFormed)
    (rests : ∀ state, before = some state → AtRest hooks program state)
    (initial : ∀ instanceId variables businessKey, WellFormed program (State.initial instanceId variables businessKey) ∧
      Between ((State.initial instanceId variables businessKey).queueBatch (.ofRoot .seed)))
    (opened : inputOpening hooks program before input = .ok (clocked, start)) :
    ∃ cause element body, Began hooks hookWrites (inputCtx hooks program before input) clocked start cause element body := by
  have same : ∀ before, (inputCtx hooks program before input).program = program := fun _ => inputCtx_program
  cases inputOpening_ok opened with
  | @start payload fired element _ _ admitted chosen advanced stepped =>
    have started : WellFormed (inputCtx hooks program none (.start payload)).program clocked := by
      rw [same]
      exact advanceClock_keeps phases.toBodyPhases (phases.queueBatch _ _ _ _ (groupsRoots_none _)
        (groupsQueued_initial _ _ _) (Journalled.seed _) (initial _ _ _).1) advanced
    refine ⟨_, _, _, started, advanceClock_between (initial _ _ _).2 advanced, initial_unqueued advanced, ?_,
      initial_seeded advanced, fun _ keeps keepPhases kept _ begun => beginRoot_keeps keeps keepPhases facts kept begun, stepped⟩
    rcases advanceClock_ok advanced with rfl | ⟨_, rfl⟩ <;>
      simp [queueBatch_grouped_eq, initial_eq]
  | @running before _ _ _ transition running runs advanced stepped =>
    have rest := rests _ rfl
    have first := reset_inputStart rest.committed rest.rested advanced
    exact ⟨_, _, _, by rw [same]; exact advanceClock_keeps phases.toBodyPhases (reset_wellFormed rest.formed rest.committed) advanced,
      advanceClock_between (reset_between rest.committed) advanced, reset_unqueued rest.committed advanced,
      by rcases advanceClock_ok advanced with rfl | ⟨_, rfl⟩ <;> exact rest.committed.unsignalled,
      rested_seeded framing.offers (same _) (tagged_of_covers rest.formed.parkedIndexed) rest.committed.keyed running
        rest.rested advanced,
      fun _ keeps keepPhases kept _ transitioned => transition_keeps keeps keepPhases runs kept first transitioned, stepped⟩

/-- Where an input's closure begins is well-formed and between two micro-steps, and the kernel's settling from there is
`Step.settle` at the program's bounds. -/
theorem inputOpening_settles (contract : HookContract hooks hookWrites WellFormed) (phases : ClosurePhases WellFormed)
    (facts : StateFacts) (pipeline : PipelineKeeps hooks WellFormed) (framing : Framing hooks hookWrites WellFormed)
    (rests : ∀ state, before = some state → AtRest hooks program state)
    (initial : ∀ instanceId variables businessKey, WellFormed program (State.initial instanceId variables businessKey) ∧
      Between ((State.initial instanceId variables businessKey).queueBatch (.ofRoot .seed)))
    (opened : inputOpening hooks program before input = .ok (clocked, start)) :
    (WellFormed program start ∧ Between start) ∧
      settling hooks (inputCtx hooks program before input) clocked start =
        Step.settle hooks (inputCtx hooks program before input) (Step.closureBound (inputCtx hooks program before input))
          (Step.closureWorkBound (inputCtx hooks program before input)) (Step.RunLog.record {} (.ofRoot .input)) [] start := by
  obtain ⟨_, _, _, began⟩ := inputOpening_began (hookWrites := hookWrites) phases facts framing rests initial opened
  have moved := microStep_carries contract phases pipeline framing (fun _ _ held => held) began.formed began.between began.byBody
    began.stepped
  rw [inputCtx_program] at moved
  exact ⟨moved, settleFrom_settle contract phases facts pipeline framing (fun _ _ held => held) began.formed began.between
    began.unqueued began.seeded began.byBody began.stepped⟩

/-- **`Step.step` answers under its own schedule**, and gives the only answer there is under it. -/
theorem step_answers (contract : HookContract hooks hookWrites WellFormed) (phases : ClosurePhases WellFormed)
    (facts : StateFacts) (pipeline : PipelineKeeps hooks WellFormed) (framing : Framing hooks hookWrites WellFormed)
    (rests : ∀ state, before = some state → AtRest hooks program state)
    (initial : ∀ instanceId variables businessKey, WellFormed program (State.initial instanceId variables businessKey) ∧
      Between ((State.initial instanceId variables businessKey).queueBatch (.ofRoot .seed)))
    (invariant : program.options.branchSchedule = .orderInvariant) (rolled : program.options.continuationFailure = .rolledBack)
    {outcome : Outcome} : Step.step hooks program before input = outcome ↔
      ∃ trace, Answers hooks program before input (kernelSched (closureCtx hooks program input)) trace outcome := by
  have settles : ∀ {clocked start}, inputOpening hooks program before input = .ok (clocked, start) → ∀ settled,
      settling hooks (inputCtx hooks program before input) clocked start = settled ↔
        ∃ trace, MRuns hooks (kernelSched (closureCtx hooks program input)) (Metered.initial (closureCtx hooks program input) start)
          trace settled := fun opened settled => by
    rw [(inputOpening_settles contract phases facts pipeline framing rests initial opened).2, inputCtx_orderInvariant invariant]
    exact settle_metered hooks _ _ _ _ _ settled
  rw [step_opening rolled]
  cases opened : inputOpening hooks program before input with
  | error failure =>
    refine ⟨fun ran => by cases ran; exact ⟨_, .refused opened⟩, fun ⟨_, answers⟩ => ?_⟩
    cases answers with
    | refused refused => rw [opened] at refused; cases refused; rfl
    | settled ran => rw [opened] at ran; cases ran
  | ok pair =>
    obtain ⟨clocked, start⟩ := pair
    refine ⟨fun ran => ?_, fun ⟨_, answers⟩ => ?_⟩
    · obtain ⟨trace, run⟩ := (settles opened _).mp rfl
      subst ran
      exact ⟨_, .settled opened run⟩
    · cases answers with
      | refused refused => rw [opened] at refused; cases refused
      | settled ran run =>
        rw [opened] at ran
        cases ran
        have settled := (settles opened _).mpr ⟨_, run⟩
        exact congrArg (closing program clocked) settled

end Kernel.Proofs.Concurrency.Agreement
