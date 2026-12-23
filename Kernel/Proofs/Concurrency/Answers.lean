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
  have same : ∀ before, (inputCtx hooks program before input).program = program := fun _ => inputCtx_program
  cases inputOpening_ok opened with
  | @start payload fired element _ _ admitted chosen advanced stepped =>
    have started : WellFormed (inputCtx hooks program none (.start payload)).program clocked := by
      rw [same]
      exact advanceClock_keeps phases.toBodyPhases (phases.queueBatch _ _ _ _ (groupsRoots_none _)
        (groupsQueued_initial _ _ _) (Journalled.seed _) (initial _ _ _).1) advanced
    have between := advanceClock_between (initial _ _ _).2 advanced
    have byBody : ∀ {pick : Pick} (keep : Program → State → Prop), HookContract hooks hookWrites keep → BodyPhases keep pick →
        keep (inputCtx hooks program none (.start payload)).program { clocked with issuing := .ofRoot .input, issueNext := 0 } →
        ∀ next, Step.beginRoot hooks (inputCtx hooks program none (.start payload))
          element payload.trigger { clocked with issuing := .ofRoot .input, issueNext := 0 } =
            .ok next → keep (inputCtx hooks program none (.start payload)).program next :=
      fun _ keeps keepPhases kept _ begun => beginRoot_keeps keeps keepPhases facts kept begun
    have moved := microStep_carries contract phases pipeline framing (fun _ _ held => held) started between byBody stepped
    rw [same] at moved
    exact ⟨moved, settleFrom_settle contract phases facts pipeline framing (fun _ _ held => held) started between
      (initial_unqueued advanced) (initial_seeded advanced) byBody stepped⟩
  | @running before _ _ _ transition running runs advanced stepped =>
    have rest := rests _ rfl
    have started : WellFormed (inputCtx hooks program (some before) input).program clocked := by
      rw [same]
      exact advanceClock_keeps phases.toBodyPhases (reset_wellFormed rest.formed rest.committed) advanced
    have between := advanceClock_between (reset_between rest.committed) advanced
    have first := reset_inputStart rest.committed rest.rested advanced
    have moved := microStep_carries contract phases pipeline framing (fun _ _ held => held) started between
      (fun _ keeps keepPhases kept _ transitioned => transition_keeps keeps keepPhases runs kept first transitioned) stepped
    rw [same] at moved
    exact ⟨moved, settleFrom_settle contract phases facts pipeline framing (fun _ _ held => held) started between
      (reset_unqueued rest.committed advanced)
      (rested_seeded framing.offers (same _) (tagged_of_covers rest.formed.parkedIndexed) rest.committed.keyed running
        rest.rested advanced)
      (fun _ keeps keepPhases kept _ transitioned => transition_keeps keeps keepPhases runs kept first transitioned) stepped⟩

/-- **`Step.step` answers under its own schedule**, and gives the only answer there is under it. -/
theorem step_answers (contract : HookContract hooks hookWrites WellFormed) (phases : ClosurePhases WellFormed)
    (facts : StateFacts) (pipeline : PipelineKeeps hooks WellFormed) (framing : Framing hooks hookWrites WellFormed)
    (rests : ∀ state, before = some state → AtRest hooks program state)
    (initial : ∀ instanceId variables businessKey, WellFormed program (State.initial instanceId variables businessKey) ∧
      Between ((State.initial instanceId variables businessKey).queueBatch (.ofRoot .seed)))
    (invariant : program.options.branchSchedule = .orderInvariant) (rolled : program.options.continuationFailure = .rolledBack)
    {outcome : Outcome} : Step.step hooks program before input = outcome ↔
      Answers hooks program before input (kernelSched (closureCtx hooks program input)) outcome := by
  have settles : ∀ {clocked start}, inputOpening hooks program before input = .ok (clocked, start) → ∀ settled,
      settling hooks (inputCtx hooks program before input) clocked start = settled ↔
        ∃ trace, MRuns hooks (kernelSched (closureCtx hooks program input)) (Metered.initial (closureCtx hooks program input) start)
          trace settled := fun opened settled => by
    rw [(inputOpening_settles contract phases facts pipeline framing rests initial opened).2, inputCtx_orderInvariant invariant]
    exact settle_metered hooks _ _ _ _ _ settled
  rw [step_opening rolled]
  cases opened : inputOpening hooks program before input with
  | error failure =>
    refine ⟨fun ran => by cases ran; exact .refused opened, fun answers => ?_⟩
    cases answers with
    | refused refused => rw [opened] at refused; cases refused; rfl
    | settled ran => rw [opened] at ran; cases ran
  | ok pair =>
    obtain ⟨clocked, start⟩ := pair
    refine ⟨fun ran => ?_, fun answers => ?_⟩
    · obtain ⟨trace, run⟩ := (settles opened _).mp rfl
      subst ran
      exact .settled opened run
    · cases answers with
      | refused refused => rw [opened] at refused; cases refused
      | settled ran run =>
        rw [opened] at ran
        cases ran
        have settled := (settles opened _).mpr ⟨_, run⟩
        exact congrArg (closing program clocked) settled

end Kernel.Proofs.Concurrency.Agreement
