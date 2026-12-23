module

public import Kernel.Step.Jobs
public import Kernel.Laws.State.Crossing
import all Kernel.Step.Jobs
import Kernel.Laws.State

/-! # Laws of the step function: job failures

What `Kernel.Step.Jobs` does to an outcome, read from its bodies: a transaction boundary (`Step.deferred`), a job's or
a Timer's firing (`Step.jobRun`) and an effect result's continuation (`Step.effectContinuation`) pass a committed
outcome, a rejection and an invariant failure through. This is the one module that sees `Kernel.Step.Jobs`' bodies
([module table](../../../docs/kernel/ARCHITECTURE-SPEC.md#modules-and-build-shape)); `Kernel.Laws.Step` composes these
facts with `Kernel.Step`'s bodies. Nothing executable imports this module.
-/

public section

namespace Kernel.Laws.Step

open Kernel Kernel.Step

/-- No rejection and no invariant failure has an element (`Step.locate`). -/
@[simp] theorem locate_rejected (element : Option ElementId) (code : String) (stale : Bool) :
    locate element (.rejected code stale) = .rejected code stale := by cases element <;> simp [locate, failsJob?]
@[simp] theorem locate_invariant (element : Option ElementId) (code : String) :
    locate element (.semanticFailure .invariant code) = .semanticFailure .invariant code := by
  cases element <;> simp [locate, failsJob?]
@[simp] theorem locate_unsupported (element : Option ElementId) (code : String) :
    locate element (.unsupported code) = .unsupported code := by cases element <;> simp [locate, failsJob?]

/-- A committed outcome passes a transaction boundary unchanged. -/
theorem deferred_pass {program : Program} {state after : State} : deferred program state (.ok after) = .ok after := by
  simp [deferred]

/-- A transaction boundary changes only a failure: a committed outcome passes through it. -/
theorem deferred_ok {program : Program} {state after : State} {outcome : Outcome}
    (ran : deferred program state outcome = .ok after) : outcome = .ok after := by
  unfold deferred at ran
  split at ran <;> (try split at ran) <;> simp_all

/-- A rejection passes a transaction boundary unchanged. -/
theorem deferred_rejected {program : Program} {state : State} {code : String} :
    deferred program state (.error (.rejected code)) = .error (.rejected code) := by
  simp [deferred, jobFailure?, failsJob?]

/-- An invariant failure passes a transaction boundary unchanged, crossed or not: never CIB-EXT-0027's limitation (#148). -/
theorem deferred_invariant {program : Program} {state : State} {code : String} :
    deferred program state (.error (.semanticFailure .invariant code)) = .error (.semanticFailure .invariant code) := by
  simp [deferred, jobFailure?, failsJob?]

/-- In a program with no mark no job stands for, every outcome passes a transaction boundary unchanged: under
`orderInvariant` that is every admitted program (`Laws.AdmissionRegistry.unmarked_of_admit`), so whether an input's
closure fails there reads no run order (T53). -/
theorem deferred_unmarked {program : Program} (unmarked : Laws.State.Unmarked program) (state : State)
    (outcome : Outcome) : deferred program state outcome = outcome := by
  unfold deferred
  split <;> simp [Laws.State.crossed_unmarked unmarked]

/-- A committed effect result committed the continuation of the result it reports, or of the technical failure
`Step.effectContinuation` substitutes. -/
theorem effectContinuation_ok {ctx : Ctx} {data : EffectInput} {run : EffectInput → Outcome} {after : State}
    (ran : effectContinuation ctx data run = .ok after) : ∃ reported, run reported = .ok after := by
  unfold effectContinuation at ran
  split at ran
  · split at ran
    · split at ran
      · exact ⟨_, ran⟩
      · cases ran
    · cases ran
  · exact ⟨data, by simp_all⟩

/-! ## Rejections

The body facts behind `Kernel.Laws.Step.Inputs.step_unknown`: a timer firing and an effect result pass a rejection
through. -/

theorem rejected_effectContinuation {ctx : Ctx} {data : EffectInput} {run : EffectInput → Outcome}
    (rejected : ∀ reported : EffectInput, reported.occurrence = data.occurrence → ∃ code, run reported = .error (.rejected code)) :
    ∃ code, effectContinuation ctx data run = .error (.rejected code) := by
  obtain ⟨code, same⟩ := rejected data rfl
  refine ⟨code, ?_⟩
  unfold effectContinuation
  rw [same]
  simp [jobFailure?, failsJob?]

/-- Where a failed continuation is rolled back, a job's firing is its run's outcome. -/
theorem jobRun_rolledBack (outcome : Outcome) (fail : Option ElementId → String → Outcome) :
    jobRun .rolledBack outcome fail = outcome := by
  unfold jobRun; cases outcome <;> rfl

/-- Where a failed continuation is rolled back, an effect result runs once, as it was reported. -/
theorem effectContinuation_rolledBack {ctx : Ctx} (rolled : ctx.program.options.continuationFailure = .rolledBack)
    (data : EffectInput) (run : EffectInput → Outcome) : effectContinuation ctx data run = run data := by
  unfold effectContinuation failsEffect
  rw [rolled]
  cases run data with
  | ok => rfl
  | error halt => dsimp only; split <;> simp

/-- A committed job firing committed its run's outcome or its failure (`Step.jobRun`). -/
theorem jobRun_ok {failure : ContinuationFailure} {outcome : Outcome} {fail : Option ElementId → String → Outcome} {after : State}
    (ran : jobRun failure outcome fail = .ok after) : outcome = .ok after ∨ ∃ element code, fail element code = .ok after := by
  unfold jobRun at ran
  split at ran
  · split at ran
    · exact .inr ⟨_, _, ran⟩
    · exact .inl ran
  all_goals exact .inl ran

theorem rejected_jobRun {failure : ContinuationFailure} {outcome : Outcome} {fail : Option ElementId → String → Outcome}
    (rejected : ∃ code, outcome = .error (.rejected code)) : ∃ code, jobRun failure outcome fail = .error (.rejected code) := by
  obtain ⟨code, same⟩ := rejected
  exact ⟨code, by subst same; cases failure <;> simp [jobRun, jobFailure?, failsJob?]⟩

/-- A committed job failure set the retries of the open job or Timer item the firing addresses (`Hooks.setJobRetries`). -/
theorem jobFailure_ok {hooks : Hooks} {ctx : Ctx} {data : TimerInput} {element : Option ElementId} {code : String}
    {state after : State}
    (ran : jobFailure hooks ctx data element code state = .ok after) :
    ∃ item retries failed, ((∃ job, itemDetail? ctx state data.occurrence (·.job) = some (item, job)) ∨
      ∃ timer, itemDetail? ctx state data.occurrence (·.timer) = some (item, timer)) ∧
      hooks.setJobRetries ctx item retries failed state = .ok after := by
  unfold jobFailure at ran
  split at ran
  · simp only [bind, Except.bind] at ran
    split at ran
    · cases ran
    · split at ran
      · cases ran
      · exact ⟨_, _, _, .inl ⟨_, ‹_›⟩, ran⟩
  · simp only [bind, Except.bind] at ran
    split at ran
    · cases ran
    · split at ran
      · cases ran
      · exact ⟨_, _, _, .inr ⟨_, ‹_›⟩, ran⟩
  · simp at ran

end Kernel.Laws.Step
