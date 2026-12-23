module

public import Kernel.Proofs.Concurrency.Contained
public import Kernel.Proofs.Concurrency.Absence
public import Kernel.Proofs.Concurrency.Answers

/-! # Proofs: what K5b's stage one excludes stays excluded

Every move of the general schedule (`Schedules.general`) is one of the kernel's micro-steps on a queued unit
(`general_moves`), so whatever the hooks keep holds at every point a run of it reaches, the point it stops or fails at
included (`general_carries`). A program that compensates nothing (`Absence.Plain`) therefore holds no compensation run,
queues no compensation and no Cancel raise, and, since a readiness is queued only where its run stands
(`Schedules.conclude_unready`), no readiness either (`excluded_reaches`), from the state an input's closure begins at
(`excluded_opening`) on. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Schedules

open Kernel Kernel.Laws.Step
open Kernel.Proofs.Concurrency.Metered
open Kernel.Laws.State (WellFormed)

variable {hooks : Hooks} {hookWrites : PipelineWrites} {inv base : Program → State → Prop} {ctx : Ctx}

/-- What the general schedule picks stands in the state: a queued signal, a queued token once no signal is queued, or an
idle scope occurrence. -/
theorem enabledFixed_stands {s : State} {d : Option UnitKey} {idle : List ScopeOccurrence} {e : Step.Enabled}
    (member : e ∈ enabledFixed s d idle) :
    match e with
    | .signal unit next _ => s.queuedSignals[unit]? = some next
    | .token unit token => s.queuedTokens[unit]? = some token ∧ Step.firstBreadth s.queuedSignals = none
    | .idle scope => scope ∈ idle := by
  rcases List.mem_append.mp member with offered | first
  · cases e <;> exact mem_enabledUnits offered
  · unfold rootFirst at first
    split at first
    · rename_i found
      split at first
      · rw [List.mem_singleton] at first
        subst first
        exact firstBreadth_mem found
      · cases first
    · cases first

/-- **A move of the general schedule is one micro-step** (`Laws.Step.FireStep`), its reach reports then emptied. -/
theorem general_moves {m m' : Metered} {a : Action} (move : Moves hooks (general ctx) m a m') :
    ∃ key left, FireStep .free hooks ctx key m.state left ∧ m'.state = { left with reporting := [] } := by
  cases move with
  | @unit e key after running empty picked spends ran =>
    refine ⟨key, after, ?_, rfl⟩
    have listed := enabledFixed_stands picked
    cases e with
    | signal =>
      obtain ⟨same, stepped⟩ := runEnabled_signal ran
      subst same
      exact .signal listed stepped
    | token =>
      obtain ⟨same, moved⟩ := runEnabled_token ran
      subst same
      exact .token listed.2 listed.1 moved
    | idle scope =>
      obtain ⟨keyed, stepped⟩ := runEnabled_idle ran
      simp only [idleChecks_eq] at listed
      exact .idle (List.mem_filter.mp listed).1 keyed stepped
  | @join slot later key after running next spends fired => exact ⟨key, after, fireStep_join fired, rfl⟩

/-- What every micro-step and emptying the reach reports keep holds wherever a run of the general schedule is. -/
theorem general_keeps {P : State → Prop} (kept : ∀ key s left, P s → FireStep .free hooks ctx key s left → P left)
    (cleared : ∀ s, P s → P { s with reporting := [] }) {m m' : Metered} {trace : List Action}
    (reach : MReaches hooks (general ctx) m trace m') (holds : P m.state) : P m'.state := by
  induction reach with
  | refl => exact holds
  | step move _ ih =>
    obtain ⟨key, left, stepped, same⟩ := general_moves move
    exact ih (same ▸ cleared _ (kept _ _ _ holds stepped))

/-- **Every point a run of the general schedule reaches keeps `inv`**, whichever unit it picks. -/
theorem general_carries (contract : HookContract hooks hookWrites inv) (phases : ClosurePhases inv) (facts : StateFacts)
    (pipeline : PipelineKeeps hooks inv) (framing : Framing hooks hookWrites base)
    (based : ∀ program s, inv program s → base program s) {m m' : Metered} {trace : List Action}
    (reach : MReaches hooks (general ctx) m trace m') (holds : inv ctx.program m.state) (between : Between m.state) :
    inv ctx.program m'.state ∧ Between m'.state :=
  general_keeps (P := fun s => inv ctx.program s ∧ Between s)
    (fun _ _ _ held stepped => fireStep_carries contract phases facts pipeline framing based held.1 held.2 stepped)
    (fun _ held => ⟨phases.unreport _ _ held.1, held.2.untabled, held.2.seed, held.2.seeded⟩) reach ⟨holds, between⟩

/-- A micro-step after which no compensation run stands queues no readiness (`conclude_unready`). -/
theorem fireStep_unready (contract : HookContract hooks hookWrites inv) (phases : ClosurePhases inv) (facts : StateFacts)
    (pipeline : PipelineKeeps hooks inv) (framing : Framing hooks hookWrites base)
    (based : ∀ program s, inv program s → base program s) {unit : UnitKey} {state after : State}
    (holds : inv ctx.program state) (between : Between state) (unready : Unready state)
    (free : ∀ key, after.slots.compensation.runMap.get? key = none)
    (step : FireStep .free hooks ctx unit state after) : Unready after := by
  obtain ⟨unrun, unseeded⟩ := fireStep_fresh step
  have framed : Framed base { state with issuing := unit, issueNext := 0 } ctx.program
      { state with issuing := unit, issueNext := 0 } :=
    ⟨framing.phases.enterUnit _ _ _ (based _ _ holds) unrun unseeded between, ⟨rfl, rfl⟩, .refl _, .refl _, .refl _⟩
  obtain ⟨mid, _, _, ⟨_, ⟨_, framedMid⟩, concluded⟩⟩ := fireStep_concludes contract phases.toBodyPhases pipeline
    (framing.contract _) (framing.body _) (framing.pipeline _) facts
    (phases.enterUnit _ _ _ holds unrun unseeded between) framed step
  exact conclude_unready framing framedMid unrun concluded unready free

/-- What stage one excludes: no compensation run, no queued compensation or Cancel raise (`Absence.Free`), and no
queued readiness. -/
structure Excluded (s : State) : Prop where
  free : Absence.Free s
  unready : Unready s

/-- **The stage's exclusions hold at every point any schedule reaches** from a state between two micro-steps that has
them, the point a run stops on a bound or fails at included. -/
theorem excluded_reaches (plain : Absence.Plain ctx.program) {m m' : Metered} {trace : List Action}
    (reach : MReaches Registry.hooks (general ctx) m trace m') (holds : WellFormed ctx.program m.state)
    (between : Between m.state) (excluded : Excluded m.state) :
    WellFormed ctx.program m'.state ∧ Between m'.state ∧ Excluded m'.state := by
  have carried := general_keeps
    (P := fun s => (Absence.Held ctx.program s ∧ Between s) ∧ Unready s)
    (fun _ s left held stepped => by
      have next := fireStep_carries Absence.absent_contract Absence.absent_phases.toClosurePhases Proofs.State.stateFacts
        Absence.absent_complete Proofs.Step.registered_framing (fun _ _ kept => kept.1) held.1.1 held.1.2 stepped
      exact ⟨next, fireStep_unready Absence.absent_contract Absence.absent_phases.toClosurePhases Proofs.State.stateFacts
        Absence.absent_complete Proofs.Step.registered_framing (fun _ _ kept => kept.1) held.1.1 held.1.2 held.2
        (fun key => by rw [Std.ExtTreeMap.get?_eq_getElem?]; exact Absence.no_run (next.1.2 plain) key) stepped⟩)
    (fun _ held => ⟨⟨Absence.absent_phases.toClosurePhases.unreport _ _ held.1.1,
      held.1.2.untabled, held.1.2.seed, held.1.2.seeded⟩, held.2⟩)
    reach ⟨⟨⟨holds, fun _ => excluded.free⟩, between⟩, excluded.unready⟩
  exact ⟨carried.1.1.1, carried.1.2, carried.1.1.2 plain, carried.2⟩

/-- An input's own micro-step, whose body keeps every invariant the hooks and phases keep (`Agreement.Began`), queues no
readiness where it leaves no compensation run. -/
theorem began_unready (contract : HookContract hooks hookWrites inv) (phases : ClosurePhases inv)
    (pipeline : PipelineKeeps hooks inv) (framing : Framing hooks hookWrites WellFormed) {clocked start : State}
    {cause : Cause} {element : Option ElementId} {body : State → Outcome} (holds : inv ctx.program clocked)
    (began : Agreement.Began hooks hookWrites ctx clocked start cause element body)
    (free : ∀ key, start.slots.compensation.runMap.get? key = none) : Unready start := by
  obtain ⟨unrun, unseeded, -⟩ := microStep_ok began.stepped
  have framed : Framed WellFormed { clocked with issuing := .ofRoot .input, issueNext := 0 } ctx.program
      { clocked with issuing := .ofRoot .input, issueNext := 0 } :=
    ⟨framing.phases.enterUnit _ _ _ began.formed unrun unseeded began.between, ⟨rfl, rfl⟩, .refl _, .refl _, .refl _⟩
  obtain ⟨mid, ⟨_, framedMid⟩, concluded⟩ := microStep_concludes phases.toBodyPhases pipeline (framing.body _)
    (framing.pipeline _) (fun next ran => ⟨began.byBody _ contract phases.toBodyPhases
      (phases.enterUnit _ _ _ holds unrun unseeded began.between) next ran,
      began.byBody _ (framing.contract _) (framing.body _) framed next ran⟩) began.stepped
  exact conclude_unready framing framedMid unrun concluded
    (fun key _ _ _ found => by rw [began.unsignalled] at found; simp at found) free

/-- **The state an input's closure begins at has the stage's exclusions**, whichever input it is: a start, a command, a
job, an effect's result or any other, from a state at rest that has them. -/
theorem excluded_opening {program : Program} {before : Option State} {input : Input} {clocked start : State}
    (plain : Absence.Plain program)
    (rests : ∀ state, before = some state → AtRest Registry.hooks program state ∧ Absence.Free state)
    (opened : inputOpening Registry.hooks program before input = .ok (clocked, start)) :
    WellFormed program start ∧ Between start ∧ Excluded start := by
  obtain ⟨_, _, _, began⟩ := Agreement.inputOpening_began (hookWrites := Proofs.Step.registeredWrites) Proofs.Step.phases.toClosurePhases
    Proofs.State.stateFacts Proofs.Step.registered_framing (fun state same => (rests state same).1)
    (fun _ _ _ => ⟨Proofs.Step.initial_wellFormed program _ _ _, (Proofs.State.initial_between _ _ _).1⟩) opened
  have clockedFree : Absence.Free clocked := by
    cases inputOpening_ok opened with
    | start admitted chosen advanced stepped =>
      have first := Absence.free_initial
      rcases advanceClock_ok advanced with rfl | ⟨_, rfl⟩ <;>
        exact (first _ _ _).fewer (by rw [Laws.State.queueBatch_grouped_eq])
          fun _ inside => (Laws.State.allSignals_queueBatch _ _ _).subset inside
    | running running runs advanced stepped =>
      rcases advanceClock_ok advanced with rfl | ⟨_, rfl⟩ <;> exact (rests _ rfl).2.same rfl rfl
  have same : (inputCtx Registry.hooks program before input).program = program := inputCtx_program
  have held : Absence.Held (inputCtx Registry.hooks program before input).program clocked := ⟨began.formed, fun _ => clockedFree⟩
  have moved := microStep_carries Absence.absent_contract Absence.absent_phases.toClosurePhases Absence.absent_complete
    Proofs.Step.registered_framing (fun _ _ kept => kept.1) held began.between began.byBody began.stepped
  rw [same] at moved
  have free := moved.1.2 plain
  exact ⟨moved.1.1, moved.2, free, began_unready Absence.absent_contract Absence.absent_phases.toClosurePhases
    Absence.absent_complete Proofs.Step.registered_framing held began
    fun key => by rw [Std.ExtTreeMap.get?_eq_getElem?]; exact Absence.no_run free key⟩

end Kernel.Proofs.Concurrency.Schedules
