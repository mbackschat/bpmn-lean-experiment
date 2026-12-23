module

public import Kernel.Proofs.Concurrency.Contained
public import Kernel.Proofs.Concurrency.Answers

/-! # Proofs: the agreement statement needs one schedule only (P6)

`closuresAgree_of_general`: if a commit of the general schedule (`Schedules.general`) fixes what the general schedule does
(`GeneralAgrees`), it fixes what both compared schedules do, so `Agreement.ClosuresAgree` holds. What is left of K5b's stage
one is `GeneralAgrees`: a statement about one relation, with no second schedule in it. Nothing executable imports this
module.
-/

public section

namespace Kernel.Proofs.Concurrency.Agreement

open Kernel Kernel.Laws.State Kernel.Laws.Step Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Metered
  Kernel.Proofs.Concurrency.Schedules

/-- **What is left to prove**: from where an attempted input's closure begins, a commit of the general schedule makes the
general schedule agree with it. -/
@[expose] def GeneralAgrees (hooks : Hooks) (domain : Program → Prop) (good : Program → State → Prop) : Prop :=
  ∀ (program : Program) (before : Option State) (input : Input) (clocked start : State), domain program →
    (∀ state, before = some state → good program state) → inputOpening hooks program before input = .ok (clocked, start) →
    ∀ (trace : List Action) (settled : State × Step.RunLog) (left : State),
      MRuns hooks (general (closureCtx hooks program input)) (Metered.initial (closureCtx hooks program input) start) trace (.ok settled) →
      closing program clocked (.ok settled) = .ok left →
      Agrees hooks program (closureCtx hooks program input) clocked start left (general (closureCtx hooks program input))

/-- A schedule whose runs the general one contains agrees where the general one does. -/
theorem Agrees.of_carries {hooks : Hooks} {program : Program} {ctx : Ctx} {clocked start left : State} {S G : Sched}
    {R : Metered → Metered → Prop} (carries : Carries hooks S G R) (related : R (Metered.initial ctx start) (Metered.initial ctx start))
    (agrees : Agrees hooks program ctx clocked start left G) : Agrees hooks program ctx clocked start left S where
  succeeds trace m failure reach fails := by
    obtain ⟨n, reach', last⟩ := carries.reaches reach related
    exact agrees.succeeds _ _ _ reach' (carries.fails last fails)
  fuelled trace m reach stops := by
    obtain ⟨n, reach', last⟩ := carries.reaches reach related
    have fuel := agrees.fuelled _ _ reach' (carries.stops last stops)
    rw [show n = _ from carries.same last] at fuel
    exact fuel
  same trace settled run := agrees.same trace settled (carries.runs related run)

/-- Where an input's closure begins, every queued key is one of the input's own signals or a group root, since a state at
rest queues none. -/
theorem inputOpening_keyed {hooks : Hooks} {hookWrites : PipelineWrites} {program : Program} {before : Option State}
    {input : Input} {clocked start : State} (contract : HookContract hooks hookWrites WellFormed) (phases : ClosurePhases WellFormed)
    (facts : StateFacts) (pipeline : PipelineKeeps hooks WellFormed) (framing : Framing hooks hookWrites WellFormed)
    (rests : ∀ state, before = some state → AtRest hooks program state)
    (initial : ∀ instanceId variables businessKey, WellFormed program (State.initial instanceId variables businessKey) ∧
      Between ((State.initial instanceId variables businessKey).queueBatch (.ofRoot .seed)))
    (opened : inputOpening hooks program before input = .ok (clocked, start)) : Keyed start := by
  obtain ⟨_, _, _, began⟩ := inputOpening_began (hookWrites := hookWrites) phases facts framing rests initial opened
  intro key signal queued
  rcases microStep_signals contract phases pipeline framing (fun _ _ held => held) began.formed began.between began.byBody
    began.stepped key (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [queued]; rfl)) with old | ⟨index, own⟩ | grouped
  · rw [began.unsignalled] at old
    exact absurd old Std.ExtTreeMap.not_mem_empty
  · exact .inr ⟨_, index, own⟩
  · exact .inl grouped

/-- **One schedule is enough**: agreement of the general schedule is agreement of the kernel's order and of every order of
the enabled units. -/
theorem closuresAgree_of_general {hooks : Hooks} {hookWrites : PipelineWrites} {domain : Program → Prop}
    {good : Program → State → Prop} (contract : HookContract hooks hookWrites WellFormed) (phases : ClosurePhases WellFormed)
    (facts : StateFacts) (pipeline : PipelineKeeps hooks WellFormed) (framing : Framing hooks hookWrites WellFormed)
    (rests : ∀ program state, good program state → AtRest hooks program state)
    (initial : ∀ program instanceId variables businessKey, WellFormed program (State.initial instanceId variables businessKey) ∧
      Between ((State.initial instanceId variables businessKey).queueBatch (.ofRoot .seed)))
    (invariant : ∀ program, domain program → program.options.branchSchedule = .orderInvariant)
    (agrees : GeneralAgrees hooks domain good) : ClosuresAgree hooks domain good := by
  intro program before input clocked start stage held opened schedule schedule' claimed claimed' trace settled left run closed
  have ordered := invariant program stage
  have same : (closureCtx hooks program input).program = program := inputCtx_program
  have begun := (inputOpening_settles contract phases facts pipeline framing (fun _ named => rests _ _ (held _ named)) (initial program) opened).1
  have keyed := inputOpening_keyed contract phases facts pipeline framing (fun _ named => rests _ _ (held _ named)) (initial program) opened
  have kernel := kernel_carries (ctx := closureCtx hooks program input) contract phases facts pipeline framing (fun _ _ holds => holds)
    (by rw [same]; exact ordered) (fun _ _ => settleCtx_orderInvariant ordered)
  have start_ : Ordered WellFormed (closureCtx hooks program input) (Metered.initial (closureCtx hooks program input) start)
      (Metered.initial (closureCtx hooks program input) start) :=
    ⟨rfl, by rw [same]; exact phases.unreport _ _ begun.1, ⟨begun.2.untabled, begun.2.seed, begun.2.seeded⟩, keyed, whole_none _⟩
  have contained : MRuns hooks (general (closureCtx hooks program input)) (Metered.initial (closureCtx hooks program input) start)
      trace (.ok settled) := by
    rcases claimed with rfl | rfl
    · exact any_general run
    · exact kernel.runs start_ run
  have general_ := agrees program before input clocked start stage held opened trace settled left contained closed
  rcases claimed' with rfl | rfl
  · exact general_.of_carries (any_carries hooks _) ⟨rfl, .inl rfl⟩
  · exact general_.of_carries kernel start_

end Kernel.Proofs.Concurrency.Agreement
