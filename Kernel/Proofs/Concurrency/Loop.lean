module

public import Kernel.Proofs.Concurrency.Rounds

/-! # Proofs: the closure the kernel runs never refuses a ready join (DC16)

`Step.settle` fires a round one join a step, each offered again in its turn, so its states between two firings are none the
closure relation names. Its loop enters each with the joins still to fire (`Laws.Step.Enters`), and they all fire there
(`enters_ready`). A closure that fails does so on a bound or at an entry of that loop as a unit does, never because an offer
of `Step.fireJoin` finds nothing (`settle_unrefused`); from where an attempted input's closure begins this holds of the
indexed loop `Step.step` runs (`LoopUnrefused`, `opensAttempt_unrefused`). So `ready-join-refused` is an invariant failure no
input of an admitted program reaches. Every statement is over any hooks that keep their contract, which
`Kernel.Proofs.Step` instantiates with the registered ones. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.Concurrency

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Laws.State

/-! ## The executable loop

`Step.settle` fires a round one join a step, so its states between two firings are none the relation names. It enters each
with the joins still to fire (`Laws.Step.Enters`), and those fire there (`RoundReady`): true at the rest whose round they
are, and kept by each firing, which changes another slot's offer in nothing (`Laws.Step.offerSlot_stays`). -/

/-- The joins `round` still to fire at an entry of the loop all fire at its state, are listed once each, and are more than
the one the round began with only under `orderInvariant`. -/
structure RoundReady (hooks : Hooks) (ctx : Ctx) (round : List SlotKey) (state : State) : Prop where
  distinct : round.Nodup
  fires : ∀ slot ∈ round, ∃ found, Step.offerSlot hooks ctx state slot = .ok (some found)
  scheduled : round ≠ [] → ctx.program.options.branchSchedule = .orderInvariant

theorem RoundReady.nil {hooks : Hooks} {ctx : Ctx} {state : State} : RoundReady hooks ctx [] state :=
  ⟨.nil, fun _ member => (List.not_mem_nil member).elim, fun some_ => (some_ rfl).elim⟩

section Loop

variable {hooks : Hooks} {ctx : Ctx} {inv : State → Prop}

/-- **The join the loop fires next fires there**, whether a round is under way or begins at this rest, and any joins it
leaves for later entries are ready beside it. -/
theorem fires_ready (fixed : ctx.program.options.branchSchedule = .orderInvariant → ∀ log s, settleCtx ctx log s = ctx)
    {log : RunLog} {round later : List SlotKey} {slot : SlotKey} {state : State} (formed : WellFormed ctx.program state)
    (waiting : RoundReady hooks ctx round state) (fires : Fires hooks ctx log round state (slot :: later)) :
    (∃ found, Step.offerSlot hooks (settleCtx ctx log state) state slot = .ok (some found)) ∧
      (later ≠ [] → RoundReady hooks ctx (slot :: later) state) := by
  rcases fires with same | ⟨-, -, -, rest⟩
  · subst same
    rw [fixed (waiting.scheduled (by simp))]
    exact ⟨waiting.fires slot (.head _), fun _ => waiting⟩
  · obtain ⟨-, ready⟩ := rest
    rw [readyJoins_def] at ready
    refine ⟨(roundOf_fires ready slot (.head _)).2, fun more => ?_⟩
    have all : oneAtATime (settleCtx ctx log state).program.options.branchSchedule = false := by
      cases alone : oneAtATime (settleCtx ctx log state).program.options.branchSchedule with
      | false => simp
      | true =>
        rw [alone] at ready
        have few := roundOf_alone ready
        exact absurd (by simpa using few) more
    have schedule : ctx.program.options.branchSchedule = .orderInvariant := oneAtATime_false all
    rw [fixed schedule] at ready
    refine ⟨?_, fun other member => (roundOf_fires ready other member).2, fun _ => schedule⟩
    have listed := roundOf_sublist ready
    rw [offerKeys_invariant schedule] at listed
    exact ((joinSlots_sorted (tagged_of_covers formed.parkedIndexed)).sublist listed).imp fun before same => by
      rw [same, Std.ReflCmp.compare_self (cmp := compare)] at before
      cases before

/-- **Every entry of the loop has its joins ready**, beside an invariant every closure micro-step keeps. -/
theorem enters_ready (turns : JoinTurns hooks) (notices : NoticesDrained hooks) (ends : Laws.IL.IncomingEnds ctx.program)
    (fixed : ctx.program.options.branchSchedule = .orderInvariant → ∀ log s, settleCtx ctx log s = ctx)
    (formed : ∀ s, inv s → WellFormed ctx.program s)
    (kept : ∀ log unit s left, inv s → ClosureStep hooks ctx log unit s left → inv { left with reporting := [] })
    {log log' : RunLog} {round round' : List SlotKey} {state state' : State}
    (enters : Enters hooks ctx log round state log' round' state') (holds : inv state) (drained : Drained state)
    (waiting : RoundReady hooks ctx round state) : inv state' ∧ RoundReady hooks ctx round' state' := by
  induction enters with
  | refl => exact ⟨holds, waiting⟩
  | pick _ _ stepped _ _ ih => exact ih (kept _ _ _ _ holds stepped) (closureStep_drained notices stepped) .nil
  | @join _ _ _ later _ slot s left _ _ running fires fired _ ih =>
    have stepped := closureStep_join running fired
    have after := kept _ _ _ _ holds stepped
    have drained' := closureStep_drained notices stepped
    refine ih after drained' ?_
    by_cases more : later = []
    · rw [more]; exact .nil
    have all := (fires_ready fixed (formed _ holds) waiting fires).2 more
    have schedule := all.scheduled (by simp)
    rw [fixed schedule] at fired
    have change := fireJoin_changes turns notices schedule ends (formed _ holds) drained (fireJoin_ok fired)
    have apart := List.nodup_cons.mp all.distinct
    refine ⟨apart.2, fun other member => ?_, fun _ => schedule⟩
    obtain ⟨_, firing⟩ := all.fires other (.tail _ member)
    exact offerSlot_stays turns schedule ends (formed _ holds) (formed _ after) drained.signals drained'.signals change
      (fun same => apart.1 (same ▸ member)) firing

/-- The closure that enters `start` under `log` fails with `failure` on a bound, or at an entry of its loop as the unit it
runs there does, and the join it fires next at that entry, if it fires one, offers there: it is not at `Step.fireJoin`'s
refusing branch that it fails. It names the entry and not the failure's code, since a hook may return any code. -/
def FailsUnrefused (hooks : Hooks) (ctx : Ctx) (log : RunLog) (start : State) (failure : Failure) : Prop :=
  failure = .unsupported "closure-bound" ∨ ∃ log' round state,
    Enters hooks ctx log [] { start with reporting := [] } log' round state ∧ state.status = .running ∧
      EntryFails hooks ctx log' round state failure ∧
      ∀ slot later, Fires hooks ctx log' round state (slot :: later) →
        ∃ found, Step.offerSlot hooks (settleCtx ctx log' state) state slot = .ok (some found)

/-- **A failing closure never takes `Step.fireJoin`'s refusing branch** (DC16), under either branch schedule. -/
theorem settle_unrefused (turns : JoinTurns hooks) (notices : NoticesDrained hooks) (ends : Laws.IL.IncomingEnds ctx.program)
    (fixed : ctx.program.options.branchSchedule = .orderInvariant → ∀ log s, settleCtx ctx log s = ctx)
    (formed : ∀ s, inv s → WellFormed ctx.program s)
    (kept : ∀ log unit s left, inv s → ClosureStep hooks ctx log unit s left → inv { left with reporting := [] })
    {fuel work : Nat} {log : RunLog} {start : State} {failure : Failure} (holds : inv { start with reporting := [] })
    (drained : Drained start) (ran : Step.settle hooks ctx fuel work log [] start = .error failure) :
    FailsUnrefused hooks ctx log start failure := by
  refine (settle_error ran).imp id fun ⟨log', round, state, entered⟩ => ?_
  obtain ⟨enters, running, fails⟩ := entered
  obtain ⟨held, waiting⟩ := enters_ready turns notices ends fixed formed kept enters holds
    ⟨drained.1, drained.2, drained.3, drained.4⟩ .nil
  exact ⟨log', round, state, enters, running, fails, fun _ _ fires => (fires_ready fixed (formed _ held) waiting fires).1⟩

end Loop

section Opens

variable {hooks : Hooks} {hookWrites : PipelineWrites} {program : Program} {input : Input} {start : State}

/-- The closure of an attempted input under the loop `Step.step` runs, `Step.settleFrom`, after the input's micro-step from
`clocked` to `start`, never fails at `Step.fireJoin`'s refusing branch, whatever its fuel and work bounds. -/
def LoopUnrefused (hooks : Hooks) (program : Program) (input : Input) (start : State) : Prop :=
  ∃ before clocked, (∃ cause element transition, Step.microStep hooks (inputCtx hooks program before input) (.ofRoot .input)
      cause element State.root transition clocked = .ok start) ∧
    ∀ fuel work failure, Step.settleFrom hooks (inputCtx hooks program before input) fuel work (.ofRoot .input) clocked start =
        .error failure →
      FailsUnrefused hooks (inputCtx hooks program before input) (RunLog.record {} (.ofRoot .input)) start failure

/-- Where an attempted input's closure begins is a well-formed state between two micro-steps, and the indexed loop the
kernel runs from there is `Step.settle` (`Laws.Step.settleFrom_settle`): `clocked` is the state the input's own micro-step
ran from. -/
theorem opensAttempt_settles (contract : HookContract hooks hookWrites WellFormed) (phases : ClosurePhases WellFormed)
    (facts : StateFacts) (pipeline : PipelineKeeps hooks WellFormed) (framing : Framing hooks hookWrites WellFormed)
    (rests : ∀ state, Committed hooks program state → AtRest hooks program state)
    (initial : ∀ instanceId variables businessKey, WellFormed program (State.initial instanceId variables businessKey) ∧
      Between ((State.initial instanceId variables businessKey).queueBatch (.ofRoot .seed)))
    (opens : OpensAttempt hooks program input start) : (WellFormed program start ∧ Between start) ∧
      ∃ before clocked, (∃ cause element transition, Step.microStep hooks (inputCtx hooks program before input)
          (.ofRoot .input) cause element State.root transition clocked = .ok start) ∧
        ∀ fuel work, Step.settleFrom hooks (inputCtx hooks program before input) fuel work (.ofRoot .input) clocked start =
          Step.settle hooks (inputCtx hooks program before input) fuel work (RunLog.record {} (.ofRoot .input)) [] start := by
  have same : ∀ before, (inputCtx hooks program before input).program = program := fun _ => inputCtx_program
  rcases opens with ⟨payload, fired, element, rest⟩ | ⟨before, running, transition, rest⟩
  · obtain ⟨first, isStart, starting, rest⟩ := rest
    obtain ⟨chosen, clocked, stepped⟩ := rest
    subst isStart
    have started : WellFormed (inputCtx hooks program none (.start payload)).program first := by
      rw [same]
      exact advanceClock_keeps phases.toBodyPhases (phases.queueBatch _ _ _ _ (groupsRoots_none _)
        (groupsQueued_initial _ _ _) (Journalled.seed _) (initial _ _ _).1) clocked
    have between := advanceClock_between (initial _ _ _).2 clocked
    have byBody : ∀ {pick : Pick} (keep : Program → State → Prop), HookContract hooks hookWrites keep → BodyPhases keep pick →
        keep (inputCtx hooks program none (.start payload)).program { first with issuing := .ofRoot .input, issueNext := 0 } →
        ∀ next, Step.begin hooks (inputCtx hooks program none (.start payload))
          { element, scope := State.root, trigger := payload.trigger } { first with issuing := .ofRoot .input, issueNext := 0 } =
            .ok next → keep (inputCtx hooks program none (.start payload)).program next :=
      fun _ keeps keepPhases kept _ begun => begin_keeps keeps keepPhases facts kept admitted_fresh
        (.inl ⟨by simp, by simp, .inr ⟨by simp, by simp,
          keeps.startsFired _ _ _ starting _ (Laws.Hooks.chooseStart_mem chosen)⟩⟩) begun
    have moved := microStep_carries contract phases pipeline framing (fun _ _ held => held) started between byBody stepped
    rw [same] at moved
    exact ⟨moved, none, first, ⟨_, _, _, stepped⟩, fun _ _ => settleFrom_settle contract phases facts
      pipeline framing (fun _ _ held => held) started between (initial_unqueued clocked) (initial_seeded clocked) byBody stepped⟩
  · obtain ⟨clock, run, status, rest⟩ := rest
    obtain ⟨runs, clocked, stepped⟩ := rest
    have rest := rests _ run
    have started : WellFormed (inputCtx hooks program (some before) input).program clock := by
      rw [same]
      exact advanceClock_keeps phases.toBodyPhases (reset_wellFormed rest.formed rest.committed) clocked
    have between := advanceClock_between (reset_between rest.committed) clocked
    have first := reset_inputStart rest.committed rest.rested clocked
    have moved := microStep_carries contract phases pipeline framing (fun _ _ held => held) started between
      (fun _ keeps keepPhases kept _ transitioned => transition_keeps keeps keepPhases runs kept first transitioned) stepped
    rw [same] at moved
    exact ⟨moved, some before, clock, ⟨_, _, _, stepped⟩, fun _ _ => settlesFrom_of contract phases
      facts pipeline framing (fun _ _ held => held) _ _ _ _ _ _ _ _ runs started between first
      (reset_unqueued rest.committed clocked)
      (rested_seeded framing.offers (same _) (tagged_of_covers rest.formed.parkedIndexed) rest.committed.keyed status
        rest.rested clocked) stepped⟩

/-- **The closure of an attempted input never refuses a join that was ready** (DC16), under either branch schedule:
`Step.settle` from where it begins, in the closure context of any before-state, and the loop `Step.step` runs. -/
theorem opensAttempt_unrefused (contract : HookContract hooks hookWrites WellFormed) (phases : ClosurePhases WellFormed)
    (facts : StateFacts) (pipeline : PipelineKeeps hooks WellFormed) (framing : Framing hooks hookWrites WellFormed)
    (rests : ∀ state, Committed hooks program state → AtRest hooks program state)
    (initial : ∀ instanceId variables businessKey, WellFormed program (State.initial instanceId variables businessKey) ∧
      Between ((State.initial instanceId variables businessKey).queueBatch (.ofRoot .seed)))
    (turns : JoinTurns hooks) (notices : NoticesDrained hooks) (ends : Laws.IL.IncomingEnds program)
    (opens : OpensAttempt hooks program input start) :
    (∀ before fuel work failure, Step.settle hooks (inputCtx hooks program before input) fuel work
        (RunLog.record {} (.ofRoot .input)) [] start = .error failure →
      FailsUnrefused hooks (inputCtx hooks program before input) (RunLog.record {} (.ofRoot .input)) start failure) ∧
      LoopUnrefused hooks program input start := by
  obtain ⟨begun, settles⟩ := opensAttempt_settles contract phases facts pipeline framing rests initial opens
  have settled : ∀ before fuel work failure, Step.settle hooks (inputCtx hooks program before input) fuel work
      (RunLog.record {} (.ofRoot .input)) [] start = .error failure →
      FailsUnrefused hooks (inputCtx hooks program before input) (RunLog.record {} (.ofRoot .input)) start failure := by
    intro before fuel work failure ran
    have same : (inputCtx hooks program before input).program = program := inputCtx_program
    refine settle_unrefused turns notices (by rw [same]; exact ends) (fun invariant log s => ?_)
      (inv := fun s => WellFormed (inputCtx hooks program before input).program s ∧ Between s)
      (fun _ held => held.1) (fun _ _ _ _ held step => ?_) ?_ (opensAttempt_drained notices opens) ran
    · rw [same] at invariant
      rw [inputCtx_orderInvariant invariant]
      exact settleCtx_orderInvariant invariant
    · have carried := closureStep_carries contract phases facts pipeline framing (fun _ _ held => held)
        held.1 held.2 step
      exact ⟨phases.unreport _ _ carried.1, carried.2.untabled, carried.2.seed, carried.2.seeded⟩
    · rw [same]
      exact ⟨phases.unreport _ _ begun.1, begun.2.untabled, begun.2.seed, begun.2.seeded⟩
  obtain ⟨before, clocked, stepped, loops⟩ := settles
  exact ⟨settled, before, clocked, stepped, fun fuel work failure ran => settled before fuel work failure (loops _ _ ▸ ran)⟩

end Opens

end Kernel.Proofs.Concurrency
