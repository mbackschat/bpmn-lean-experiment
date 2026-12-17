module

public import Kernel.Proofs.Concurrency
public import Kernel.Laws.Step.Turn
public import Kernel.Laws.Step.OfferSkip
import Kernel.Laws.Step.Ends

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

/-! ## Proofs: the turns and the failures of a round (DC16)

A round of the closure relation (`Concurrency.fireRound`) reads its joins ready on the rest and offers each again in its
turn. Each firing changes only its own slot of what another's offer reads (`Laws.Step.fireJoin_changes`), and a round lists
each slot once, so a join ready at rest is ready in its turn (`ready_in_turn`). A round therefore fails only as a gateway's
hook or a firing's micro-step does (`JoinFails`, `fire_round_failed`): no round reaches `Step.fireJoin`'s
`ready-join-refused`, and neither does the loop the kernel runs (`Kernel.Proofs.Concurrency.Loop`). Every statement is over
any hooks that keep `Laws.Step.JoinTurns` and `Laws.Step.NoticesDrained`, which `Kernel.Proofs.Step` discharges for the
registered ones.
-/

namespace Kernel.Proofs.Concurrency

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Laws.State

/-- How a join of a round fails in `state`: as its gateway's hook does on a parked arrival, or as the firing's micro-step
does (`Step.fireJoin`). -/
def JoinFails (hooks : Hooks) (ctx : Ctx) (state : State) (failure : Failure) : Prop :=
  (∃ p ∈ state.slots.parked, ∃ header payload occurrence unit, state.occurrence? p.occurrence = some occurrence ∧
    UnitKey.offerUnit? occurrence.id (Step.offerRound state occurrence.id) = some unit ∧
    hooks.arriveGateway ctx header payload occurrence { state with issuing := unit, issueNext := 0 } = .error failure) ∨
  ∃ key gateway scope offered,
    Step.microStep hooks ctx key (.idle scope) (some gateway) scope (fun _ => .ok offered) state = .error failure

/-- Where DC23's pair holds, a join slot's offer fails only as its gateway's hook does. -/
theorem offerSlot_failed {hooks : Hooks} {ctx : Ctx} {state : State} {slot : SlotKey} {failure : Failure}
    (holds : Laws.Step.ParkedInv ctx.program state) (failed : Step.offerSlot hooks ctx state slot = .error failure) :
    JoinFails hooks ctx state failure := by
  cases picked : Step.slotPick ctx state slot with
  | none => rw [Laws.Step.offerSlot_none picked] at failed; cases failed
  | some waiting =>
    rw [Laws.Step.offerSlot_some picked] at failed
    rw [Laws.Step.slotPick_def] at picked
    have parked := Laws.Step.mem_slotCandidates (Laws.Step.slotOffer_mem picked)
    exact .inl ⟨waiting, parked, Laws.Step.offerParked_hookFailed holds parked (by simp) failed⟩

/-- **A join of a round fails in its turn only as `JoinFails` says**, where DC23's pair holds and its slot still fires:
its offer is keyed. -/
theorem fireJoin_failed {hooks : Hooks} {ctx : Ctx} {state : State} {slot : SlotKey} {failure : Failure}
    (holds : Laws.Step.ParkedInv ctx.program state) {found : ElementId × ScopeOccurrenceId × OccurrenceId × State}
    (fires : Step.offerSlot hooks ctx state slot = .ok (some found))
    (failed : Step.fireJoin hooks ctx slot state = .error failure) : JoinFails hooks ctx state failure := by
  rcases Laws.Step.fireJoin_error failed with stopped | ⟨refused, _⟩ | ⟨gateway, scope, occurrence, rest⟩
  · exact offerSlot_failed holds stopped
  · rw [fires] at refused; cases refused
  · obtain ⟨offered, fires, unkeyed | ⟨key, stepped⟩⟩ := rest
    · have keyed := Laws.Step.offerSlot_keyed fires
      rw [unkeyed] at keyed
      cases keyed
    · exact .inr ⟨key, gateway, scope, offered, stepped⟩

/-- Every micro-step of the closure relation leaves a drained state, so every state it reaches from one is drained. -/
theorem reaches_drained {hooks : Hooks} (notices : NoticesDrained hooks) {ctx : Ctx} {d d' : Option UnitKey}
    {log log' : RunLog} {state after : State} (reach : Reaches hooks ctx d log state d' log' after)
    (drained : Drained state) : Drained after := by
  have cleared : ∀ s, Drained s → Drained { s with reporting := [] } := fun _ held => ⟨held.1, held.2, held.3, held.4⟩
  induction reach with
  | refl => exact drained
  | step _ fired _ ih =>
    refine ih (fire_keeps (P := Drained) (fun key s left _ ran => ?_) cleared drained fired)
    cases ran with
    | signal _ stepped => exact microStep_drained notices stepped
    | token _ _ moved =>
      obtain ⟨_, _, _, ⟨_, stepped⟩⟩ := moveToken_microStep moved
      exact microStep_drained notices stepped
    | idle _ _ stepped => exact microStep_drained notices stepped
    | offer _ _ _ stepped => exact microStep_drained notices stepped
    | finish stepped => exact microStep_drained notices stepped

/-- A closure micro-step leaves a drained state. -/
theorem closureStep_drained {hooks : Hooks} {ctx : Ctx} (notices : NoticesDrained hooks) {log : RunLog} {unit : UnitKey} {state after : State}
    (step : ClosureStep hooks ctx log unit state after) : Drained { after with reporting := [] } := by
  have drained : Drained after := by
    cases step with
    | signal _ _ stepped => exact microStep_drained notices stepped
    | token _ _ _ moved =>
      obtain ⟨_, _, _, ⟨_, stepped⟩⟩ := moveToken_microStep moved
      exact microStep_drained notices stepped
    | idle _ _ _ _ _ stepped => exact microStep_drained notices stepped
    | join _ _ _ stepped => exact microStep_drained notices stepped
    | finish _ _ _ _ _ _ _ stepped => exact microStep_drained notices stepped
  exact ⟨drained.1, drained.2, drained.3, drained.4⟩

/-- The state an attempted input's closure begins at is drained: the input's own micro-step left it. -/
theorem opensAttempt_drained {hooks : Hooks} (notices : NoticesDrained hooks) {program : Program} {input : Input}
    {start : State} (opens : OpensAttempt hooks program input start) : Drained start := by
  rcases opens with ⟨_, _, _, rest⟩ | ⟨_, _, _, rest⟩
  · obtain ⟨_, _, _, rest⟩ := rest
    obtain ⟨_, _, stepped⟩ := rest
    exact microStep_drained notices stepped
  · obtain ⟨_, _, _, rest⟩ := rest
    obtain ⟨_, _, stepped⟩ := rest
    exact microStep_drained notices stepped

/-- A round that fires one join alone lists at most one. -/
theorem roundOf_alone {α β ε : Type} {offer : α → Except ε (Option β)} :
    ∀ {l round : List α}, roundOf true offer l = .ok round → round.length ≤ 1
  | [], _, ran => by rw [roundOf_nil] at ran; cases ran; simp
  | x :: rest, round, ran => by
    cases tried : offer x with
    | error => rw [roundOf_cons_error rest tried] at ran; cases ran
    | ok found =>
      cases found with
      | none => rw [roundOf_cons_none rest tried] at ran; exact roundOf_alone ran
      | some fired => rw [roundOf_cons_alone rest rfl tried] at ran; cases ran; simp

/-- A round lists its items in their list's order. -/
theorem roundOf_sublist {α β ε : Type} {alone : Bool} {offer : α → Except ε (Option β)} :
    ∀ {l round : List α}, roundOf alone offer l = .ok round → round.Sublist l
  | [], _, ran => by rw [roundOf_nil] at ran; cases ran; exact .refl _
  | x :: rest, round, ran => by
    cases tried : offer x with
    | error => rw [roundOf_cons_error rest tried] at ran; cases ran
    | ok found =>
      cases found with
      | none => rw [roundOf_cons_none rest tried] at ran; exact (roundOf_sublist ran).cons _
      | some fired =>
        cases one : alone with
        | true =>
          subst one
          rw [roundOf_cons_alone rest rfl tried] at ran; cases ran; exact (List.nil_sublist _).cons_cons _
        | false =>
          subst one
          rw [roundOf_cons_some rest rfl tried] at ran
          cases later : roundOf false offer rest with
          | error => rw [later] at ran; cases ran
          | ok others => rw [later] at ran; cases ran; exact (roundOf_sublist later).cons_cons _

/-- A round that fails does so at one of its joins, at the running state the firings before it left. -/
theorem fireRound_failed {hooks : Hooks} {ctx : Ctx} {failure : Failure} :
    ∀ {slots : List SlotKey} {s : State}, fireRound hooks ctx slots s = .error failure →
      ∃ earlier slot later keys mid, slots = earlier ++ slot :: later ∧ fireRound hooks ctx earlier s = .ok (keys, mid) ∧
        Step.fireJoin hooks ctx slot mid = .error failure
  | [], _, ran => by cases ran
  | slot :: slots, s, ran => by
    unfold fireRound at ran
    split at ran
    · cases ran
    · rename_i running
      cases first : Step.fireJoin hooks ctx slot s with
      | error =>
        rw [first] at ran
        cases ran
        exact ⟨[], slot, slots, [], s, by simp, by simp [fireRound], first⟩
      | ok ranFirst =>
        rw [first] at ran
        cases rest : fireRound hooks ctx slots { ranFirst.2 with reporting := [] } with
        | ok => simp only [bind, Except.bind, rest] at ran; cases ran
        | error =>
          simp only [bind, Except.bind, rest] at ran
          cases ran
          obtain ⟨earlier, failing, later, ⟨keys, mid, split, ⟨before, failed⟩⟩⟩ := fireRound_failed rest
          refine ⟨slot :: earlier, failing, later, ranFirst.1 :: keys, mid, by rw [split, List.cons_append], ?_, failed⟩
          unfold fireRound
          rw [ite_eq_right running]
          simp only [bind, Except.bind, first, before, pure, Except.pure]

section Turns

variable {hooks : Hooks} {ctx : Ctx} {inv : State → Prop}

/-- **The firings of a round change only their own slots** of what another's offer reads, and keep `inv`. -/
theorem fireRound_changes (turns : JoinTurns hooks) (notices : NoticesDrained hooks)
    (invariant : ctx.program.options.branchSchedule = .orderInvariant) (ends : Laws.IL.IncomingEnds ctx.program)
    (formed : ∀ s, inv s → WellFormed ctx.program s)
    (kept : ∀ slot s key left, inv s → Step.fireJoin hooks ctx slot s = .ok (key, left) → inv { left with reporting := [] }) :
    ∀ {slots : List SlotKey} {s after : State} {keys : List UnitKey}, inv s → Drained s →
      fireRound hooks ctx slots s = .ok (keys, after) → JoinsFired (· ∈ slots) s after ∧ inv after ∧ Drained after
  | [], _, _, _, holds, drained, ran => by cases ran; exact ⟨.refl _ _, holds, drained⟩
  | slot :: slots, s, after, keys, holds, drained, ran => by
    unfold fireRound at ran
    split at ran
    · cases ran; exact ⟨.refl _ _, holds, drained⟩
    · obtain ⟨⟨key, left⟩, fired, ran⟩ := Laws.Step.bind_ok ran
      obtain ⟨⟨_, _⟩, later, ran⟩ := Laws.Step.bind_ok ran
      cases ran
      have join := Laws.Step.fireJoin_ok fired
      have one := fireJoin_changes turns notices invariant ends (formed s holds) drained join
      have left_ : Drained left := by cases join with | intro _ _ stepped => exact microStep_drained notices stepped
      obtain ⟨more, holds', drained'⟩ := fireRound_changes turns notices invariant ends formed kept
        (kept _ _ _ _ holds fired) ⟨left_.1, left_.2, left_.3, left_.4⟩ later
      exact ⟨(one.trans more).mono fun x went => went.elim (fun same => same ▸ .head _) (.tail _), holds', drained'⟩

/-- **A join ready at rest is ready in its turn** (DC16): a join of the round `slots` of `state` fires at the state the
round's earlier firings left. Under `declarationDepthFirst` a round is one join, offered at its rest. -/
theorem ready_in_turn (turns : JoinTurns hooks) (notices : NoticesDrained hooks) (ends : Laws.IL.IncomingEnds ctx.program)
    (formed : ∀ s, inv s → WellFormed ctx.program s)
    (kept : ∀ slot s key left, inv s → Step.fireJoin hooks ctx slot s = .ok (key, left) → inv { left with reporting := [] })
    {state mid : State} {slots earlier later : List SlotKey} {slot : SlotKey} {keys : List UnitKey} (holds : inv state)
    (drained : Drained state) (ready : Step.readyJoins hooks ctx state = .ok slots) (split : slots = earlier ++ slot :: later)
    (ran : fireRound hooks ctx earlier state = .ok (keys, mid)) :
    ∃ found, Step.offerSlot hooks ctx mid slot = .ok (some found) := by
  rw [readyJoins_def] at ready
  obtain ⟨_, found, fires⟩ := roundOf_fires ready slot (by rw [split]; simp)
  cases alone : oneAtATime ctx.program.options.branchSchedule with
  | true =>
    rw [alone] at ready
    have few := roundOf_alone ready
    rw [split] at few
    have none_ : earlier = [] := List.length_eq_zero_iff.mp (by simp at few; omega)
    subst none_
    cases ran
    exact ⟨found, fires⟩
  | false =>
    have schedule := oneAtATime_false alone
    obtain ⟨change, held, drained'⟩ := fireRound_changes turns notices schedule ends formed kept holds drained ran
    have listed := roundOf_sublist ready
    rw [offerKeys_invariant schedule] at listed
    have sorted := (joinSlots_sorted (tagged_of_covers (formed _ holds).parkedIndexed)).sublist listed
    rw [split] at sorted
    have apart : slot ∉ earlier := fun inside => by
      have := (List.pairwise_append.mp sorted).2.2 slot inside slot (.head _)
      exact absurd (Std.ReflCmp.compare_self (cmp := compare) (a := slot)) (by rw [this]; simp)
    exact offerSlot_stays turns schedule ends (formed _ holds) (formed _ held) drained.signals drained'.signals change apart fires

/-- **A round of the closure relation fails only as one of its joins does** (`JoinFails`), at rest or at a state the
round's firings reached, from an invariant each firing keeps and under which DC23's pair holds: no join of it is refused in
its turn (`ready_in_turn`). -/
theorem fire_round_failed (turns : JoinTurns hooks) (notices : NoticesDrained hooks)
    (ends : Laws.IL.IncomingEnds ctx.program) (parked : ∀ s, inv s → ParkedInv ctx.program s)
    (kept : ∀ slot s key left, inv s → Step.fireJoin hooks ctx slot s = .ok (key, left) → inv { left with reporting := [] })
    {draining : Option UnitKey} {state : State} {failure : Failure} (holds : inv state) (drained : Drained state)
    (fired : fire hooks ctx draining .round state = some (.error failure)) :
    ∃ mid, inv mid ∧ JoinFails hooks ctx mid failure := by
  dsimp only [fire] at fired
  split at fired
  · split at fired
    · rename_i stopped
      cases fired
      rw [readyJoins_def] at stopped
      obtain ⟨_, _, failed⟩ := roundOf_error stopped
      exact ⟨state, holds, offerSlot_failed (parked state holds) failed⟩
    · cases fired
    · rename_i ready
      obtain ⟨earlier, slot, later, ⟨keys, mid, split, ⟨before, failed⟩⟩⟩ := fireRound_failed (Option.some.inj fired)
      obtain ⟨_, fires⟩ := ready_in_turn turns notices ends (fun s held => (parked s held).1) kept holds drained ready split before
      have held : inv mid := fireRound_keeps (fun _ _ _ _ held _ ran => kept _ _ _ _ held ran) holds before
      exact ⟨mid, held, fireJoin_failed (parked mid held) fires failed⟩
  · cases fired

end Turns

end Kernel.Proofs.Concurrency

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
        ∀ next, Step.beginRoot hooks (inputCtx hooks program none (.start payload))
          element payload.trigger { first with issuing := .ofRoot .input, issueNext := 0 } =
            .ok next → keep (inputCtx hooks program none (.start payload)).program next :=
      fun _ keeps keepPhases kept _ begun => beginRoot_keeps keeps keepPhases facts kept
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
