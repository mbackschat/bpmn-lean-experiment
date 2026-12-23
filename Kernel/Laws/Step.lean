module

public import Kernel.Step
public import Kernel.Laws.Hooks
public import Kernel.Laws.Step.Context
public import Kernel.Laws.Step.Deferred
public import Kernel.Laws.Step.Release
public import Kernel.Laws.Step.Commit.Derived
public import Kernel.Laws.Step.Jobs
public import Kernel.Laws.Step.Stale
public import Kernel.Laws.Step.Root
public import Kernel.Laws.Step.Offer
public import Kernel.Laws.Step.Finish
public import Kernel.Laws.Step.Begin
public import Kernel.Laws.Step.Listens
public import Kernel.Laws.Step.Budget
import all Kernel.Step

/-! # Laws of the step function

The `Step`-generic facts the proof wave composes, for every hooks record, each read from one body of `Kernel.Step`: how
a micro-step decomposes into its body, its absorbed completion and its transition; the induction principle of a
closure, which reduces an invariant of `Step.settle` to one closure micro-step at a time (`ClosureStep`); how a flow
token reaches the hook of the element at the end of its flow; what a committed input and its completion pipeline are
made of, phase by phase; and which hook or state operation each committed body ran (the shapes of
`Kernel.Laws.Step.Ran`). This is the one module that sees `Kernel.Step`'s bodies
([module table](../../docs/kernel/ARCHITECTURE-SPEC.md#modules-and-build-shape)), and it holds only these body
equations; it names no feature, no registry and no law of a feature, so a feature edit never rebuilds it. The bodies of
`Kernel.Step.Commit`, `Kernel.Step.Jobs`, `Kernel.Step.Stale`, `Kernel.Step.Offer` and `Kernel.Step.Context` are their own `Laws` modules'
(`Kernel.Laws.Step.Commit`, `Kernel.Laws.Step.Jobs`, `Kernel.Laws.Step.Stale`, the root start's `Kernel.Laws.Step.Root`, `Kernel.Laws.Step.Offer`, `Kernel.Laws.Step.Finish`, `Kernel.Laws.Step.Context`, the begin pipeline's `Kernel.Laws.Step.Begin`, and the end listeners' `Kernel.Laws.Step.Listens`), whose facts this module composes and re-exports; the bodies of `Kernel.Step.Inputs` (the clock, the issuer, the occurrence lookup, a command and an effect result) are `Kernel.Laws.Step.Inputs`'. Nothing executable imports this module.

What the registered hooks do is `Kernel.Laws.Registry`'s and each feature's `Laws` module's; an input body is restated
whole here (`step_eq` and its siblings) and `Kernel.Laws.Step.Inputs` derives from it what a committed or rejected input
ran; `Kernel.Laws.Step.Keeps` carries an invariant through `Step.step` from these equations, and `Kernel.Proofs`
composes them with the feature lemmas, never opening a body.
-/

-- guard-exception(10): the body equations read `Kernel.Step`'s bodies, which only this module may open (guard 5);
-- 2026-12-18: the completion pipeline's outputs stage took it past the ceiling, and `complete_continues` needs that body.

public section

namespace Kernel.Laws.Step

variable {le : Issue → Issue → Bool}

open Kernel Kernel.Step

/-! ## Micro-steps -/

/-- A committed micro-step ran a unit the closure had not run and that is not the seed's (DC4), its body under that unit
as the issuer (DC12), absorbed the body's sole completion, if any, and concluded its transition. -/
theorem microStep_ok {hooks : Hooks} {ctx : Ctx} {unit : UnitKey} {cause : Cause} {element : Option ElementId}
    {owner : ScopeOccurrenceId} {body : State → Outcome} {state after : State}
    (ran : microStep hooks ctx unit cause element owner body state = .ok after) :
    state.transitions.contains unit = false ∧ unit ≠ .ofRoot .seed ∧
    ∃ next absorbed, body { state with issuing := unit, issueNext := 0 } = .ok next ∧ absorb hooks ctx state.batchSignals.length next = .ok absorbed ∧
      conclude hooks ctx unit cause element owner absorbed = .ok after := by
  unfold microStep at ran
  replace ran := mapError_ok.mp ran
  split at ran
  · simp at ran
  · rename_i fresh
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at fresh
    obtain ⟨next, body_, ran⟩ := bind_ok ran
    obtain ⟨absorbed, absorbed_, ran⟩ := bind_ok ran
    exact ⟨Bool.eq_false_iff.mpr fresh.1, fresh.2, next, absorbed, deferred_ok body_, deferred_ok absorbed_, deferred_ok ran⟩

/-! ## The closure -/

/-- A state that reports nothing (DC21): between micro-steps, `Step.settle` and `Step.settleIndexed` empty the reach
reports a micro-step made once `OfferQueue.markReported` read them. -/
abbrev Unreported (state : State) : Prop := state.reporting = []

/-- Emptying the reach reports of a state that reports nothing leaves it. -/
theorem unreported_eq {state : State} (unreported : Unreported state) : { state with reporting := [] } = state := by
  cases state; cases (unreported : _ = []); rfl

/-- A state settles as it does with its reach reports emptied, which `Step.settle` empties first. -/
theorem settle_unreport {hooks : Hooks} {ctx : Ctx} (fuel work : Nat) (log : RunLog) (round : List SlotKey) (state : State) :
    settle hooks ctx fuel work log round { state with reporting := [] } = settle hooks ctx fuel work log round state := by
  cases fuel <;> rfl

/-- `Step.settle` restated, one entry of its loop. -/
theorem settle_eq {hooks : Hooks} {ctx : Ctx} {fuel work : Nat} {log : RunLog} {round : List SlotKey} {entered : State} :
    settle hooks ctx fuel work log round entered = (
      let state := { entered with reporting := [] }
      if !state.status.isRunning then .ok (state, log)
      else
        let more := match fuel with
          | 0 => none
          | fuel + 1 => some (settle hooks ctx fuel)
        let body := settleCtx ctx log state
        match round with
        | slot :: round => spend more work state fun more work => do
          let (unit, after) ← fireJoin hooks body slot state
          more work (log.record unit) round after
        | [] =>
        match firstBreadth state.queuedSignals with
        | some (unit, next) => spend more work state fun more work => do
          let cause := Cause.signal (signalName next)
          let after ← microStep hooks body unit cause none State.root (dispatchSignal hooks body next)
            { state with queuedSignals := state.queuedSignals.erase unit }
          more work (log.record unit) [] after
        | none =>
          match nextToken ctx log state with
          | some (unit, token) => spend more work state fun more work => do
            let after ← moveToken hooks body unit token (state.takeToken unit)
            more work (log.record unit) [] after
          | none =>
            match idleScope? (settleCtx ctx log state) state with
            | some scope => spend more work state fun more work =>
              match UnitKey.idleUnit? scope.id with
              | none => .error (.semanticFailure .invariant "idle-unit-unkeyed")
              | some unit => do
                let after ← microStep hooks body unit (.idle scope.id) scope.element scope.id (completeIdleScope hooks body scope)
                  state
                more work (log.record unit) [] after
            | none => do
              match ← readyJoins hooks body state with
              | slot :: round => spend more work state fun more work => do
                let (unit, after) ← fireJoin hooks body slot state
                more work (log.record unit) round after
              | [] =>
                if state.idle State.root && state.queuedSignals.isEmpty then spend more work state fun _ _ => do
                  let unit := UnitKey.ofRoot (.idle [])
                  return (← microStep hooks body unit (.idle State.root) none State.root
                    (fun state => .ok (endInstance body.positionLe .completed none state)) state, log.record unit)
                else .ok (state, log) : Except Failure (State × RunLog)) := by
  cases fuel <;> rfl

/-- `Step.runEnabled` restated. -/
theorem runEnabled_eq {hooks : Hooks} {ctx : Ctx} {enabled : Enabled} {state : State} :
    runEnabled hooks ctx enabled state = (
      match enabled with
      | .signal unit next _ => do
        let after ← microStep hooks ctx unit (Cause.signal (signalName next)) none State.root (dispatchSignal hooks ctx next)
          { state with queuedSignals := state.queuedSignals.erase unit }
        pure (unit, after)
      | .token unit token => do pure (unit, ← moveToken hooks ctx unit token (state.takeToken unit))
      | .idle scope =>
        match UnitKey.idleUnit? scope.id with
        | none => .error (.semanticFailure .invariant "idle-unit-unkeyed")
        | some unit => do
          pure (unit, ← microStep hooks ctx unit (.idle scope.id) scope.element scope.id (completeIdleScope hooks ctx scope) state) : Except Failure (UnitKey × State)) := by
  unfold runEnabled; rfl

/-- A join of a round commits as `JoinFired` says. -/
theorem fireJoin_ok {hooks : Hooks} {ctx : Ctx} {slot : SlotKey} {state after : State} {unit : UnitKey}
    (ran : fireJoin hooks ctx slot state = .ok (unit, after)) : JoinFired hooks ctx slot state unit after := by
  unfold fireJoin at ran
  obtain ⟨found, fires, ran⟩ := bind_ok ran
  split at ran
  · cases ran
  · split at ran
    · cases ran
    · rename_i keyed
      obtain ⟨left, stepped, same⟩ := bind_ok ran
      cases same
      exact .intro fires keyed stepped

/-- How a join of a round fails in its turn (`Step.fireJoin`): its offer does, or its slot does not fire there, or the
offer that fires is unkeyed or its micro-step fails. -/
theorem fireJoin_error {hooks : Hooks} {ctx : Ctx} {slot : SlotKey} {state : State} {failure : Failure}
    (errored : fireJoin hooks ctx slot state = .error failure) : offerSlot hooks ctx state slot = .error failure ∨
      (offerSlot hooks ctx state slot = .ok none ∧ failure = .semanticFailure .invariant "ready-join-refused") ∨
      ∃ gateway scope occurrence offered, offerSlot hooks ctx state slot = .ok (some (gateway, scope, occurrence, offered)) ∧
        (UnitKey.offerUnit? occurrence (offerRound state occurrence) = none ∨
          ∃ unit, microStep hooks ctx unit (.idle scope) (some gateway) scope (fun _ => .ok offered) state = .error failure) := by
  unfold fireJoin at errored
  cases offer : offerSlot hooks ctx state slot with
  | error => rw [offer] at errored; cases errored; exact .inl rfl
  | ok found =>
    rw [offer] at errored
    simp only [bind, Except.bind] at errored
    split at errored
    · cases errored; exact .inr (.inl ⟨rfl, rfl⟩)
    · refine .inr (.inr ⟨_, _, _, _, rfl, ?_⟩)
      split at errored
      · exact .inl (by assumption)
      · split at errored
        · cases errored; exact .inr ⟨_, by assumption⟩
        · cases errored

/-- A join of a round that fires in its turn is a closure micro-step. -/
theorem closureStep_join {hooks : Hooks} {ctx : Ctx} {log : RunLog} {slot : SlotKey} {state after : State} {unit : UnitKey}
    (running : state.status = .running) (ran : fireJoin hooks (settleCtx ctx log state) slot state = .ok (unit, after)) :
    ClosureStep hooks ctx log unit state after := by
  cases fireJoin_ok ran with
  | intro fires keyed stepped => exact .join running fires keyed stepped

/-- What one entry of a closure that commits `out` does, from the entered state with its reach reports emptied, whatever
its status, `round` the joins of a round still to fire: it stops there, the instance not running or, with no join left to
fire, nothing left to run but a busy root; or it returns the instance's completion, the unit a quiescent state is left
with, as its micro-step left it, reports included; or it runs one unit, the first of the joins it fires next (`Fires`) or,
with no join left to fire, the signal, token or idle check it picks (`Picked`), and enters again from its state. So the
one state `Step.settle` returns without emptying its reports is the completion's. -/
theorem settle_entry {hooks : Hooks} {ctx : Ctx} {fuel work : Nat} {log : RunLog} {round : List SlotKey}
    {entered state : State} {out : State × RunLog} (emptied : state = { entered with reporting := [] })
    (ran : settle hooks ctx fuel work log round entered = .ok out) :
    (out = (state, log) ∧ (state.status ≠ .running ∨
      round = [] ∧ Quiescent hooks ctx log state ∧ (state.idle State.root && state.queuedSignals.isEmpty) = false)) ∨
    ∃ unit after, ClosureStep hooks ctx log unit state after ∧
      ((unit = .ofRoot (.idle []) ∧ out = (after, log.record unit) ∧ round = [] ∧ Quiescent hooks ctx log state ∧
        state.idle State.root = true ∧ state.queuedSignals.isEmpty = true ∧
        microStep hooks (settleCtx ctx log state) unit (.idle State.root) none State.root
          (fun s => .ok (endInstance (settleCtx ctx log state).positionLe .completed none s)) state = .ok after) ∨
      ∃ fuel' work' later, fuel = fuel' + 1 ∧ settle hooks ctx fuel' work' (log.record unit) later after = .ok out ∧
        ((∃ slot, Fires hooks ctx log round state (slot :: later) ∧
            fireJoin hooks (settleCtx ctx log state) slot state = .ok (unit, after)) ∨
          round = [] ∧ later = [] ∧ ∃ enabled, Picked ctx log state enabled ∧
            runEnabled hooks (settleCtx ctx log state) enabled state = .ok (unit, after))) := by
  unfold settle at ran
  rw [← emptied] at ran
  dsimp only at ran
  split at ran
  · cases ran; exact .inl ⟨rfl, .inl (by simpa using ‹(!state.status.isRunning) = true›)⟩
  have running : state.status = .running := by simpa using ‹¬(!state.status.isRunning) = true›
  split at ran
  · obtain ⟨_, more, ran⟩ := spend_ok ran
    cases fuel <;> cases more
    obtain ⟨⟨unit, mid⟩, fired, ran⟩ := bind_ok ran
    exact .inr ⟨unit, mid, closureStep_join running fired, .inr ⟨_, _, _, rfl, ran, .inl ⟨_, .inl rfl, fired⟩⟩⟩
  split at ran
  · obtain ⟨_, more, ran⟩ := spend_ok ran
    cases fuel <;> cases more
    obtain ⟨mid, stepped, ran⟩ := bind_ok ran
    exact .inr ⟨_, mid, .signal running (by assumption) stepped, .inr ⟨_, _, _, rfl, ran, .inr ⟨rfl, rfl, .signal _ _ _,
      ⟨rfl, by assumption⟩, by simp only [runEnabled, stepped]; rfl⟩⟩⟩
  · split at ran
    · obtain ⟨_, more, ran⟩ := spend_ok ran
      cases fuel <;> cases more
      obtain ⟨mid, stepped, ran⟩ := bind_ok ran
      exact .inr ⟨_, mid, .token running (by assumption) (by assumption) stepped, .inr ⟨_, _, _, rfl, ran,
        .inr ⟨rfl, rfl, .token _ _, ⟨by assumption, by assumption⟩, by simp only [runEnabled, stepped]; rfl⟩⟩⟩
    · split at ran
      · obtain ⟨_, more, ran⟩ := spend_ok ran
        cases fuel <;> cases more
        split at ran
        · simp at ran
        · obtain ⟨mid, stepped, ran⟩ := bind_ok ran
          exact .inr ⟨_, mid, .idle running (by assumption) (by assumption) (by assumption) (by assumption) stepped,
            .inr ⟨_, _, _, rfl, ran, .inr ⟨rfl, rfl, .idle _, ⟨by assumption, by assumption, by assumption⟩, by
              rename_i keyed _
              simp only [runEnabled, keyed, stepped]; rfl⟩⟩⟩
      · obtain ⟨found, offered, ran⟩ := bind_ok ran
        split at ran
        · obtain ⟨_, more, ran⟩ := spend_ok ran
          cases fuel <;> cases more
          obtain ⟨⟨unit, mid⟩, fired, ran⟩ := bind_ok ran
          exact .inr ⟨unit, mid, closureStep_join running fired, .inr ⟨_, _, _, rfl, ran,
            .inl ⟨_, .inr ⟨rfl, by assumption, by assumption, by assumption, offered⟩, fired⟩⟩⟩
        · have quiet : Quiescent hooks ctx log state := ⟨by assumption, by assumption, by assumption, offered⟩
          split at ran
          · obtain ⟨_, _, ran⟩ := spend_ok ran
            obtain ⟨mid, stepped, ran⟩ := bind_ok ran
            cases ran
            have idle := ‹(state.idle State.root && state.queuedSignals.isEmpty) = true›
            simp only [Bool.and_eq_true] at idle
            exact .inr ⟨_, mid, .finish running quiet.1 quiet.2.1 quiet.2.2.1 offered idle.1 idle.2 stepped,
              .inl ⟨rfl, rfl, rfl, quiet, idle.1, idle.2, stepped⟩⟩
          · cases ran
            exact .inl ⟨rfl, .inr ⟨rfl, quiet, by simpa using ‹¬(state.idle State.root && state.queuedSignals.isEmpty) = true›⟩⟩

/-- **A closure fails on a bound, or at an entry of its loop as the unit it runs there does.** -/
theorem settle_error {hooks : Hooks} {ctx : Ctx} {failure : Failure} : ∀ {fuel work : Nat} {log : RunLog}
    {round : List SlotKey} {entered : State}, settle hooks ctx fuel work log round entered = .error failure →
    failure = .unsupported "closure-bound" ∨ ∃ log' round' state,
      Enters hooks ctx log round { entered with reporting := [] } log' round' state ∧ state.status = .running ∧
        EntryFails hooks ctx log' round' state failure := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro work log round entered ran
    unfold settle at ran
    generalize ({ entered with reporting := [] } : State) = state at ran ⊢
    -- The unit run here fails, or the entry after it leads to the failure.
    have stops (running : state.status = .running) (fails : EntryFails hooks ctx log round state failure) :
        ∃ log' round' s, Enters hooks ctx log round state log' round' s ∧ State.status s = .running ∧
          EntryFails hooks ctx log' round' s failure := ⟨_, _, _, .refl _ _ _, running, fails⟩
    have goes {fuel' work : Nat} {later : List SlotKey} {unit : UnitKey} {mid : State} (fewer : fuel' < fuel)
        (enter : ∀ {log' round' s}, Enters hooks ctx (log.record unit) later { mid with reporting := [] } log' round' s →
          Enters hooks ctx log round state log' round' s)
        (ran : settle hooks ctx fuel' work (log.record unit) later mid = .error failure) :
        failure = .unsupported "closure-bound" ∨ ∃ log' round' s, Enters hooks ctx log round state log' round' s ∧
          State.status s = .running ∧ EntryFails hooks ctx log' round' s failure :=
      (ih fuel' fewer ran).imp id fun ⟨log', round', s, rest⟩ => ⟨log', round', s, enter rest.1, rest.2⟩
    dsimp only at ran
    split at ran
    · cases ran
    have running : state.status = .running := by simpa using ‹¬(!state.status.isRunning) = true›
    split at ran
    · refine spend_error_or ran fun _ more ran => ?_
      cases fuel <;> cases more
      rcases bind_error ran with fails | ⟨⟨unit, mid⟩, fired, ran⟩
      · exact .inr (stops running (.join (.inl rfl) fails))
      · exact goes (Nat.lt_succ_self _) (.join running (.inl rfl) fired) ran
    split at ran
    · rename_i first
      refine spend_error_or ran fun _ more ran => ?_
      cases fuel <;> cases more
      rcases bind_error ran with fails | ⟨mid, stepped, ran⟩
      · exact .inr (stops running (.pick (enabled := .signal _ _ _) ⟨rfl, first⟩ (by simp only [runEnabled, fails]; rfl)))
      · exact goes (Nat.lt_succ_self _) (.pick (enabled := .signal _ _ _) running ⟨rfl, first⟩ (.signal running first stepped)
          (by simp only [runEnabled, stepped]; rfl)) ran
    · rename_i unsignalled
      split at ran
      · rename_i next
        refine spend_error_or ran fun _ more ran => ?_
        cases fuel <;> cases more
        rcases bind_error ran with fails | ⟨mid, stepped, ran⟩
        · exact .inr (stops running (.pick (enabled := .token _ _) ⟨unsignalled, next⟩ (by simp only [runEnabled, fails]; rfl)))
        · exact goes (Nat.lt_succ_self _) (.pick (enabled := .token _ _) running ⟨unsignalled, next⟩
            (.token running unsignalled next stepped) (by simp only [runEnabled, stepped]; rfl)) ran
      · rename_i untokened
        split at ran
        · rename_i idle
          refine spend_error_or ran fun _ more ran => ?_
          cases fuel <;> cases more
          split at ran
          · rename_i unkeyed
            cases ran
            exact .inr (stops running (.pick (enabled := .idle _) ⟨unsignalled, untokened, idle⟩ (by
              simp only [runEnabled, unkeyed])))
          · rename_i keyed
            rcases bind_error ran with fails | ⟨mid, stepped, ran⟩
            · exact .inr (stops running (.pick (enabled := .idle _) ⟨unsignalled, untokened, idle⟩ (by
                simp only [runEnabled, keyed, fails]; rfl)))
            · exact goes (Nat.lt_succ_self _) (.pick (enabled := .idle _) running ⟨unsignalled, untokened, idle⟩
                (.idle running unsignalled untokened idle keyed stepped) (by simp only [runEnabled, keyed, stepped]; rfl)) ran
        · rename_i unidle
          rcases bind_error ran with fails | ⟨found, offered, ran⟩
          · exact .inr (stops running (.ready fails))
          · split at ran
            · have fires : Fires hooks ctx log [] state (_ :: _) := .inr ⟨rfl, unsignalled, untokened, unidle, offered⟩
              refine spend_error_or ran fun _ more ran => ?_
              cases fuel <;> cases more
              rcases bind_error ran with fails | ⟨⟨unit, mid⟩, fired, ran⟩
              · exact .inr (stops running (.join fires fails))
              · exact goes (Nat.lt_succ_self _) (.join running fires fired) ran
            · split at ran
              · refine spend_error_or ran fun _ _ ran => ?_
                rcases bind_error ran with fails | ⟨_, _, ran⟩
                · exact .inr (stops running (.finish ⟨unsignalled, untokened, unidle, offered⟩ fails))
                · cases ran
              · cases ran

/-- The induction principle of a closure over its run log: an invariant of the run log and the state that every closure
micro-step preserves, the log gaining the unit it ran, and that emptying the reach reports keeps, is preserved by
`Step.settle`, whatever its fuel and work bounds and the joins of a round it still has to fire; a closure that stops on
either bound commits nothing. -/
theorem settle_induction_log {hooks : Hooks} {ctx : Ctx} (invariant : RunLog → State → Prop)
    (preserved : ∀ log unit before after, invariant log before → ClosureStep hooks ctx log unit before after →
      invariant (log.record unit) after)
    (cleared : ∀ log state, invariant log state → invariant log { state with reporting := [] }) :
    ∀ (fuel work : Nat) (log : RunLog) (round : List SlotKey) (state : State) (after : State × RunLog), invariant log state →
      settle hooks ctx fuel work log round state = .ok after → invariant after.2 after.1 := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro work log round entered after entering ran
    have holds := cleared _ _ entering
    rcases settle_entry rfl ran with ⟨rfl, _⟩ | ⟨unit, mid, stepped, ⟨_, rfl, _⟩ | ⟨_, _, _, next⟩⟩
    · exact holds
    · exact preserved _ _ _ _ holds stepped
    · obtain ⟨more, later, _⟩ := next
      subst more; exact ih _ (Nat.lt_succ_self _) _ _ _ _ _ (preserved _ _ _ _ holds stepped) later

/-- The induction principle of a closure: an invariant that every closure micro-step preserves, and that emptying the
reach reports keeps, is preserved by `Step.settle`, whatever its run log, fuel and work bounds and the joins of a round it
still has to fire; a closure that stops on either bound commits nothing. -/
theorem settle_induction {hooks : Hooks} {ctx : Ctx} (invariant : State → Prop)
    (preserved : ∀ log unit before after, invariant before → ClosureStep hooks ctx log unit before after → invariant after)
    (cleared : ∀ state, invariant state → invariant { state with reporting := [] }) :
    ∀ (fuel work : Nat) (log : RunLog) (round : List SlotKey) (state : State) (after : State × RunLog), invariant state →
      settle hooks ctx fuel work log round state = .ok after → invariant after.1 :=
  settle_induction_log (fun _ state => invariant state) (fun log unit before after holds step =>
    preserved log unit before after holds step) fun _ state holds => cleared state holds

/-- A committed closure stopped where `Step.settle` stops: at a state that is not running, at a quiescent state whose
root is busy or that still queues a signal, or with the instance's completion micro-step from a quiescent state whose
root is idle and that queues no signal, the log gaining that unit. Which hooks `Step.conclude` then runs decides the
completed state's status, so it is not stated here. -/
theorem settle_ok_settled {hooks : Hooks} {ctx : Ctx} : ∀ {fuel work : Nat} {log : RunLog} {round : List SlotKey} {state : State}
    {after : State × RunLog}, settle hooks ctx fuel work log round state = .ok after → after.1.status ≠ .running ∨
      (Quiescent hooks ctx after.2 after.1 ∧ (after.1.idle State.root && after.1.queuedSignals.isEmpty) = false) ∨
      ∃ last earlier, Quiescent hooks ctx earlier last ∧ last.idle State.root = true ∧ last.queuedSignals.isEmpty = true ∧
        microStep hooks (settleCtx ctx earlier last) (.ofRoot (.idle [])) (.idle State.root) none State.root
          (fun state => .ok (endInstance (settleCtx ctx earlier last).positionLe .completed none state)) last = .ok after.1 ∧
        after.2 = earlier.record (.ofRoot (.idle [])) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro work log round entered after ran
    rcases settle_entry rfl ran with
      ⟨rfl, stopped | ⟨_, quiet⟩⟩ | ⟨_, _, _, ⟨rfl, rfl, _, ends⟩ | ⟨_, _, _, next⟩⟩
    · exact .inl stopped
    · exact .inr (.inl quiet)
    · obtain ⟨quiet, idle, unsignalled, stepped⟩ := ends
      exact .inr (.inr ⟨_, log, quiet, idle, unsignalled, stepped, rfl⟩)
    · obtain ⟨more, later, _⟩ := next
      subst more; exact ih _ (Nat.lt_succ_self _) later

/-- `Step.nextToken` restated: the earliest queued token, or the latest under `declarationDepthFirst` once no scope
occurrence is idle. -/
theorem nextToken_eq {ctx : Ctx} {log : RunLog} {state : State} :
    nextToken ctx log state =
      match ctx.program.options.branchSchedule with
      | .orderInvariant => earliest log state.queuedTokens
      | .declarationDepthFirst => if (idleScope? ctx state).isSome then none else latest log state.queuedTokens := by
  unfold nextToken; rfl

/-- Under `orderInvariant` the next token is the earliest queued one. -/
theorem nextToken_orderInvariant {ctx : Ctx} {log : RunLog} {state : State}
    (invariant : ctx.program.options.branchSchedule = .orderInvariant) :
    nextToken ctx log state = earliest log state.queuedTokens := by
  rw [nextToken_eq, invariant]

/-- `Step.nextIndexed` restated: `nextToken`'s choice read off the token schedule index, whether an idle scope
occurrence completes first read off the idle index. -/
theorem nextIndexed_eq {ctx : Ctx} {log : RunLog} {queue : TokenQueue} {idle : IdleRanked}
    {state : State} :
    nextIndexed ctx log queue idle state =
      match ctx.program.options.branchSchedule with
      | .orderInvariant => ((queue.next state.queuedTokens false).1, (queue.next state.queuedTokens false).2, idle)
      | .declarationDepthFirst =>
        if (idleIndexed ctx log idle state).1.isSome then (none, queue, (idleIndexed ctx log idle state).2)
        else ((queue.next state.queuedTokens true).1, (queue.next state.queuedTokens true).2,
          (idleIndexed ctx log idle state).2) := by
  unfold nextIndexed; rfl

theorem settleFrom_eq {hooks : Hooks} {ctx : Ctx} {fuel work : Nat} {unit : UnitKey} {start state : State} :
    settleFrom hooks ctx fuel work unit start state =
      settleIndexed hooks ctx fuel work (RunLog.record {} unit) [] (TokenQueue.ofQueued (RunLog.record {} unit) state.queuedTokens)
        (IdleRanked.seeded ctx.program.options.branchSchedule (RunLog.record {} unit) state)
        (seededRuns ctx.program.options.branchSchedule (RunLog.record {} unit) state)
        (OfferQueue.markReported unit state { pending := start.offerSeed }) { state with reporting := [] } := by
  unfold settleFrom; rfl

/-- Two binds of one outcome agree when their continuations agree on its value. -/
private theorem bind_congr_ok {ε α β : Type} {x : Except ε α} {f g : α → Except ε β} (same : ∀ a, x = .ok a → f a = g a) :
    x >>= f = x >>= g := by
  cases x with
  | error => rfl
  | ok a => exact same a rfl

/-- `Step.settleIndexed` runs as `Step.settle` along a relation `R` of the run log, the token schedule index, the idle
index, the settle record, the offer queue and the state under which each body's context is the one `Step.settle` builds
(`settleCtx`), the indexes' reads of the next token, of the next idle scope occurrence and of a rest's round agree with
`Step.nextToken`, `Step.idleScope?` and `Step.readyJoins` and keep `R`, and that every closure micro-step keeps, the
indexes adding the places of the tokens the micro-step queued (`TokenQueue.ran`) and of the scope occurrences it
reported (`IdleRanked.reported`), the record re-reading the arrivals it reported (`rereadRuns`) and the queue taking
pending the scope occurrences it reported (`OfferQueue.markReported`), from the micro-step's result with its
reach reports emptied; `R` holds only of a state that reports nothing (`Unreported`), which `Step.settle` empties
first. -/
theorem settleIndexed_eq_of {hooks : Hooks} {ctx : Ctx}
    (R : RunLog → TokenQueue → IdleRanked → ParkedIndex → OfferQueue → State → Prop)
    (unreported : ∀ log queue idle runs offers state, R log queue idle runs offers state → Unreported state)
    (agree : ∀ log queue idle runs offers state, R log queue idle runs offers state →
      unitCtx ctx log runs = settleCtx ctx log state)
    (next : ∀ log queue idle runs offers state, R log queue idle runs offers state → state.status = .running →
      (nextIndexed ctx log queue idle state).1 = nextToken ctx log state ∧
        R log (nextIndexed ctx log queue idle state).2.1 (nextIndexed ctx log queue idle state).2.2 runs offers
          state)
    (idleNext : ∀ log queue idle runs offers state, R log queue idle runs offers state → state.status = .running →
      (idleIndexed (settleCtx ctx log state) log idle state).1 = idleScope? (settleCtx ctx log state) state ∧
        R log queue (idleIndexed (settleCtx ctx log state) log idle state).2 runs offers state)
    (offer : ∀ log queue idle runs offers state, R log queue idle runs offers state → state.status = .running →
      (readyIndexed hooks (settleCtx ctx log state) log state offers).1 = readyJoins hooks (settleCtx ctx log state) state ∧
        R log queue idle runs (readyIndexed hooks (settleCtx ctx log state) log state offers).2 state)
    (preserved : ∀ log queue idle runs offers unit before after, R log queue idle runs offers before →
      ClosureStep hooks ctx log unit before after →
      R (log.record unit) (queue.ran (log.record unit) unit after.queuedTokens)
        (idle.reported ctx.program.options.branchSchedule (log.record unit) unit after)
        (rereadRuns ctx.program.options.branchSchedule runs (log.record unit) unit after)
        (offers.markReported unit after) { after with reporting := [] }) :
    ∀ (fuel work : Nat) (log : RunLog) (round : List SlotKey) (queue : TokenQueue) (idle : IdleRanked) (runs : ParkedIndex)
      (offers : OfferQueue) (state : State), R log queue idle runs offers state →
      settleIndexed hooks ctx fuel work log round queue idle runs offers state = settle hooks ctx fuel work log round state := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro work log round queue idle runs offers state holds
    -- both closures run a unit with one fewer left, or neither
    have bounded : (match fuel with | 0 => none | fuel + 1 => some (settleIndexed hooks ctx fuel)) = none ↔
        (match fuel with | 0 => none | fuel + 1 => some (settle hooks ctx fuel)) = none := by
      cases fuel <;> simp
    unfold settle settleIndexed
    rw [unreported_eq (unreported _ _ _ _ _ _ holds)]
    dsimp only
    split
    · rfl
    have running : state.status = .running := by simpa using ‹¬(!state.status.isRunning) = true›
    rw [agree _ _ _ _ _ _ holds]
    split
    · refine spend_congr bounded fun _ _ _ more more' => ?_
      cases fuel <;> cases more <;> cases more'
      exact bind_congr_ok fun (unit, after) ran => (settle_unreport _ _ _ _ _).symm ▸
        ih _ (Nat.lt_succ_self _) _ _ _ _ _ _ _ _ (preserved _ _ _ _ _ _ _ _ holds (closureStep_join running ran))
    split
    · next unit signal heads =>
      refine spend_congr bounded fun _ _ _ more more' => ?_
      cases fuel <;> cases more <;> cases more'
      exact bind_congr_ok fun after ran => (settle_unreport _ _ _ _ _).symm ▸ ih _ (Nat.lt_succ_self _) _ _ _ _ _ _ _ _ (preserved _ _ _ _ _ _ _ _ holds (.signal running heads ran))
    · next quiet =>
      obtain ⟨agree, kept⟩ := next log queue idle runs offers state holds running
      revert agree kept
      generalize nextIndexed ctx log queue idle state = triple
      obtain ⟨found, queue', idle'⟩ := triple
      intro agree kept
      simp only at agree kept
      subst agree
      cases chosen : nextToken ctx log state with
      | some pick =>
        obtain ⟨unit, token⟩ := pick
        dsimp only
        refine spend_congr bounded fun _ _ _ more more' => ?_
        cases fuel <;> cases more <;> cases more'
        exact bind_congr_ok fun after ran => (settle_unreport _ _ _ _ _).symm ▸
          ih _ (Nat.lt_succ_self _) _ _ _ _ _ _ _ _ (preserved _ _ _ _ _ _ _ _ kept (.token running quiet chosen ran))
      | none =>
        dsimp only
        obtain ⟨agreeIdle, keptIdle⟩ := idleNext log queue' idle' runs offers state kept running
        revert agreeIdle keptIdle
        generalize idleIndexed (settleCtx ctx log state) log idle' state = pair
        obtain ⟨ready, idle''⟩ := pair
        intro agreeIdle keptIdle
        simp only at agreeIdle keptIdle
        subst agreeIdle
        cases idle : idleScope? (settleCtx ctx log state) state with
        | some scope =>
          dsimp only
          refine spend_congr bounded fun _ _ _ more more' => ?_
          cases fuel <;> cases more <;> cases more'
          split
          · rfl
          · next unit keyed =>
            exact bind_congr_ok fun after ran => (settle_unreport _ _ _ _ _).symm ▸
              ih _ (Nat.lt_succ_self _) _ _ _ _ _ _ _ _ (preserved _ _ _ _ _ _ _ _ keptIdle (.idle running quiet chosen idle keyed ran))
        | none =>
          dsimp only
          obtain ⟨agreeOffer, keptOffer⟩ := offer log queue' idle'' runs offers state keptIdle running
          revert agreeOffer keptOffer
          generalize readyIndexed hooks (settleCtx ctx log state) log state offers = pair
          obtain ⟨found, offers'⟩ := pair
          intro agreeOffer keptOffer
          simp only at agreeOffer keptOffer
          subst agreeOffer
          dsimp only
          refine bind_congr_ok fun found offered => ?_
          split
          · refine spend_congr bounded fun _ _ _ more more' => ?_
            cases fuel <;> cases more <;> cases more'
            exact bind_congr_ok fun (unit, after) ran => (settle_unreport _ _ _ _ _).symm ▸
              ih _ (Nat.lt_succ_self _) _ _ _ _ _ _ _ _ (preserved _ _ _ _ _ _ _ _ keptOffer (closureStep_join running ran))
          · split <;> first | rfl | exact spend_congr bounded fun _ _ _ _ _ => rfl

/-! ## Routing a flow token -/

/-- A committed move of a flow token is one micro-step whose body routes the token along its flow. -/
theorem moveToken_flow {hooks : Hooks} {ctx : Ctx} {unit : UnitKey} {flow : FlowId} {scope : ScopeOccurrenceId}
    {source : Option FlowSource} {state after : State} (ran : moveToken hooks ctx unit (.flow flow scope source) state = .ok after) :
    microStep hooks ctx unit (.arrive flow) (ctx.program.target? flow) scope (arrive hooks ctx flow scope source) state =
      .ok after := by
  simpa [moveToken] using ran

/-- A committed move of a deferred begin is one micro-step whose body begins it, as its `begin` signal would, unless
what it begins in is gone (`perform_stale`). -/
theorem moveToken_begin {hooks : Hooks} {ctx : Ctx} {unit : UnitKey} {request : BeginRequest} {state after : State}
    (ran : moveToken hooks ctx unit (.begin request) state = .ok after) :
    microStep hooks ctx unit (.signal (signalName (.begin request))) none State.root
      (dispatchSignal hooks ctx (.begin request)) state = .ok after := by
  simpa [moveToken] using ran

/-- A committed move of a deferred action is one micro-step whose body runs it (`Step.runDeferred`). -/
theorem moveToken_deferred {hooks : Hooks} {ctx : Ctx} {unit : UnitKey} {scope : ScopeOccurrenceId} {action : DeferredAction}
    {state after : State} (ran : moveToken hooks ctx unit (.deferred scope action) state = .ok after) :
    microStep hooks ctx unit (.signal "deferred") none scope (fun _ => runDeferred action) state = .ok after := by
  simpa [moveToken] using ran

/-- A queued signal runs its work unless what it names is gone (`Step.SignalWork.perform`). -/
theorem dispatchSignal_eq {hooks : Hooks} {ctx : Ctx} {signal : Signal} {state : State} :
    dispatchSignal hooks ctx signal state = (signalWork hooks ctx signal).perform state := by
  simp only [dispatchSignal]

/-- The work of a `write` signal is its hook. -/
theorem writeWork_run {hooks : Hooks} {ctx : Ctx} {scope : ScopeOccurrenceId} {writes : List (String × Value)}
    {writer : Writer} : (signalWork hooks ctx (.write scope writes writer)).run = hooks.writeOutputs ctx scope writes writer := by
  simp [signalWork]

/-- A committed signal unit (`Step.runEnabled`) ran under its own key one micro-step of its signal's work, the signal
taken off the queue. -/
theorem runEnabled_signal {hooks : Hooks} {ctx : Ctx} {unit batch key : UnitKey} {next : Signal} {state after : State}
    (ran : runEnabled hooks ctx (.signal unit next batch) state = .ok (key, after)) :
    key = unit ∧ microStep hooks ctx unit (.signal (signalName next)) none State.root (dispatchSignal hooks ctx next)
      { state with queuedSignals := state.queuedSignals.erase unit } = .ok after := by
  simp only [runEnabled, bind, Except.bind] at ran
  split at ran
  · cases ran
  · rename_i stepped
    cases ran
    exact ⟨rfl, stepped⟩

/-- A committed token unit (`Step.runEnabled`) moved its token under its own key, the token taken off the queue. -/
theorem runEnabled_token {hooks : Hooks} {ctx : Ctx} {unit key : UnitKey} {token : Token} {state after : State}
    (ran : runEnabled hooks ctx (.token unit token) state = .ok (key, after)) :
    key = unit ∧ moveToken hooks ctx unit token (state.takeToken unit) = .ok after := by
  simp only [runEnabled, bind, Except.bind, pure, Except.pure] at ran
  split at ran
  · cases ran
  · rename_i moved
    cases ran
    exact ⟨rfl, moved⟩

/-- A committed idle check (`Step.runEnabled`) completed its scope occurrence in one micro-step under its idle key. -/
theorem runEnabled_idle {hooks : Hooks} {ctx : Ctx} {scope : ScopeOccurrence} {state after : State} {key : UnitKey}
    (ran : runEnabled hooks ctx (.idle scope) state = .ok (key, after)) :
    UnitKey.idleUnit? scope.id = some key ∧
      microStep hooks ctx key (.idle scope.id) scope.element scope.id (completeIdleScope hooks ctx scope) state = .ok after := by
  simp only [runEnabled] at ran
  split at ran
  · cases ran
  · rename_i unit keyed
    simp only [bind, Except.bind, pure, Except.pure] at ran
    split at ran
    · cases ran
    · rename_i stepped
      cases ran
      exact ⟨keyed, stepped⟩

/-- What `Step.settle` committed as a signal, token or idle unit, `Step.runEnabled` commits as that enabled unit, whatever
batch a signal is listed under. -/
theorem runEnabled_ran {hooks : Hooks} {ctx : Ctx} {unit : UnitKey} {state after : State} :
    (∀ {next : Signal} {batch : UnitKey}, microStep hooks ctx unit (.signal (signalName next)) none State.root (dispatchSignal hooks ctx next)
        { state with queuedSignals := state.queuedSignals.erase unit } = .ok after →
      runEnabled hooks ctx (.signal unit next batch) state = .ok (unit, after)) ∧
    (∀ {token : Token}, moveToken hooks ctx unit token (state.takeToken unit) = .ok after →
      runEnabled hooks ctx (.token unit token) state = .ok (unit, after)) ∧
    ∀ {scope : ScopeOccurrence}, UnitKey.idleUnit? scope.id = some unit →
      microStep hooks ctx unit (.idle scope.id) scope.element scope.id (completeIdleScope hooks ctx scope) state = .ok after →
      runEnabled hooks ctx (.idle scope) state = .ok (unit, after) := by
  refine ⟨fun ran => ?_, fun ran => ?_, fun keyed ran => ?_⟩
  · simp only [runEnabled, ran]; rfl
  · simp only [runEnabled, ran]; rfl
  · simp only [runEnabled, keyed, ran]; rfl

/-- Every unit `Step.runEnabled` commits is one micro-step under the key it returns. -/
theorem runEnabled_microStep {hooks : Hooks} {ctx : Ctx} {enabled : Enabled} {state after : State} {key : UnitKey}
    (ran : runEnabled hooks ctx enabled state = .ok (key, after)) :
    ∃ cause element owner body start, microStep hooks ctx key cause element owner body start = .ok after := by
  cases enabled with
  | signal unit next batch =>
    obtain ⟨rfl, stepped⟩ := runEnabled_signal ran
    exact ⟨_, _, _, _, _, stepped⟩
  | token unit token =>
    obtain ⟨rfl, moved⟩ := runEnabled_token ran
    cases token with
    | flow => exact ⟨_, _, _, _, _, moveToken_flow moved⟩
    | begin => exact ⟨_, _, _, _, _, moveToken_begin moved⟩
    | deferred => exact ⟨_, _, _, _, _, moveToken_deferred moved⟩
  | idle scope => exact ⟨_, _, _, _, _, (runEnabled_idle ran).2⟩

/-- The work of a `begin` signal is its begin. -/
theorem beginWork_run {hooks : Hooks} {ctx : Ctx} {request : BeginRequest} :
    (signalWork hooks ctx (.begin request)).run = begin hooks ctx request := by
  simp [signalWork]

/-- A `begin` signal and an `occur` signal name the scope occurrence they begin in, which `Step.stale` reads. -/
theorem beginWork_scopes {hooks : Hooks} {ctx : Ctx} {request : BeginRequest} :
    (signalWork hooks ctx (.begin request)).scopes = [request.scope] := by
  simp [signalWork]

theorem occurWork_scopes {hooks : Hooks} {ctx : Ctx} {element : ElementId} {scope : ScopeOccurrenceId} {leave : Leave}
    {writes : List (String × Value)} {rule : WriteRule} {offers : List WriteEvent} :
    (signalWork hooks ctx (.occur element scope leave writes rule offers)).scopes = [scope] := by
  simp [signalWork]

/-- A committed arrival at the element at the end of the flow runs the flow's take (`TookTo`), which ends it or lets it
go on from `taken`; then it opens the element's `before` job in the token's scope occurrence, which stands, where the
element stands its `asyncBefore` as a job (`Element.jobBefore`), and otherwise begins an occurrence of the element
there. -/
theorem arrive_ok {hooks : Hooks} {ctx : Ctx} {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource}
    {state next : State} (ran : arrive hooks ctx flow scope source state = .ok next) :
    ∃ target, ctx.program.target? flow = some target ∧ ∃ taken goes, TookTo hooks ctx flow scope source state taken goes ∧
      ((goes = false ∧ next = taken) ∨ (goes = true ∧
      (((ctx.program.element? target).any (·.jobBefore) = true ∧ ScopeStands taken scope ∧
          hooks.standBefore ctx target (some flow) scope taken = .ok next) ∨
        ((ctx.program.element? target).any (·.jobBefore) = false ∧
          begin hooks ctx { element := target, scope, incoming := some flow } taken = .ok next)))) := by
  unfold arrive at ran
  split at ran
  · simp at ran
  rename_i target found
  obtain ⟨⟨taken, goes⟩, took, ran⟩ := bind_ok ran
  refine ⟨target, found, taken, goes, takeFlow_ok took, ?_⟩
  cases goes with
  | false => cases ran; exact .inl ⟨rfl, rfl⟩
  | true =>
  refine .inr ⟨rfl, ?_⟩
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at ran
  split at ran
  · rename_i standing
    simp only [bind, Except.bind] at ran
    split at ran
    · cases ran
    rename_i required
    exact .inl ⟨standing, requireScope_stands required, ran⟩
  · rename_i unstanding
    exact .inr ⟨Bool.not_eq_true _ ▸ unstanding, ran⟩

/-! ## Decomposition

What a committed `Step.step` is made of, one phase at a time, each read from one body of `Kernel.Step`: the input's
own transition and the closure (`step_eq`, `onRunning_eq`, from which `Kernel.Laws.Step.Inputs` derives `step_ok` and
`onRunning_ok`), a micro-step's absorbed completion and its transition (`absorb_ok`, `conclude_ok`), the completion
pipeline (`complete_ok`, `continueAfter_ok`) and queued work whose target is gone; a proof never opens `Kernel.Step`. -/

/-- An instance end clears the instance root and records the status and failure. -/
theorem endInstance_eq {status : InstanceStatus} {failure : Option InstanceFailure} {state : State} :
    endInstance le status failure state = { state.clearInside le State.root with status, failure } := by
  simp only [endInstance]

/-! ### The inputs' bodies

Each input body of `Kernel.Step` restated whole, so `Kernel.Laws.Step.Inputs` reads what a committed or rejected input
ran without opening `Kernel.Step`; it restates the bodies of `Kernel.Step.Inputs` itself. -/

theorem step_eq {hooks : Hooks} {program : Program} {before : Option State} {input : Input} :
    step hooks program before input =
      let ctx := { issuerContext hooks program (inputHead input).2.2.2.1 (inputAnswers input) with
        conditionChoices := (inputHead input).2.2.1 }
      match input with
      | .start payload =>
        match before with
        | some _ => .error (.rejected "instance-already-started")
        | none => do
          let start ← chooseStart payload.startEvent (← admittedStartsFired hooks ctx payload)
          let initial ← advanceClock payload.atMs
            ((State.initial payload.instanceId (startVariables program payload) payload.businessKey).queueBatch
              (.ofRoot .seed))
          admitHead hooks ctx .start payload.transients
          let unit := UnitKey.ofRoot .input
          boundIdentities ctx.program.options.bounds.instanceIdentityBytes =<< orderJournal ctx.program.options.branchSchedule initial
            (settleFrom hooks ctx (closureBound ctx) (closureWorkBound ctx) unit initial (← microStep hooks ctx unit
            (.input .start) (some start) State.root (beginRoot hooks ctx start payload.trigger)
            initial))
      | .command data =>
        let ctx := withTakeOrder ctx before .lastFirst (commandResumed? ctx · data)
        onRunning hooks ctx input before (command hooks ctx data)
      | .deliver data =>
        let ctx := withTakeOrder ctx before .lastFirst (deliveredResumed? hooks ctx data)
        onRunning hooks ctx input before fun state => do
          let (item, fired) ← hooks.delivered ctx data state
          fireItem hooks ctx item fired state
      | .timerFire data =>
        let ctx := withTakeOrder ctx before .lastFirst fun state => (timerItem? ctx state data.occurrence).bind (firedResumed? ctx state)
        let fired := onRunning hooks ctx input before fun state =>
          match timerItem? ctx state data.occurrence with
          | none => .error (.rejected "unknown-timer")
          | some item => fireItem hooks ctx item (.timer data.logicalTimeMs) state
        jobRun ctx.program.options.continuationFailure fired fun element code =>
          onRunning hooks ctx input before (jobFailure hooks ctx data element code)
      | .effectResult data =>
        let ctx := { withTakeOrder ctx before .declared (effectResumed? ctx · data) with userUnknown := true }
        effectContinuation ctx data fun data =>
          onRunning hooks ctx (.effectResult data) before (deliverEffectResult hooks ctx data)
      | .cancelInstance data => cancelInstance data := by
  unfold step; rfl

/-- `Step.admittedStartsFired` restated: a start's submitted values are admitted and its form checked before its starts
are fired. -/
theorem admittedStartsFired_eq {hooks : Hooks} {ctx : Ctx} {input : StartInput} :
    admittedStartsFired hooks ctx input =
      (admitValues ctx.program.options.bounds (input.variables.map (·.2)) *>
        (startForm input *> hooks.startsFired ctx input)) := by
  unfold admittedStartsFired; rfl

theorem onRunning_eq {hooks : Hooks} {ctx : Ctx} {input : Input} {before : Option State}
    {transition : State → Outcome} :
    onRunning hooks ctx input before transition =
      (match before with
      | none => .error (.rejected "instance-not-started")
      | some state =>
        if !state.status.isRunning then .error (.rejected "instance-not-running")
        else do
          let (tag, at?, _, _, transients) := inputHead input
          let start ← advanceClock at? { state with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := state.nextOrder }
          admitHead hooks ctx tag transients
          let unit := UnitKey.ofRoot .input
          boundIdentities ctx.program.options.bounds.instanceIdentityBytes =<< orderJournal ctx.program.options.branchSchedule start
            (settleFrom hooks ctx (closureBound ctx) (closureWorkBound ctx) unit start
            (← microStep hooks ctx unit (.input tag) none State.root transition start))) := by
  unfold onRunning; rfl

/-- A micro-step of a unit the closure has not run whose body rejects rejects: no transaction boundary turns a rejection into another failure
(`Step.deferred`). -/
theorem microStep_rejected {hooks : Hooks} {ctx : Ctx} {unit : UnitKey} {cause : Cause} {element : Option ElementId}
    {owner : ScopeOccurrenceId} {body : State → Outcome} {state : State} {code : String}
    (unrun : state.transitions.contains unit = false) (unseeded : unit ≠ .ofRoot .seed)
    (rejected : body { state with issuing := unit, issueNext := 0 } = .error (.rejected code)) :
    microStep hooks ctx unit cause element owner body state = .error (.rejected code) := by
  simp [microStep, bind, Except.bind, unrun, unseeded, rejected, deferred_rejected, Except.mapError]

/-- A micro-step of a unit the closure has not run whose body fails with an invariant failure fails with it, after a transaction boundary too (#148). -/
theorem microStep_invariant {hooks : Hooks} {ctx : Ctx} {unit : UnitKey} {cause : Cause} {element : Option ElementId}
    {owner : ScopeOccurrenceId} {body : State → Outcome} {state : State} {code : String}
    (unrun : state.transitions.contains unit = false) (unseeded : unit ≠ .ofRoot .seed)
    (faulted : body { state with issuing := unit, issueNext := 0 } = .error (.semanticFailure .invariant code)) :
    microStep hooks ctx unit cause element owner body state = .error (.semanticFailure .invariant code) := by
  simp [microStep, bind, Except.bind, unrun, unseeded, faulted, deferred_invariant, Except.mapError]

/-- A committed absorb left the micro-step's state as it was, or ran the micro-step's sole completion after taking it
off the queue. -/
theorem absorb_ok {hooks : Hooks} {ctx : Ctx} {before : Nat} {state after : State}
    (ran : absorb hooks ctx before state = .ok after) :
    after = state ∨ ∃ occurrence leave writes rule, state.batchSignals.drop before = [.complete occurrence leave writes rule] ∧
      complete hooks ctx occurrence leave writes rule [] { state with batchSignals := state.batchSignals.take before } = .ok after := by
  unfold absorb at ran
  split at ran
  · rename_i sole queued
    dsimp only at ran
    split at ran
    · rename_i completion
      have completion := (Bool.and_eq_true _ _ ▸ (Bool.and_eq_true _ _ ▸ completion).1).1
      cases sole <;> simp only [signalWork, Bool.false_eq_true] at completion
      exact .inr ⟨_, _, _, _, queued, by simpa [signalWork] using (perform_ok ran).2.2⟩
    · exact .inl (Except.ok.inj ran).symm
  · exact .inl (Except.ok.inj ran).symm

/-- A signal whose work completes the one occurrence `body` is the completion of `body` (`completed?`). -/
theorem signalWork_completed {hooks : Hooks} {ctx : Ctx} {signal : Signal} {body : OccurrenceId}
    (completes : (signalWork hooks ctx signal).completion = true) (acts : (signalWork hooks ctx signal).acts = [body]) :
    completed? signal = some body := by
  cases signal <;> simp [signalWork] at completes
  simp only [signalWork, List.cons.injEq, and_true] at acts
  rw [acts, completed?_complete]

/-- A compensation run's readiness is keyed under its run's readiness root (`Step.readyKey?`). -/
theorem groupsReadied_of {hooks : Hooks} {ctx : Ctx} {written : State} {groups : List (Option UnitKey)}
    (keyed : written.batchSignals.mapM (fun signal => groupKey? ctx written (signalWork hooks ctx signal)) = .ok groups) :
    GroupsReadied written fun index => groups[index]?.join := fun index scope trigger ordinal record key found run rooted => by
  obtain ⟨grouped, keyedAt, at_⟩ := groupKeys_at keyed index _ found
  rw [groupKey_ready (by simp [signalWork]) (by simp [signalWork]) run rooted] at keyedAt
  cases keyedAt
  simp [at_]

/-- The group roots `Step.conclude` computes for a batch are its completions' finish roots and its readiness works'
roots (`GroupsRoots`), whether or not they are fresh. -/
theorem groupsRoots_of {hooks : Hooks} {ctx : Ctx} {written : State} {groups : List (Option UnitKey)}
    (keyed : written.batchSignals.mapM (fun signal => groupKey? ctx written (signalWork hooks ctx signal)) = .ok groups) :
    GroupsRoots written fun index => groups[index]?.join := fun index key found => by
  obtain ⟨signal, queued, grouped⟩ := groupKeys_each (fun _ _ => groupKey_keyed) keyed index key found
  rcases grouped with ⟨completes, rooted⟩ | ⟨scope, trigger, ordinal, readied⟩
  · cases signal <;> simp only [signalWork, Bool.false_eq_true] at completes
    exact .inl ⟨⟨_, _, _, _, queued⟩, rooted⟩
  · cases signal
    case compensationReady =>
      simp only [signalWork, Option.some.injEq, Prod.mk.injEq] at readied
      obtain ⟨⟨rfl, rfl, rfl⟩, run⟩ := readied
      exact .inr ⟨_, _, _, queued, run⟩
    all_goals simp [signalWork] at readied

/-- What a conclusion runs before it journals: the cancelled occurrences' end listeners, then, where the micro-step
stopped the instance, its process's end listeners (`Step.processEnd`). -/
def Notified (hooks : Hooks) (ctx : Ctx) (state folded : State) : Prop :=
  ∃ cancelled, state.draft.cancelled.foldlM (fun state occurrence => hooks.cancelled ctx occurrence state) state =
    .ok cancelled ∧ processEnd hooks ctx cancelled = .ok folded

/-- A running instance's conclusion runs no process listener. -/
theorem processEnd_running {hooks : Hooks} {ctx : Ctx} {state : State} (running : state.status = .running) :
    processEnd hooks ctx state = .ok state := by
  simp only [processEnd, running, Laws.State.endMark?_running]

/-- A conclusion's notices, read off: the cancelled end listeners' fold, then `Step.processEnd`. -/
theorem Notified.parts {hooks : Hooks} {ctx : Ctx} {state folded : State} (notified : Notified hooks ctx state folded) :
    ∃ cancelled, state.draft.cancelled.foldlM (fun state occurrence => hooks.cancelled ctx occurrence state) state =
      .ok cancelled ∧ processEnd hooks ctx cancelled = .ok folded := notified

/-- `Step.processEnd` runs the process's listeners or nothing. -/
theorem processEnd_ok {hooks : Hooks} {ctx : Ctx} {state after : State} (ran : processEnd hooks ctx state = .ok after) :
    after = state ∨ ∃ event, hooks.processListen ctx event State.root state = .ok after := by
  unfold processEnd at ran
  split at ran
  · exact .inl (Except.ok.inj ran).symm
  all_goals exact .inr ⟨_, ran⟩

/-- A committed transition journalled the draft under its unit, emptied the draft and the write log,
told `Hooks.cancelled` of each cancelled occurrence in order and, where it stopped the instance, `Hooks.processListen`
(`Notified`), then `Hooks.written` of the writes, queued the releases they may make (`Offers`), queued the batches
under its unit, a body's finish and a compensation run's readiness under their group roots (`grouped`, DC30), and reset the issuer to the seed's (DC12). -/
theorem conclude_ok {hooks : Hooks} {ctx : Ctx} {unit : UnitKey} {cause : Cause} {element : Option ElementId}
    {owner : ScopeOccurrenceId} {state after : State} (ran : conclude hooks ctx unit cause element owner state = .ok after) :
    ∃ (folded written : State) (grouped : Nat → Option UnitKey),
      Notified hooks ctx state folded ∧
      Offers hooks ctx (folded.writes.drop folded.draft.offered) folded.writes
        { folded with
          transitions := folded.transitions.insert unit
            (folded.draft.transition cause element owner),
          offerRounds := folded.offerCounted unit, draft := {}, writes := [] } written ∧
      (GroupsRoots written grouped ∧ GroupsQueued written grouped) ∧
      after = { written.queueBatch unit grouped with issuing := .ofRoot .seed, issueNext := 0 } := by
  unfold conclude at ran
  obtain ⟨cancelled, fold, ran⟩ := bind_ok ran
  obtain ⟨folded, ended, ran⟩ := bind_ok ran
  rw [journalDraft_eq] at ran
  obtain ⟨offered, wrote, ran⟩ := bind_ok ran
  obtain ⟨groups, keyed, ran⟩ := bind_ok ran
  split at ran
  · cases ran
  rename_i passed
  split at ran
  · cases ran
  obtain ⟨unqueued, apart⟩ := groupsFresh_spec (by simpa using passed)
  refine ⟨folded, _, _, ⟨cancelled, fold, ended⟩, ⟨offered, wrote, rfl⟩, ⟨groupsRoots_of keyed, ⟨fun index key found => ?_,
    ⟨fun index key found inside => ?_, apart⟩, groupsReadied_of keyed⟩⟩, (Except.ok.inj ran).symm⟩
  · rcases groupKeys_rooted keyed index key found with ⟨_, _, _, rooted⟩ | ⟨_, _, _, rooted⟩
    · exact Laws.State.finishUnit_apart rooted
    · exact Laws.State.readyUnit_apart rooted
  · rw [Std.ExtTreeMap.mem_iff_contains, unqueued index key found] at inside
    cases inside

/-- A committed transition queued a compensation run's readiness only where the run stood when the batch was keyed
(`groupKey_run`): what `conclude_ok` leaves out, since `GroupsReadied` speaks of a run it is given. -/
theorem conclude_ready {hooks : Hooks} {ctx : Ctx} {unit : UnitKey} {cause : Cause} {element : Option ElementId}
    {owner : ScopeOccurrenceId} {state after : State} (ran : conclude hooks ctx unit cause element owner state = .ok after) :
    ∃ (folded written : State) (grouped : Nat → Option UnitKey),
      Notified hooks ctx state folded ∧
      Offers hooks ctx (folded.writes.drop folded.draft.offered) folded.writes
        { folded with
          transitions := folded.transitions.insert unit
            (folded.draft.transition cause element owner),
          offerRounds := folded.offerCounted unit, draft := {}, writes := [] } written ∧
      (∀ scope trigger ordinal, Signal.compensationReady scope trigger ordinal ∈ written.batchSignals →
        ∃ record, written.slots.compensation.runMap.get? { scope, trigger } = some record) ∧
      after = { written.queueBatch unit grouped with issuing := .ofRoot .seed, issueNext := 0 } := by
  unfold conclude at ran
  obtain ⟨cancelled, fold, ran⟩ := bind_ok ran
  obtain ⟨folded, ended, ran⟩ := bind_ok ran
  rw [journalDraft_eq] at ran
  obtain ⟨offered, wrote, ran⟩ := bind_ok ran
  obtain ⟨groups, keyed, ran⟩ := bind_ok ran
  split at ran
  · cases ran
  split at ran
  · cases ran
  refine ⟨folded, _, _, ⟨cancelled, fold, ended⟩, ⟨offered, wrote, rfl⟩, fun scope trigger ordinal inside => ?_,
    (Except.ok.inj ran).symm⟩
  obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp inside
  obtain ⟨_, keyedAt, -⟩ := groupKeys_at keyed index _ found
  exact groupKey_run (ordinal := ordinal) (work := signalWork hooks ctx (.compensationReady scope trigger ordinal)) (by simp [signalWork])
    (by simp [signalWork]) keyedAt

/-- A micro-step whose batch's group roots are not fresh, two sharing a key or one already queued
(`groupsFresh_repeat`), fails as an invariant failure instead of committing a batch with a signal overwritten. The law
that no reachable micro-step queues such a batch is issue #196's L2. -/
theorem conclude_collision {hooks : Hooks} {ctx : Ctx} {unit : UnitKey} {cause : Cause} {element : Option ElementId}
    {owner : ScopeOccurrenceId} {state cancelled notified offered : State} {groups : List (Option UnitKey)}
    (folded : state.draft.cancelled.foldlM (fun state occurrence => hooks.cancelled ctx occurrence state) state = .ok cancelled)
    (ended : processEnd hooks ctx cancelled = .ok notified)
    (wrote : hooks.written ctx (notified.writes.drop notified.draft.offered) (journalDraft unit cause element owner notified)
      = .ok offered)
    (keyed : (queueReleases ctx notified.writes offered).batchSignals.mapM
      (fun signal => groupKey? ctx (queueReleases ctx notified.writes offered) (signalWork hooks ctx signal)) = .ok groups)
    (stale : groupsFresh (queueReleases ctx notified.writes offered) groups = false) :
    conclude hooks ctx unit cause element owner state = .error (.semanticFailure .invariant "group-key-collision") := by
  simp only [conclude, bind, Except.bind, folded, ended, wrote, keyed, stale, Bool.not_false, ite_true]

/-- A micro-step runs forward through its body, absorb and conclusion: `microStep_ok` read backwards. -/
theorem microStep_of {hooks : Hooks} {ctx : Ctx} {unit : UnitKey} {cause : Cause} {element : Option ElementId}
    {owner : ScopeOccurrenceId} {body : State → Outcome} {state next absorbed after : State}
    (fresh : state.transitions.contains unit = false) (unseeded : unit ≠ .ofRoot .seed)
    (ran : body { state with issuing := unit, issueNext := 0 } = .ok next)
    (absorbs : absorb hooks ctx state.batchSignals.length next = .ok absorbed)
    (concludes : conclude hooks ctx unit cause element owner absorbed = .ok after) :
    microStep hooks ctx unit cause element owner body state = .ok after := by
  have notSeed : (unit == UnitKey.ofRoot .seed) = false := by simpa using unseeded
  simp only [microStep, fresh, notSeed, Bool.false_or, Bool.false_eq_true, ite_false, bind, Except.bind, ran,
    deferred_pass, absorbs, concludes, Except.mapError]

/-- A body that enqueued no lone signal, two or more included, leaves nothing to absorb. -/
theorem absorb_unsole {hooks : Hooks} {ctx : Ctx} {before : Nat} {state : State}
    (several : ∀ sole, state.batchSignals.drop before ≠ [sole]) : absorb hooks ctx before state = .ok state := by
  unfold absorb
  split
  · rename_i sole same; exact absurd same (several sole)
  · rfl

/-- A body that enqueued no signal leaves nothing to absorb. -/
theorem absorb_quiet {hooks : Hooks} {ctx : Ctx} {before : Nat} {state : State}
    (none_ : state.batchSignals.drop before = []) : absorb hooks ctx before state = .ok state := absorb_unsole (by simp [none_])

/-- An offered join firing leaves its completions queued, a lone one included (DC22). -/
theorem absorb_offered {hooks : Hooks} {ctx : Ctx} {before : Nat} {state : State} (firing : offerFiring ctx state = true) :
    absorb hooks ctx before state = .ok state := by
  unfold absorb
  split <;> simp [firing]

/-- A transition that cancelled nothing and left the instance running, under hooks whose notification of its writes
changes nothing, is its journalled draft with the batches queued under its unit and the issuer reset (`conclude_ok`,
forward). -/
theorem conclude_quiet {hooks : Hooks} {ctx : Ctx} {unit : UnitKey} {cause : Cause} {element : Option ElementId}
    {owner : ScopeOccurrenceId} {state : State} (quiet : ∀ t, hooks.written ctx state.writes t = .ok t)
    (clean : state.draft.cancelled = []) (unsignalled : state.batchSignals = []) (unwritten : state.writes = [])
    (running : state.status = .running) :
    conclude hooks ctx unit cause element owner state = .ok
      { ({ state with
          transitions := state.transitions.insert unit
            (state.draft.transition cause element owner),
          offerRounds := state.offerCounted unit, draft := {}, writes := [] } : State).queueBatch unit with issuing := .ofRoot .seed, issueNext := 0 } := by
  unfold conclude
  have quiet : ∀ t, hooks.written ctx [] t = .ok t := unwritten ▸ quiet
  simp only [journalDraft_eq, clean, List.foldlM_nil, processEnd, running, Laws.State.endMark?_running, pure, Except.pure, bind, Except.bind, unwritten, List.drop_nil, quiet,
    queueReleases_nil, unsignalled, List.mapM_nil, List.getElem?_nil, Option.join_none, groupsFresh_nil,
    Bool.not_true, Bool.false_eq_true, ite_false, List.map_nil, writeAheadOfEnd_nil]

/-- A transition that cancelled nothing and left the instance running, under hooks whose write notification changes
nothing, whose batch's signals take no group root (`groupKey?`: no body's finish and no compensation readiness, DC30),
is its journalled draft with the batches queued under its unit, each signal at its index, and the issuer reset
(`conclude_quiet` for a batch with signals), which queues no change ahead of what it ends (`ordered`, `writeAheadOfEnd`). -/
theorem conclude_ungrouped {hooks : Hooks} {ctx : Ctx} {unit : UnitKey} {cause : Cause} {element : Option ElementId}
    {owner : ScopeOccurrenceId} {state : State} (quiet : ∀ writes t, hooks.written ctx writes t = .ok t)
    (clean : state.draft.cancelled = []) (running : state.status = .running)
    (ordered : writeAheadOfEnd (journalDraft unit cause element owner state) (state.batchSignals.map (signalWork hooks ctx)) = false)
    (unreleased : queueReleases ctx state.writes (journalDraft unit cause element owner state) =
      journalDraft unit cause element owner state)
    (ungrouped : ∀ signal ∈ state.batchSignals,
      groupKey? ctx (journalDraft unit cause element owner state) (signalWork hooks ctx signal) = .ok none) :
    conclude hooks ctx unit cause element owner state =
      .ok { (journalDraft unit cause element owner state).queueBatch unit with issuing := .ofRoot .seed, issueNext := 0 } := by
  have signals : (journalDraft unit cause element owner state).batchSignals = state.batchSignals := by
    rw [journalDraft_eq]
  have keyed : ∀ l : List Signal, (∀ signal ∈ l,
      groupKey? ctx (journalDraft unit cause element owner state) (signalWork hooks ctx signal) = .ok none) →
      l.mapM (fun signal => groupKey? ctx (journalDraft unit cause element owner state) (signalWork hooks ctx signal)) =
        .ok (l.map fun _ => none) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons first rest ih =>
      intro each
      simp only [List.mapM_cons, each first (by simp), ih (fun signal member => each signal (by simp [member])), bind,
        Except.bind, pure, Except.pure, List.map_cons]
  have fresh : ∀ (t : State) (l : List Signal), groupsFresh t (l.map fun _ => none) = true := by
    intro t l
    induction l with
    | nil => exact groupsFresh_nil t
    | cons _ _ ih => simp only [List.map_cons, groupsFresh_none, ih]
  unfold conclude
  simp only [clean, List.foldlM_nil, processEnd, running, Laws.State.endMark?_running, pure, Except.pure, bind, Except.bind, quiet, unreleased, signals,
    keyed _ ungrouped, fresh, Bool.not_true, Bool.false_eq_true, ite_false, ordered]
  have grouped : (fun (index : Nat) => (state.batchSignals.map fun _ => (none : Option UnitKey))[index]?.join) =
      fun _ => none := by
    funext index
    cases found : state.batchSignals[index]? <;> simp [found]
  rw [grouped]

/-- No running batch: what every micro-step leaves, since `Step.conclude` moves the batches under its unit. -/
abbrev Unbatched (state : State) : Prop :=
  state.batchSignals = [] ∧ state.batchTokens = [] ∧ state.batchIntents = []

/-- A committed micro-step leaves no running batch, since `State.queueBatch` leaves none
(`Laws.State.queueBatch_unbatched`, which this module cannot read). -/
theorem microStep_unbatched (queued : ∀ (state : State) unit grouped, Unbatched (state.queueBatch unit grouped)) {hooks : Hooks}
    {ctx : Ctx} {unit : UnitKey} {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId}
    {body : State → Outcome} {state after : State}
    (ran : microStep hooks ctx unit cause element owner body state = .ok after) : Unbatched after := by
  obtain ⟨_, _, _, ⟨_, _, _, concluded⟩⟩ := microStep_ok ran
  obtain ⟨_, _, _, ⟨_, _, _, rfl⟩⟩ := conclude_ok concluded
  exact queued _ _ _

/-- A closure micro-step leaves no running batch. -/
theorem closureStep_unbatched (queued : ∀ (state : State) unit grouped, Unbatched (state.queueBatch unit grouped)) {hooks : Hooks}
    {ctx : Ctx} {log : RunLog} {unit : UnitKey} {state after : State}
    (step : ClosureStep hooks ctx log unit state after) : Unbatched after := by
  cases step with
  | signal _ _ ran => exact microStep_unbatched queued ran
  | token _ _ _ ran => unfold moveToken at ran; split at ran <;> exact microStep_unbatched queued ran
  | idle _ _ _ _ _ ran => exact microStep_unbatched queued ran
  | join _ _ _ ran => exact microStep_unbatched queued ran
  | finish _ _ _ _ _ _ _ ran => exact microStep_unbatched queued ran

/-- A committed closure from a micro-step's result settles with no running batch: what `Phases.runOrder` orders. -/
theorem settle_unbatched (queued : ∀ (state : State) unit grouped, Unbatched (state.queueBatch unit grouped)) {hooks : Hooks}
    {ctx : Ctx} {fuel work : Nat} {log : RunLog} {round : List SlotKey} {state : State} {after : State × RunLog} (unbatched : Unbatched state)
    (ran : settle hooks ctx fuel work log round state = .ok after) : Unbatched after.1 :=
  settle_induction Unbatched (fun _ _ _ _ _ step => closureStep_unbatched queued step) (fun _ held => held) fuel work log
    round state after unbatched ran

/-- The offer a completed Multi-Instance instance makes of its micro-step's unoffered writes (`Step.continueAfter`):
the take's offer (`Hooks.evaluateTaken`) on the instance's scope occurrence, marked offered. -/
abbrev InstanceOffered (hooks : Hooks) (ctx : Ctx) (occurrence : Occurrence) (state offered : State) (interrupted : Bool) :
    Prop :=
  ∃ evaluated, hooks.evaluateTaken ctx occurrence.scope (state.writes.drop state.draft.offered) state = .ok (evaluated, interrupted) ∧
    offered = markOffered .ran state evaluated

/-- A constant map that succeeded mapped a success to its constant. -/
private theorem ok_const_map {α β ε : Type} {x : Except ε α} {b c : β} (ran : (fun _ => b) <$> x = .ok c) :
    c = b ∧ ∃ a, x = .ok a := by
  cases x with
  | error _ => cases ran
  | ok a => exact ⟨(Except.ok.inj ran).symm, a, rfl⟩

/-- How a completed occurrence goes on (`Step.continueAfter`): by its continuation's hook, or, raised away, not at all
unless it was a Multi-Instance instance (`Hooks.instanceEnded`) or a compensation handler; a completed instance goes on
only past the offer of its writes, and only where that offer interrupted nothing, else leaving the offer once its
completion passed its check. The outflow never takes a raised leave, so `Feature.Flow.outflow`'s
`outflow-of-raised-occurrence` failure is unreachable, though the code keeps the check. -/
theorem continueAfter_ok {hooks : Hooks} {ctx : Ctx} {occurrence : Occurrence} {leave : Leave}
    {writes : List (String × Value)} {state after : State}
    (ran : continueAfter hooks ctx occurrence leave writes state = .ok after) :
    after = state ∨ ((leave ≠ .raised ∧ occurrence.continuation = .flow) ∧ hooks.outflow ctx occurrence leave state = .ok after) ∨
      (∃ body offered, (InstanceOffered hooks ctx occurrence state offered true ∧ after = offered ∧
          (∃ checked, hooks.instanceCompleted ctx body occurrence writes .interrupted offered = .ok checked) ∨
        InstanceOffered hooks ctx occurrence state offered false ∧
          hooks.instanceCompleted ctx body occurrence writes .counted offered = .ok after)) ∨
      (∃ body, hooks.instanceEnded ctx body occurrence state = .ok after) ∨
      hooks.handlerCompleted ctx occurrence state = .ok after ∨
        hooks.handlerEnded ctx occurrence state = .ok after := by
  unfold continueAfter at ran
  cases continuation : occurrence.continuation <;> cases leave <;>
    simp only [continuation, Bool.false_eq_true, ite_true, ite_false] at ran
  all_goals first
    | exact .inl (Except.ok.inj ran).symm
    | exact .inr (.inl ⟨⟨nofun, rfl⟩, ran⟩)
    | exact .inr (.inr (.inr (.inl ⟨_, ran⟩)))
    | exact .inr (.inr (.inr (.inr (.inl ran))))
    | exact .inr (.inr (.inr (.inr (.inr ran))))
    | skip
  all_goals
    obtain ⟨⟨evaluated, interrupted⟩, evaluation, ran⟩ := bind_ok ran
    cases interrupted
    · exact .inr (.inr (.inl ⟨_, _, .inr ⟨⟨evaluated, evaluation, rfl⟩, ran⟩⟩))
    · obtain ⟨same, checked⟩ := ok_const_map ran
      exact .inr (.inr (.inl ⟨‹OccurrenceId›, _, .inl ⟨⟨evaluated, evaluation, rfl⟩, same, checked⟩⟩))

/-- A completed Multi-Instance instance whose writes' offer interrupts its scope occurrence takes none of the loop's
continuation (the count, the completion condition, the next instance or the finish): `Hooks.instanceCompleted`, told
the interruption, only checks the completion, whose state the step discards, leaving only the offer, and the body is
left to the cancellation the interrupting firing queued (CIB-INT-0042, CIB-OP-0016). A completion the check rejects
fails the step, whether or not its writes interrupt. -/
theorem continueAfter_interrupted {hooks : Hooks} {ctx : Ctx} {occurrence : Occurrence} {body : OccurrenceId}
    {leave : Leave} {writes : List (String × Value)} {state evaluated : State}
    (loop : occurrence.continuation = .multiInstance body) (unraised : leave ≠ .raised)
    (evaluation : hooks.evaluateTaken ctx occurrence.scope (state.writes.drop state.draft.offered) state = .ok (evaluated, true)) :
    continueAfter hooks ctx occurrence leave writes state = (fun _ => markOffered .ran state evaluated) <$>
      hooks.instanceCompleted ctx body occurrence writes .interrupted (markOffered .ran state evaluated) := by
  unfold continueAfter
  cases leave <;> simp_all [bind, Except.bind]

/-- The completion pipeline (`Step.complete`): a committed completion found its occurrence; its reservation, if it
is one, starts, its own items close, `Hooks.leave` disarms what hangs on it, `Hooks.select` resolves how it leaves, its
end listeners run (`Hooks.listen`) and either end it (`ListensOut`) or let it go on (`ListensThrough`), its outputs
resolve (`Step.resolveOutputs`), which changes no state, `Hooks.writeOutputs` makes its writes, and it finishes
(`Finishes`). -/
theorem complete_ok {hooks : Hooks} {ctx : Ctx} {id : OccurrenceId} {leave : Leave} {outputs : Outputs}
    {rule : WriteRule} {offers : List WriteEvent} {state after : State}
    (ran : complete hooks ctx id leave outputs rule offers state = .ok after) :
    ∃ occurrence sourceType caught cut,
      state.occurrence? id = some occurrence ∧ ctx.program.sourceType? occurrence.element = some sourceType ∧
      offerCaught hooks ctx (state.startReserved occurrence sourceType).2 offers
        ((state.startReserved occurrence sourceType).1.closeOwnItems id) = .ok (caught, cut) ∧
      (cut = true ∧ after = caught ∨ ∃ begun left selected,
        hooks.leave ctx (state.startReserved occurrence sourceType).2 caught = .ok left ∧
        begun = (state.startReserved occurrence sourceType).2 ∧
        hooks.select ctx begun leave left = .ok selected ∧
        (ListensOut hooks ctx begun selected left after ∨ ∃ offered writes written,
          ListensThrough hooks ctx begun selected left offered ∧
          resolveOutputs ctx begun outputs offered = .ok writes ∧
          hooks.writeOutputs ctx begun.scope writes { rule, source := .occurrence (offered.keyOf begun) } offered = .ok written ∧
          Finishes hooks ctx id begun writes selected written after)) := by
  unfold complete at ran
  cases found : state.occurrence? id with
  | none => simp [found] at ran
  | some occurrence =>
    simp only [found] at ran
    cases known : ctx.program.sourceType? occurrence.element with
    | none => simp [known] at ran
    | some sourceType =>
      simp only [known] at ran
      rcases reserved : state.startReserved occurrence sourceType with ⟨started, begun⟩
      simp only [reserved] at ran
      obtain ⟨⟨caught, cut⟩, catching, ran⟩ := bind_ok ran
      refine ⟨occurrence, sourceType, caught, cut, rfl, known, by rw [reserved]; exact catching, ?_⟩
      cases cut
      case true => exact .inl ⟨rfl, (Except.ok.inj ran).symm⟩
      refine .inr ?_
      simp only [Bool.false_eq_true, ↓reduceIte] at ran
      obtain ⟨left, leaving, ran⟩ := bind_ok ran
      obtain ⟨selected, selecting, ran⟩ := bind_ok ran
      obtain ⟨⟨offered, through⟩, listening, ran⟩ := bind_ok ran
      refine ⟨begun, left, selected, by rw [reserved]; exact leaving, by simp [reserved], selecting, ?_⟩
      rcases listenEnd_ok listening with ⟨rfl, out⟩ | ⟨rfl, through⟩
      · cases ran; exact .inl out
      refine .inr ?_
      simp only [Bool.not_true] at ran
      obtain ⟨writes, resolving, ran⟩ := bind_ok ran
      obtain ⟨written, writing, ran⟩ := bind_ok ran
      refine ⟨offered, writes, written, through, resolving, writing, ?_⟩
      split at ran
      · exact .raised ran
      · obtain ⟨retained, retaining, ran⟩ := bind_ok ran
        obtain ⟨continued, continuing, ran⟩ := bind_ok ran
        rw [← Except.ok.inj ran]
        exact .left (by simp) retaining (deferred_ok continuing)
      · obtain ⟨retained, retaining, ran⟩ := bind_ok ran
        obtain ⟨continued, continuing, ran⟩ := bind_ok ran
        rw [← Except.ok.inj ran]
        exact .left (by simp) retaining (deferred_ok continuing)

/-! ### Queued work whose target is gone

What `Kernel/Step/Stale.lean` lets the closure meet: queued work naming a target issued and since removed, which is
inert. A begin, an arming and an `occur` whose target is gone fail the input (`perform_stale`, CIB-LIM-0055); a write, a
removal, a compensation or its failure whose scope occurrence is gone (#121), and a completion or a cancellation whose
occurrence is gone (#151), fail it as invariant failures (`perform_gone`, `complete_occurrence_gone`,
`cancel_occurrence_gone`, `complete_absent`); a firing of an item that is gone changes nothing (`fire_absent`). The
facts of `SignalWork.perform` itself are `Kernel.Laws.Step.Stale`'s. -/

/-- `Step.complete` of `id`, from `state`, reached the continuation of `occurrence`, the occurrence keyed `id` there,
of source type `sourceType`: it started the reservation and closed its items, the pipeline's hooks left (`left`),
selected `selected`, which is no raise, wrote (`written`) and retained (`retained`), and `mid` is the state once the
occurrence's record is removed, on which `Step.continueAfter` runs. -/
structure Continues (hooks : Hooks) (ctx : Ctx) (id : OccurrenceId) (leave : Leave) (outputs : Outputs)
    (writes : List (String × Value)) (rule : WriteRule) (state : State) (occurrence : Occurrence) (sourceType : String)
    (left offered written retained : State) (selected : Leave) (mid : State) : Prop where
  found : state.occurrence? id = some occurrence
  known : ctx.program.sourceType? occurrence.element = some sourceType
  departs : hooks.leave ctx (state.startReserved occurrence sourceType).2
    ((state.startReserved occurrence sourceType).1.closeOwnItems id) = .ok left
  selects : hooks.select ctx (state.startReserved occurrence sourceType).2 leave left = .ok selected
  listens : ListensThrough hooks ctx (state.startReserved occurrence sourceType).2 selected left offered
  resolves : resolveOutputs ctx (state.startReserved occurrence sourceType).2 outputs offered = .ok writes
  wrote : hooks.writeOutputs ctx (state.startReserved occurrence sourceType).2.scope writes
    { rule, source := .occurrence (offered.keyOf (state.startReserved occurrence sourceType).2) } offered = .ok written
  unraised : selected ≠ .raised
  retains : hooks.completed ctx (state.startReserved occurrence sourceType).2 written = .ok retained
  removed : mid = retained.removeOccurrence ctx.positionLe id

/-- A completion that reached its continuation (`Continues`) is that continuation's outcome, run on `mid` with the
occurrence begun, then journalled: the only call `Step.complete` makes of a continuation's hook. -/
theorem complete_continues {hooks : Hooks} {ctx : Ctx} {id : OccurrenceId} {leave : Leave} {outputs : Outputs}
    {writes : List (String × Value)} {rule : WriteRule} {state : State} {occurrence : Occurrence} {sourceType : String}
    {left offered written retained : State} {selected : Leave} {mid : State}
    (reaches : Continues hooks ctx id leave outputs writes rule state occurrence sourceType left offered written retained
      selected mid) :
    complete hooks ctx id leave outputs rule [] state =
      (deferred ctx.program (mid.recordEnd (written.keyOf { occurrence with begun := true })
          (if written.interruptedIn id then .cancelled else .completed))
        (continueAfter hooks ctx { occurrence with begun := true } selected writes mid)).bind
        fun after => .ok (after.recordEnd (written.keyOf { occurrence with begun := true })
          (if written.interruptedIn id then .cancelled else .completed)) := by
  have begun := Laws.State.startReserved_snd state occurrence sourceType
  have resolves := reaches.resolves
  have departs := reaches.departs
  have selects := reaches.selects
  have listens := reaches.listens
  have wrote := reaches.wrote
  have retains := reaches.retains
  rw [reaches.removed]
  unfold Step.complete
  simp only [reaches.found, reaches.known]
  rcases reserved : state.startReserved occurrence sourceType with ⟨started, starting⟩
  rw [reserved] at resolves departs selects listens wrote retains begun
  subst begun
  simp only [offerCaught_nil, departs, selects, listenEnd_through listens, resolves, wrote, bind, Except.bind]
  cases selected with
  | raised => exact (reaches.unraised (Eq.refl _)).elim
  | outgoing | flows _ => simp [retains]

theorem complete_absent {hooks : Hooks} {ctx : Ctx} {id : OccurrenceId} {leave : Leave} {writes : Outputs}
    {rule : WriteRule} {offers : List WriteEvent} {state : State} (absent : state.occurrence? id = none) :
    complete hooks ctx id leave writes rule offers state = .error (.semanticFailure .invariant "queued-work-occurrence-gone") := by
  simp [complete, absent]

theorem complete_occurrence_gone {hooks : Hooks} {ctx : Ctx} {id : OccurrenceId} {leave : Leave} {writes : Outputs}
    {rule : WriteRule} {state : State} (absent : state.occurrence? id = none) : dispatchSignal hooks ctx
      (.complete id leave writes rule) state = .error (.semanticFailure .invariant "queued-work-occurrence-gone") := by
  rw [dispatchSignal_eq]
  exact perform_gone (by simp [stale_eq, signalWork]) (by simp [gone_eq, signalWork, absent])

theorem cancel_occurrence_gone {hooks : Hooks} {ctx : Ctx} {id : OccurrenceId} {state : State} (absent : state.occurrence? id = none) :
    dispatchSignal hooks ctx (.cancel id) state = .error (.semanticFailure .invariant "queued-work-occurrence-gone") := by
  rw [dispatchSignal_eq]
  exact perform_gone (by simp [stale_eq, signalWork]) (by simp [gone_eq, signalWork, absent])

theorem fire_absent {hooks : Hooks} {ctx : Ctx} {item : ItemKey} {fired : Fired} {state : State}
    (absent : state.openItems[item]? = none) : (signalWork hooks ctx (.fire item fired)).run state = .ok state := by
  simp [signalWork, absent]

/-- What a signal's work names (`Step.stale`, `Step.gone`) is read from the signal alone, never from the hooks or the
context: a lane reads a queued signal's targets from `Step.signalWork` of any hooks and context, not `Signal`'s cases. -/
theorem signalWork_targets (hooks hooks' : Hooks) (ctx ctx' : Ctx) (signal : Signal) :
    (signalWork hooks ctx signal).scopes = (signalWork hooks' ctx' signal).scopes ∧
      (signalWork hooks ctx signal).occurrences = (signalWork hooks' ctx' signal).occurrences ∧
      (signalWork hooks ctx signal).requires = (signalWork hooks' ctx' signal).requires ∧
      (signalWork hooks ctx signal).acts = (signalWork hooks' ctx' signal).acts := by
  cases signal <;> simp [signalWork]

/-! ### What each body ran

Which hook or state operation each committed body of `Kernel.Step` ran, and what `Step` had established when it ran it:
the facts `Kernel.Laws.Step.Keeps` composes into the preservation of an invariant without opening a body. -/

/-- A fired item goes back to its Activity's hook, or to `Hooks.trigger`. -/
theorem fireItem_ok {hooks : Hooks} {ctx : Ctx} {item : OpenItem} {fired : Fired} {state after : State}
    (ran : fireItem hooks ctx item fired state = .ok after) :
    (∃ header payload, (ctx.program.element? item.element).bind (·.activity?) = some (header, payload) ∧
      hooks.triggerActivity ctx header payload item fired state = .ok after) ∨
      hooks.trigger ctx item fired state = .ok after := by
  unfold fireItem at ran
  split at ran
  · exact .inr ran
  split at ran <;> first | exact .inl ⟨_, _, ‹_›, ran⟩ | exact .inr ran

/-- `Step.fireItem` restated: a job's item goes to `Hooks.trigger`, an Activity's other item back to its Activity. -/
theorem fireItem_eq {hooks : Hooks} {ctx : Ctx} {item : OpenItem} {fired : Fired} {state : State} :
    fireItem hooks ctx item fired state = if item.kind.view.job.isSome then hooks.trigger ctx item fired state else
      ((ctx.program.element? item.element).bind (·.activity?)).elim (hooks.trigger ctx item fired state)
        fun found => hooks.triggerActivity ctx found.1 found.2 item fired state := by
  unfold fireItem; rcases (ctx.program.element? item.element).bind (·.activity?) with _ | ⟨_, _⟩ <;> rfl

/-- A queued firing fires the item open under its key, a failure at the item's element: it names no target `stale` or
`gone` reads. -/
theorem dispatchSignal_fire {hooks : Hooks} {ctx : Ctx} {key : ItemKey} {fired : Fired} {state : State} {item : OpenItem}
    (found : state.openItems[key]? = some item) :
    dispatchSignal hooks ctx (.fire key fired) state =
      (fireItem hooks ctx item fired state).mapError (locate (some item.element)) := by
  unfold dispatchSignal signalWork
  rw [perform_run (by rw [stale_eq]; rfl) (by rw [gone_eq]; rfl)]
  simp [found]

/-- What `completeIdleScope` ran, which `completeIdleScope_ok` and `completeIdleScope_called` state. -/
private theorem completeIdleScope_owner {hooks : Hooks} {ctx : Ctx} {scope : ScopeOccurrence} {state after : State}
    (ran : completeIdleScope hooks ctx scope state = .ok after) :
    ∃ id occurrence, scope.occurrence = some id ∧ state.occurrence? id = some occurrence ∧
      ((∃ header payload, hooks.completeScope ctx header payload scope occurrence state = .ok after) ∨
        (∃ header payload, scope.calledInstance.isSome = true ∧
          hooks.completeCall ctx header payload scope occurrence state = .ok after) ∨
        ∃ header envelope loop, hooks.completeBody ctx header envelope loop occurrence state = .ok after) := by
  unfold completeIdleScope at ran
  dsimp only at ran
  cases owner : scope.occurrence.bind state.occurrence? with
  | none => simp [owner] at ran
  | some occurrence =>
    simp only [owner] at ran
    obtain ⟨id, owned, found⟩ := Option.bind_eq_some_iff.mp owner
    refine ⟨id, occurrence, owned, found, ?_⟩
    cases known : ctx.program.element? occurrence.element with
    | none => simp [known] at ran
    | some element =>
      simp only [known] at ran
      cases loop : bodyLoop? element occurrence with
      | some pair =>
        simp only [loop] at ran
        exact .inr (.inr ⟨_, _, _, ran⟩)
      | none =>
        simp only [loop] at ran
        cases element with
        | scope header payload => exact .inl ⟨_, _, ran⟩
        | activity header payload =>
          dsimp only at ran
          split at ran
          · exact .inr (.inl ⟨_, _, ‹_›, ran⟩)
          · simp at ran
        | event header payload => simp at ran
        | gateway header payload => simp at ran
        | start header payload => simp at ran

/-- An idle scope occurrence completes through the hook of the occurrence that owns it: a Scope's, a Call's or a
Multi-Instance body's. -/
theorem completeIdleScope_ok {hooks : Hooks} {ctx : Ctx} {scope : ScopeOccurrence} {state after : State}
    (ran : completeIdleScope hooks ctx scope state = .ok after) :
    ∃ id occurrence, scope.occurrence = some id ∧ state.occurrence? id = some occurrence ∧
      ((∃ header payload, hooks.completeScope ctx header payload scope occurrence state = .ok after) ∨
        (∃ header payload, hooks.completeCall ctx header payload scope occurrence state = .ok after) ∨
        ∃ header envelope loop, hooks.completeBody ctx header envelope loop occurrence state = .ok after) := by
  obtain ⟨id, occurrence, owned, ⟨found, completed⟩⟩ := completeIdleScope_owner ran
  exact ⟨id, occurrence, owned, found, completed.imp_right (.imp_left fun ⟨header, payload, _, ran⟩ => ⟨header, payload, ran⟩)⟩

/-- The closure moves a queued token: the one queued first under `orderInvariant`, the one queued last otherwise, by
the run log (`Step.earliest`, `Step.latest`). -/
theorem nextToken_mem {ctx : Ctx} {log : RunLog} {state : State} {unit : UnitKey} {token : Token}
    (next : nextToken ctx log state = some (unit, token)) : state.queuedTokens[unit]? = some token ∧
      ((ctx.program.options.branchSchedule = .orderInvariant ∧ earliest log state.queuedTokens = some (unit, token)) ∨
        latest log state.queuedTokens = some (unit, token)) := by
  unfold nextToken at next
  split at next
  · exact ⟨earliest_mem next, .inl ⟨by assumption, next⟩⟩
  · split at next
    · simp at next
    · exact ⟨latest_mem next, .inr next⟩

/-- The least position is one of the scope occurrences it chose from. -/
theorem leastPosition_mem {le : Issue → Issue → Bool} {scopes : List ScopeOccurrence} {scope : ScopeOccurrence}
    (least : leastPosition le scopes = some scope) : scope ∈ scopes :=
  List.mem_mergeSort.mp (List.mem_of_mem_head? least)

theorem leastPosition_eq (le : Issue → Issue → Bool) (scopes : List ScopeOccurrence) :
    leastPosition le scopes = (scopes.mergeSort fun a b => le a.position b.position).head? := by
  simp only [leastPosition]

/-- `Step.idleScope?` restated: the least position among the idle scope occurrences other than the root it may
complete. -/
theorem idleScope?_eq {ctx : Ctx} {state : State} :
    idleScope? ctx state = leastPosition ctx.positionLe (state.scopes.filter fun scope =>
      scope.id != State.root && state.idle scope.id && !scope.frame) := by
  unfold idleScope?
  rw [idleChecks_eq]
  split
  · next rooted =>
    have empty : (state.scopes.filter fun scope => scope.id != State.root && state.idle scope.id &&
        !scope.frame) = [] :=
      List.filter_eq_nil_iff.mpr fun scope member => by
        simp only [Bool.not_eq_true', List.any_eq_false] at rooted
        simp [rooted scope member]
    rw [empty, leastPosition_eq, List.mergeSort_nil]
    rfl
  · rfl

/-- `Step.idleIndexed` restated: the idle index's read under the reader `idleScope?` applies. -/
theorem idleIndexed_eq {ctx : Ctx} {log : RunLog} {idle : IdleRanked} {state : State} :
    idleIndexed ctx log idle state = idle.pick ctx.program.options.branchSchedule log state fun entry =>
      !entry.frame := by
  simp only [idleIndexed]

theorem idleScope_mem {ctx : Ctx} {state : State} {scope : ScopeOccurrence}
    (idle : idleScope? ctx state = some scope) : scope ∈ state.scopes := by
  unfold idleScope? at idle
  split at idle
  · simp at idle
  · rw [idleChecks_eq] at idle
    exact (List.mem_filter.mp (leastPosition_mem idle)).1

/-- The idle check's context only orders what it finds: any other finds no idle scope occurrence where one found none. -/
theorem idleScope?_none {ctx ctx' : Ctx} {state : State}
    (found : idleScope? ctx state = none) : idleScope? ctx' state = none := by
  have nil : ∀ {l : List ScopeOccurrence} {le}, l.mergeSort le = [] ↔ l = [] := by
    intro l le; rw [← List.length_eq_zero_iff, List.length_mergeSort, List.length_eq_zero_iff]
  rw [idleScope?_eq, leastPosition_eq, List.head?_eq_none_iff, nil] at found ⊢
  exact found

/-- The idle scope occurrence the closure completes has no child scope occurrence, since a parent is busy
(`StateFacts.parentBusy`) in every state the busy index counts (`Laws.State.idle_busyScopes`): a nested Call's root
keeps the scope occurrence it lies in from completing. -/
theorem idleScope?_childless (facts : StateFacts) {ctx : Ctx} {state : State} {scope : ScopeOccurrence}
    (counted : Laws.State.BusyCounted state) (idle : idleScope? ctx state = some scope) :
    ∀ child ∈ state.scopes, child.parent ≠ some scope.id := by
  intro child member linked
  unfold idleScope? at idle
  split at idle
  · simp at idle
  · rw [idleChecks_eq] at idle
    have chosen := (List.mem_filter.mp (leastPosition_mem idle)).2
    rw [Laws.State.idle_busyScopes counted] at chosen
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at chosen
    have busy := facts.parentBusy state child member scope.id linked
    simp [busy] at chosen

/-- An idle scope occurrence completes through the hook of the occurrence its own `occurrence` names, which stands,
never one found otherwise, and through `Hooks.completeCall` only as a called instance's root (`CALLN-RETURN-01`). -/
theorem completeIdleScope_called (facts : StateFacts) {hooks : Hooks} {ctx : Ctx} {scope : ScopeOccurrence}
    {state after : State} (ran : completeIdleScope hooks ctx scope state = .ok after) :
    ∃ occurrence ∈ state.occurrences, scope.occurrence = some occurrence.id ∧
      ((∃ header payload, hooks.completeScope ctx header payload scope occurrence state = .ok after) ∨
        (∃ header payload, scope.calledInstance.isSome = true ∧
          hooks.completeCall ctx header payload scope occurrence state = .ok after) ∨
        ∃ header envelope loop, hooks.completeBody ctx header envelope loop occurrence state = .ok after) := by
  obtain ⟨_, occurrence, owned, ⟨found, completed⟩⟩ := completeIdleScope_owner ran
  obtain ⟨member, named⟩ := facts.found _ _ _ found
  exact ⟨occurrence, member, named ▸ owned, completed⟩

/-- A committed queued signal ran its work, once what it names stood (`Performed`). -/
theorem dispatchSignal_ok {hooks : Hooks} {ctx : Ctx} {signal : Signal} {state after : State}
    (ran : dispatchSignal hooks ctx signal state = .ok after) : Performed hooks ctx signal state after := by
  obtain ⟨fresh, present, ran⟩ := perform_ok (dispatchSignal_eq ▸ ran)
  cases signal with
  | raise event origin =>
    obtain ⟨⟨raised, carried⟩, raisedRan, wrote⟩ := bind_ok ran
    dsimp only at wrote
    split at wrote
    · exact .onRaise raisedRan (.inl (Except.ok.inj wrote).symm)
    · exact .onRaise raisedRan (.inr wrote)
  | begin request => exact .onBegin ran
  | release id => exact .onRelease ran
  | complete occurrence leave writes rule => exact .onComplete ran
  | write scope writes writer => exact .onWrite (scope_of_present present (by simp [signalWork])) ran
  | remove scope names source => exact .onRemove (scope_of_present present (by simp [signalWork])) ran
  | occur element scope leave writes rule offers =>
    simp only [signalWork] at ran
    obtain ⟨_, required, ran⟩ := bind_ok ran
    exact .onOccur (requireScope_stands required) ran
  | cancel occurrence =>
    simp only [signalWork] at ran
    exact (Except.ok.inj ran) ▸ .onCancel
  | fire item fired =>
    simp only [signalWork] at ran
    split at ran
    · rename_i found
      exact .onFire (.inl ⟨_, by
        exact Laws.State.mem_itemList.mpr ⟨_, by simpa using found⟩, ran⟩)
    · exact .onFire (.inr (Except.ok.inj ran).symm)
  | endInstance status failure =>
    simp only [signalWork] at ran
    exact (Except.ok.inj ran) ▸ .onEndInstance
  | compensate scope activity trigger leave resume =>
    exact .onCompensate (scope_of_present present (by simp [signalWork])) ran
  | compensationReady scope trigger ordinal =>
    exact .onCompensationReady (scope_of_present present (by simp [signalWork])) ran

/-- A committed deferred begin ran its begin. -/
theorem dispatchBegin_ok {hooks : Hooks} {ctx : Ctx} {request : BeginRequest} {state after : State}
    (ran : dispatchSignal hooks ctx (.begin request) state = .ok after) : begin hooks ctx request state = .ok after := by
  obtain ⟨_, _, ran⟩ := perform_ok (dispatchSignal_eq ▸ ran)
  exact beginWork_run ▸ ran

theorem release_acts {hooks : Hooks} {ctx : Ctx} {request : BeginRequest} {body id : OccurrenceId}
    (on : request.continuation = .multiInstance body) (named : request.reserved = some id) :
    id ∈ (signalWork hooks ctx (.begin request)).acts := by simp [signalWork, beginActs_eq, on, named]

/-- `settle` under the default schedule is `settle` (K3): `chosenUnit` chooses nothing and `drawnRound` draws
nothing, so every unit runs in `settle`'s order, and the laws stated over `settle` are the default schedule's. -/
theorem settleUnder_default (hooks : Hooks) (ctx : Ctx) :
    ∀ (fuel : Nat) (batch : Option UnitKey) (work : Nat) (log : RunLog) (round : List SlotKey) (state : State),
      settleUnder hooks ctx .default batch fuel work log round state = settle hooks ctx fuel work log round state := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro batch work log round state
    unfold settleUnder settle
    cases fuel with
    | zero => simp only [chosenUnit_default, drawnRound_default, spend_none]
    | succ fuel => simp only [chosenUnit_default, drawnRound_default, spend_some, ih fuel (Nat.lt_succ_self fuel)]

end Kernel.Laws.Step
