module

public import Kernel.Step
public import Kernel.Laws.Hooks
public import Kernel.Laws.Step.Ran
public import Kernel.Laws.Step.Release
public import Kernel.Laws.Step.Commit.Derived
public import Kernel.Laws.Step.Order
public import Kernel.Laws.Step.Jobs
public import Kernel.Laws.Step.Stale
public import Kernel.Laws.Step.Offer
public import Kernel.Laws.Step.Finish
import all Kernel.Step
import all Kernel.Step.Begin
import all Kernel.Step.Context

/-! # Laws of the step function

The `Step`-generic facts the proof wave composes, for every hooks record, each read from one body of `Kernel.Step`: how
a micro-step decomposes into its body, its absorbed completion and its transition; the induction principle of a
closure, which reduces an invariant of `Step.settle` to one closure micro-step at a time (`ClosureStep`); how a flow
token reaches the hook of the element at the end of its flow; what a committed input and its completion pipeline are
made of, phase by phase; and which hook or state operation each committed body ran (the shapes of
`Kernel.Laws.Step.Ran`). This is the one module that sees `Kernel.Step`'s bodies
([module table](../../docs/kernel/ARCHITECTURE-SPEC.md#modules-and-build-shape)), and it holds only these body
equations; it names no feature, no registry and no law of a feature, so a feature edit never rebuilds it. The bodies of
`Kernel.Step.Commit`, `Kernel.Step.Jobs`, `Kernel.Step.Stale` and `Kernel.Step.Offer` are their own `Laws` modules'
(`Kernel.Laws.Step.Commit`, `Kernel.Laws.Step.Jobs`, `Kernel.Laws.Step.Stale`, `Kernel.Laws.Step.Offer`, `Kernel.Laws.Step.Finish`), whose facts this module composes and re-exports; the bodies of `Kernel.Step.Inputs` (the clock, the issuer, the occurrence lookup, a command and an effect result) are `Kernel.Laws.Step.Inputs`'. Nothing executable imports this module.

What the registered hooks do is `Kernel.Laws.Registry`'s and each feature's `Laws` module's; an input body is restated
whole here (`step_eq` and its siblings) and `Kernel.Laws.Step.Inputs` derives from it what a committed or rejected input
ran; `Kernel.Laws.Step.Keeps` carries an invariant through `Step.step` from these equations, and `Kernel.Proofs`
composes them with the feature lemmas, never opening a body.
-/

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
  cases state
  change _ = [] at unreported
  subst unreported
  rfl

/-- A state settles as it does with its reach reports emptied, which `Step.settle` empties first. -/
theorem settle_unreport {hooks : Hooks} {ctx : Ctx} (fuel work : Nat) (log : RunLog) (state : State) :
    settle hooks ctx fuel work log { state with reporting := [] } = settle hooks ctx fuel work log state := by
  cases fuel <;> rfl

/-- The induction principle of a closure over its run log: an invariant of the run log and the state that every closure
micro-step preserves, the log gaining the unit it ran, and that emptying the reach reports keeps, is preserved by
`Step.settle`, whatever its fuel and work bounds; a closure that stops on either bound commits nothing. -/
theorem settle_induction_log {hooks : Hooks} {ctx : Ctx} (invariant : RunLog → State → Prop)
    (preserved : ∀ log unit before after, invariant log before → ClosureStep hooks ctx log unit before after →
      invariant (log.record unit) after)
    (cleared : ∀ log state, invariant log state → invariant log { state with reporting := [] }) :
    ∀ (fuel work : Nat) (log : RunLog) (state : State) (after : State × RunLog), invariant log state →
      settle hooks ctx fuel work log state = .ok after → invariant after.2 after.1 := by
  intro fuel
  induction fuel with
  | zero => intro work log state after _ ran; simp [settle] at ran
  | succ fuel ih =>
    intro work log entered after entering ran
    unfold settle at ran
    have holds := cleared _ _ entering
    generalize ({ entered with reporting := [] } : State) = state at ran holds
    dsimp only at ran
    split at ran
    · simp at ran
    split at ran
    · cases ran; exact holds
    have running : state.status = .running := by simpa using ‹¬(state.status != .running) = true›
    split at ran
    · obtain ⟨mid, stepped, ran⟩ := bind_ok ran
      exact ih _ _ _ _ (preserved _ _ _ _ holds (.signal running (by assumption) stepped)) ran
    · split at ran
      · obtain ⟨mid, stepped, ran⟩ := bind_ok ran
        exact ih _ _ _ _ (preserved _ _ _ _ holds (.token running (by assumption) (by assumption) stepped)) ran
      · split at ran
        · split at ran
          · simp at ran
          · obtain ⟨mid, stepped, ran⟩ := bind_ok ran
            exact ih _ _ _ _ (preserved _ _ _ _ holds
              (.idle running (by assumption) (by assumption) (by assumption) (by assumption) stepped)) ran
        · obtain ⟨found, offered, ran⟩ := bind_ok ran
          split at ran
          · split at ran
            · simp at ran
            · obtain ⟨mid, stepped, ran⟩ := bind_ok ran
              exact ih _ _ _ _ (preserved _ _ _ _ holds
                (.reoffer running (by assumption) (by assumption) (by assumption) offered (by assumption) stepped)) ran
          · split at ran
            · obtain ⟨mid, stepped, ran⟩ := bind_ok ran
              cases ran
              have quiet := ‹(state.idle State.root && state.queuedSignals.isEmpty) = true›
              simp only [Bool.and_eq_true] at quiet
              exact preserved _ _ _ _ holds
                (.finish running (by assumption) (by assumption) (by assumption) offered quiet.1 quiet.2 stepped)
            · cases ran; exact holds

/-- The induction principle of a closure: an invariant that every closure micro-step preserves, and that emptying the
reach reports keeps, is preserved by `Step.settle`, whatever its run log, fuel and work bounds; a closure
that stops on either bound commits nothing. -/
theorem settle_induction {hooks : Hooks} {ctx : Ctx} (invariant : State → Prop)
    (preserved : ∀ log unit before after, invariant before → ClosureStep hooks ctx log unit before after → invariant after)
    (cleared : ∀ state, invariant state → invariant { state with reporting := [] }) :
    ∀ (fuel work : Nat) (log : RunLog) (state : State) (after : State × RunLog), invariant state →
      settle hooks ctx fuel work log state = .ok after → invariant after.1 :=
  settle_induction_log (fun _ state => invariant state) (fun log unit before after holds step =>
    preserved log unit before after holds step) fun _ state holds => cleared state holds

/-- A committed closure stopped where `Step.settle` stops: at a state that is not running, at a quiescent state whose
root is busy or that still queues a signal, or with the instance's completion micro-step from a quiescent state whose
root is idle and that queues no signal, the log gaining that unit. Which hooks `Step.conclude` then runs decides the
completed state's status, so it is not stated here. -/
theorem settle_ok_settled {hooks : Hooks} {ctx : Ctx} : ∀ {fuel work : Nat} {log : RunLog} {state : State}
    {after : State × RunLog}, settle hooks ctx fuel work log state = .ok after → after.1.status ≠ .running ∨
      (Quiescent hooks ctx after.2 after.1 ∧ (after.1.idle State.root && after.1.queuedSignals.isEmpty) = false) ∨
      ∃ last earlier, Quiescent hooks ctx earlier last ∧ last.idle State.root = true ∧ last.queuedSignals.isEmpty = true ∧
        microStep hooks (settleCtx ctx earlier last) (.ofRoot (.idle [])) (.idle State.root) none State.root
          (fun state => .ok (endInstance (settleCtx ctx earlier last).positionLe .completed none state)) last = .ok after.1 ∧
        after.2 = earlier.record (.ofRoot (.idle [])) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ ran; simp [settle] at ran
  | succ fuel ih =>
    intro work log entered after ran
    unfold settle at ran
    generalize ({ entered with reporting := [] } : State) = state at ran
    dsimp only at ran
    split at ran
    · simp at ran
    split at ran
    · cases ran; exact .inl (by simpa using ‹(state.status != .running) = true›)
    split at ran
    · obtain ⟨_, _, ran⟩ := bind_ok ran; exact ih ran
    · split at ran
      · obtain ⟨_, _, ran⟩ := bind_ok ran; exact ih ran
      · split at ran
        · split at ran
          · simp at ran
          · obtain ⟨_, _, ran⟩ := bind_ok ran; exact ih ran
        · obtain ⟨found, offered, ran⟩ := bind_ok ran
          split at ran
          · split at ran
            · simp at ran
            · obtain ⟨_, _, ran⟩ := bind_ok ran; exact ih ran
          · have quiet : Quiescent hooks ctx log state := ⟨by assumption, by assumption, by assumption, offered⟩
            split at ran
            · obtain ⟨_, stepped, ran⟩ := bind_ok ran
              cases ran
              have idle := ‹(state.idle State.root && state.queuedSignals.isEmpty) = true›
              simp only [Bool.and_eq_true] at idle
              exact .inr (.inr ⟨state, log, quiet, idle.1, idle.2, stepped, rfl⟩)
            · cases ran
              exact .inr (.inl ⟨quiet, by simpa using ‹¬(state.idle State.root && state.queuedSignals.isEmpty) = true›⟩)

/-- `Step.nextToken` restated: the earliest queued token, or the latest under `declarationDepthFirst` once no scope
occurrence is idle. -/
theorem nextToken_eq {ctx : Ctx} {log : RunLog} {state : State} :
    nextToken ctx log state =
      match ctx.program.options.branchSchedule with
      | .orderInvariant => earliest log state.queuedTokens
      | .declarationDepthFirst => if (idleScope? ctx state).isSome then none else latest log state.queuedTokens := by
  unfold nextToken; rfl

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
      settleIndexed hooks ctx fuel work (RunLog.record {} unit) (TokenQueue.ofQueued (RunLog.record {} unit) state.queuedTokens)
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
(`settleCtx`), the indexes' reads of the next token, of the next idle scope occurrence and of the next offer agree with
`Step.nextToken`, `Step.idleScope?` and `Step.reoffer?` and keep `R`, and that every closure micro-step keeps, the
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
      (reofferIndexed hooks (settleCtx ctx log state) log state offers).1 = reoffer? hooks (settleCtx ctx log state) state ∧
        R log queue idle runs (reofferIndexed hooks (settleCtx ctx log state) log state offers).2 state)
    (preserved : ∀ log queue idle runs offers unit before after, R log queue idle runs offers before →
      ClosureStep hooks ctx log unit before after →
      R (log.record unit) (queue.ran (log.record unit) unit after.queuedTokens)
        (idle.reported ctx.program.options.branchSchedule (log.record unit) unit after)
        (rereadRuns ctx.program.options.branchSchedule runs (log.record unit) unit after)
        (offers.markReported unit after) { after with reporting := [] }) :
    ∀ (fuel work : Nat) (log : RunLog) (queue : TokenQueue) (idle : IdleRanked) (runs : ParkedIndex) (offers : OfferQueue)
      (state : State), R log queue idle runs offers state →
      settleIndexed hooks ctx fuel work log queue idle runs offers state = settle hooks ctx fuel work log state := by
  intro fuel
  induction fuel with
  | zero => intros; simp [settle, settleIndexed]
  | succ fuel ih =>
    intro work log queue idle runs offers state holds
    unfold settle settleIndexed
    rw [unreported_eq (unreported _ _ _ _ _ _ holds)]
    dsimp only
    split
    · rfl
    split
    · rfl
    have running : state.status = .running := by simpa using ‹¬(state.status != .running) = true›
    rw [agree _ _ _ _ _ _ holds]
    split
    · next unit signal heads =>
      exact bind_congr_ok fun after ran => (settle_unreport _ _ _ _).symm ▸ ih _ _ _ _ _ _ _ (preserved _ _ _ _ _ _ _ _ holds (.signal running heads ran))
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
        exact bind_congr_ok fun after ran =>
          (settle_unreport _ _ _ _).symm ▸ ih _ _ _ _ _ _ _ (preserved _ _ _ _ _ _ _ _ kept (.token running quiet chosen ran))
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
          split
          · rfl
          · next unit keyed =>
            exact bind_congr_ok fun after ran =>
              (settle_unreport _ _ _ _).symm ▸ ih _ _ _ _ _ _ _ (preserved _ _ _ _ _ _ _ _ keptIdle (.idle running quiet chosen idle keyed ran))
        | none =>
          dsimp only
          obtain ⟨agreeOffer, keptOffer⟩ := offer log queue' idle'' runs offers state keptIdle running
          revert agreeOffer keptOffer
          generalize reofferIndexed hooks (settleCtx ctx log state) log state offers = pair
          obtain ⟨found, offers'⟩ := pair
          intro agreeOffer keptOffer
          simp only at agreeOffer keptOffer
          subst agreeOffer
          dsimp only
          refine bind_congr_ok fun found offered => ?_
          split
          · split
            · rfl
            · next unit keyed =>
              exact bind_congr_ok fun after ran =>
                (settle_unreport _ _ _ _).symm ▸ ih _ _ _ _ _ _ _ (preserved _ _ _ _ _ _ _ _ keptOffer (.reoffer running quiet chosen idle offered keyed ran))
          · rfl

/-! ## Routing a flow token -/

/-- A committed move of a flow token is one micro-step whose body routes the token along its flow. -/
theorem moveToken_flow {hooks : Hooks} {ctx : Ctx} {unit : UnitKey} {flow : FlowId} {scope : ScopeOccurrenceId}
    {state after : State} (ran : moveToken hooks ctx unit (.flow flow scope) state = .ok after) :
    microStep hooks ctx unit (.arrive flow) (ctx.program.target? flow) scope (arrive hooks ctx flow scope) state =
      .ok after := by
  simpa [moveToken] using ran

/-- A committed move of a deferred begin is one micro-step whose body begins it, as its `begin` signal would, unless
what it begins in is gone (`perform_stale`). -/
theorem moveToken_begin {hooks : Hooks} {ctx : Ctx} {unit : UnitKey} {request : BeginRequest} {state after : State}
    (ran : moveToken hooks ctx unit (.begin request) state = .ok after) :
    microStep hooks ctx unit (.signal (signalName (.begin request))) none State.root
      (dispatchSignal hooks ctx (.begin request)) state = .ok after := by
  simpa [moveToken] using ran

/-- A queued signal runs its work unless what it names is gone (`Step.SignalWork.perform`). -/
theorem dispatchSignal_eq {hooks : Hooks} {ctx : Ctx} {signal : Signal} {state : State} :
    dispatchSignal hooks ctx signal state = (signalWork hooks ctx signal).perform state := by
  simp only [dispatchSignal]

/-- The work of a `write` signal is its hook. -/
theorem writeWork_run {hooks : Hooks} {ctx : Ctx} {scope : ScopeOccurrenceId} {writes : List (String × Value)}
    {rule : WriteRule} : (signalWork hooks ctx (.write scope writes rule)).run = hooks.writeOutputs ctx scope writes rule := by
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
  | idle scope => exact ⟨_, _, _, _, _, (runEnabled_idle ran).2⟩

/-- The work of a `begin` signal is its begin. -/
theorem beginWork_run {hooks : Hooks} {ctx : Ctx} {request : BeginRequest} :
    (signalWork hooks ctx (.begin request)).run = begin hooks ctx request := by
  simp [signalWork]

/-- A committed arrival at the element at the end of the flow opens the element's `before` job in the token's scope
occurrence, which stands, where the element stands its `asyncBefore` as a job (`Element.jobBefore`), and otherwise
begins an occurrence of the element there. -/
theorem arrive_ok {hooks : Hooks} {ctx : Ctx} {flow : FlowId} {scope : ScopeOccurrenceId} {state next : State}
    (ran : arrive hooks ctx flow scope state = .ok next) :
    ∃ target, ctx.program.target? flow = some target ∧
      (((ctx.program.element? target).any (·.jobBefore) = true ∧ ScopeStands state scope ∧
          hooks.standBefore ctx target flow scope state = .ok next) ∨
        ((ctx.program.element? target).any (·.jobBefore) = false ∧
          begin hooks ctx { element := target, scope, incoming := some flow } state = .ok next)) := by
  unfold arrive at ran
  split at ran
  · simp at ran
  rename_i target found
  split at ran
  · rename_i standing
    simp only [bind, Except.bind] at ran
    split at ran
    · cases ran
    rename_i required
    exact ⟨target, found, .inl ⟨standing, requireScope_stands required, ran⟩⟩
  · rename_i unstanding
    exact ⟨target, found, .inr ⟨Bool.not_eq_true _ ▸ unstanding, ran⟩⟩

/-- A committed begin issued the occurrence `State.beginOccurrence` makes, numbered under `Step.roleOf`, dispatched it
to its element's hook and wrote its start's values (`writeStart_ok`). -/
theorem begin_ok {hooks : Hooks} {ctx : Ctx} {request : BeginRequest} {state next : State}
    (ran : begin hooks ctx request state = .ok next) :
    ∃ sourceType begun occurrence entered, ctx.program.sourceType? request.element = some sourceType ∧
      state.beginOccurrence request (roleOf ctx.program request) sourceType = (begun, occurrence) ∧
      dispatch hooks ctx occurrence { inner := request.inner } request.trigger begun = .ok entered ∧
      writeStart hooks ctx occurrence.id request.writes entered = .ok next := by
  unfold begin at ran
  split at ran
  · rename_i sourceType known
    obtain ⟨_, _, ran⟩ := bind_ok ran
    dsimp only at ran
    obtain ⟨entered, dispatched, written⟩ := bind_ok (deferred_ok ran)
    exact ⟨sourceType, _, _, entered, known, by simp, dispatched, written⟩
  · simp at ran

/-- A begin writes no start values, or writes them outward from the scope occurrence its occurrence owns. -/
theorem writeStart_ok {hooks : Hooks} {ctx : Ctx} {occurrence : OccurrenceId} {writes : List (String × Value)} {state after : State}
    (ran : writeStart hooks ctx occurrence writes state = .ok after) : (writes = [] ∧ after = state) ∨ writes ≠ [] ∧
      ∃ scope, state.localScope? occurrence = some scope ∧ hooks.writeOutputs ctx scope writes .outward state = .ok after := by
  unfold writeStart at ran
  split at ran
  · exact .inl ⟨List.isEmpty_iff.mp ‹_›, (Except.ok.inj ran).symm⟩
  · split at ran
    · exact .inr ⟨fun empty => by simp_all, _, ‹_›, ran⟩
    · simp at ran

/-- An Event's occurrence numbers under its element's counter: an Event has no envelope, so no Multi-Instance body. -/
theorem roleOf_event {program : Program} {request : BeginRequest}
    (event : ((program.element? request.element).bind (·.event?)).isSome = true) : roleOf program request = .element := by
  unfold roleOf
  cases found : program.element? request.element with
  | none => simp [found] at event
  | some element => cases element <;> split <;> simp_all [Laws.IL.envelope?_event, Laws.IL.event?_activity,
      Laws.IL.event?_scope, Laws.IL.event?_gateway, Laws.IL.event?_start]

/-- A begin never numbers on a job counter. -/
theorem roleOf_notJob {program : Program} {request : BeginRequest} : roleOf program request ≠ .job := by
  unfold roleOf
  dsimp only
  split
  · simp
  · split <;> simp

/-- A body numbers apart exactly for an element with a Multi-Instance envelope begun as no instance. -/
theorem roleOf_body {program : Program} {request : BeginRequest} : roleOf program request = .multiInstanceBody ↔
    (((program.element? request.element).bind (·.envelope?)).bind (·.multiInstance)).isSome = true ∧
      ∀ body, request.continuation ≠ .multiInstance body := by
  unfold roleOf
  dsimp only
  generalize (((program.element? request.element).bind (·.envelope?)).bind (·.multiInstance)).isSome = loops
  cases request.continuation <;> cases loops <;> simp

/-- An occurrence of a Gateway goes to `Hooks.arriveGateway`: a Gateway has no envelope, so no loop wraps it. -/
theorem dispatch_gateway {hooks : Hooks} {ctx : Ctx} {occurrence : Occurrence} {entry : ScopeEntry}
    {trigger : StartTrigger} {state : State} {header : Header} {payload : GatewayPayload}
    (element : ctx.program.element? occurrence.element = some (.gateway header payload)) :
    dispatch hooks ctx occurrence entry trigger state = hooks.arriveGateway ctx header payload occurrence state := by
  simp [dispatch, element, bodyLoop?, Laws.IL.envelope?_gateway]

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
      let ctx := { issuerContext hooks program (inputHead input).2.2.2 (inputAnswers input) with
        conditionChoices := (inputHead input).2.2.1 }
      match input with
      | .start payload =>
        match before with
        | some _ => .error (.rejected "instance-already-started")
        | none => do
          let start ← chooseStart payload.startEvent (← admittedStartsFired hooks ctx payload)
          let initial ← advanceClock payload.atMs
            (((State.initial payload.instanceId (startVariables program payload) payload.businessKey).signal (.armScope State.root)).queueBatch
              (.ofRoot .seed))
          admitHead hooks ctx .start
          let unit := UnitKey.ofRoot .input
          boundIdentities ctx.program.options.bounds.instanceIdentityBytes =<< orderJournal ctx.program.options.branchSchedule initial
            (settleFrom hooks ctx (closureBound ctx) (closureWorkBound ctx) unit initial (← microStep hooks ctx unit
            (.input .start) (some start) State.root (begin hooks ctx { element := start, scope := State.root, trigger := payload.trigger })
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
        jobRun ctx.program.options.continuationFailure fired fun _ => onRunning hooks ctx input before (jobFailure hooks ctx data)
      | .effectResult data =>
        let ctx := withTakeOrder ctx before .declared (effectResumed? ctx · data)
        effectContinuation ctx data fun data =>
          onRunning hooks ctx (.effectResult data) before (deliverEffectResult hooks ctx data)
      | .cancelInstance _ => .error (.unsupported "cancel-instance") := by
  unfold step; rfl

/-- `Step.timerItem?` restated: a Timer or job firing's item is its deadline's, its job's, or its Timer's. -/
theorem timerItem?_eq {ctx : Ctx} {state : State} {occurrence : OccurrenceRef} :
    timerItem? ctx state occurrence =
      ((item? ctx state occurrence (·.deadlineMs) <|> item? ctx state occurrence (·.job)) <|>
        item? ctx state occurrence (·.timer)) := by
  unfold timerItem?; rfl

/-- `Step.admittedStartsFired` restated: a start's submitted values are admitted before its starts are fired. -/
theorem admittedStartsFired_eq {hooks : Hooks} {ctx : Ctx} {input : StartInput} :
    admittedStartsFired hooks ctx input =
      (admitValues ctx.program.options.bounds (input.variables.map (·.2)) *> hooks.startsFired ctx input) := by
  unfold admittedStartsFired; rfl

theorem onRunning_eq {hooks : Hooks} {ctx : Ctx} {input : Input} {before : Option State}
    {transition : State → Outcome} :
    onRunning hooks ctx input before transition =
      (match before with
      | none => .error (.rejected "instance-not-started")
      | some state =>
        if state.status != .running then .error (.rejected "instance-not-running")
        else do
          let (tag, at?, _) := inputHead input
          let start ← advanceClock at? { state with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := state.nextOrder }
          admitHead hooks ctx tag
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
  simp [microStep, bind, Except.bind, unrun, unseeded, rejected, deferred_rejected]

/-- A micro-step of a unit the closure has not run whose body fails with an invariant failure fails with it, after a transaction boundary too (#148). -/
theorem microStep_invariant {hooks : Hooks} {ctx : Ctx} {unit : UnitKey} {cause : Cause} {element : Option ElementId}
    {owner : ScopeOccurrenceId} {body : State → Outcome} {state : State} {code : String}
    (unrun : state.transitions.contains unit = false) (unseeded : unit ≠ .ofRoot .seed)
    (faulted : body { state with issuing := unit, issueNext := 0 } = .error (.semanticFailure .invariant code)) :
    microStep hooks ctx unit cause element owner body state = .error (.semanticFailure .invariant code) := by
  simp [microStep, bind, Except.bind, unrun, unseeded, faulted, deferred_invariant]

/-- A committed absorb left the micro-step's state as it was, or ran the micro-step's sole completion after taking it
off the queue. -/
theorem absorb_ok {hooks : Hooks} {ctx : Ctx} {before : Nat} {state after : State}
    (ran : absorb hooks ctx before state = .ok after) :
    after = state ∨ ∃ occurrence leave writes rule, state.batchSignals.drop before = [.complete occurrence leave writes rule] ∧
      complete hooks ctx occurrence leave writes rule { state with batchSignals := state.batchSignals.take before } = .ok after := by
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

/-- A committed transition journalled the draft under its unit, emptied the draft and the write log,
told `Hooks.cancelled` of each cancelled occurrence in order, then `Hooks.written` of the writes, queued the releases
they may make (`Offers`), queued the batches
under its unit, a body's finish and a compensation run's readiness under their group roots (`grouped`, DC30), and reset the issuer to the seed's (DC12). -/
theorem conclude_ok {hooks : Hooks} {ctx : Ctx} {unit : UnitKey} {cause : Cause} {element : Option ElementId}
    {owner : ScopeOccurrenceId} {state after : State} (ran : conclude hooks ctx unit cause element owner state = .ok after) :
    ∃ (notified written : State) (grouped : Nat → Option UnitKey),
      state.draft.cancelled.foldlM (fun state occurrence => hooks.cancelled ctx occurrence state)
        { state with
          transitions := state.transitions.insert unit
            { cause, element, owner, started := state.draft.started, ended := state.draft.ended, ready := state.draft.ready,
              activated := state.draft.activated, instances := state.draft.instances },
          offerRounds := state.offerCounted unit, draft := {}, writes := [] } = .ok notified ∧
      Offers hooks ctx state.writes notified written ∧
      (GroupsRoots written grouped ∧ GroupsQueued written grouped) ∧
      after = { written.queueBatch unit grouped with issuing := .ofRoot .seed, issueNext := 0 } := by
  unfold conclude at ran
  rw [journalDraft_eq] at ran
  obtain ⟨notified, folded, ran⟩ := bind_ok ran
  obtain ⟨offered, wrote, ran⟩ := bind_ok ran
  obtain ⟨groups, keyed, ran⟩ := bind_ok ran
  split at ran
  · cases ran
  rename_i passed
  obtain ⟨unqueued, apart⟩ := groupsFresh_spec (by simpa using passed)
  refine ⟨notified, _, _, folded, ⟨offered, wrote, rfl⟩, ⟨groupsRoots_of keyed, ⟨fun index key found => ?_,
    ⟨fun index key found inside => ?_, apart⟩, groupsReadied_of keyed⟩⟩, (Except.ok.inj ran).symm⟩
  · rcases groupKeys_rooted keyed index key found with ⟨_, _, _, rooted⟩ | ⟨_, _, _, rooted⟩
    · exact Laws.State.finishUnit_apart rooted
    · exact Laws.State.readyUnit_apart rooted
  · rw [Std.ExtTreeMap.mem_iff_contains, unqueued index key found] at inside
    cases inside

/-- A micro-step whose batch's group roots are not fresh, two sharing a key or one already queued
(`groupsFresh_repeat`), fails as an invariant failure instead of committing a batch with a signal overwritten. The law
that no reachable micro-step queues such a batch is issue #196's L2. -/
theorem conclude_collision {hooks : Hooks} {ctx : Ctx} {unit : UnitKey} {cause : Cause} {element : Option ElementId}
    {owner : ScopeOccurrenceId} {state notified offered : State} {groups : List (Option UnitKey)}
    (folded : state.draft.cancelled.foldlM (fun state occurrence => hooks.cancelled ctx occurrence state)
      (journalDraft unit cause element owner state) = .ok notified)
    (wrote : hooks.written ctx state.writes notified = .ok offered)
    (keyed : (queueReleases ctx state.writes offered).batchSignals.mapM
      (fun signal => groupKey? ctx (queueReleases ctx state.writes offered) (signalWork hooks ctx signal)) = .ok groups)
    (stale : groupsFresh (queueReleases ctx state.writes offered) groups = false) :
    conclude hooks ctx unit cause element owner state = .error (.semanticFailure .invariant "group-key-collision") := by
  simp only [conclude, bind, Except.bind, folded, wrote, keyed, stale, Bool.not_false, ite_true]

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
    deferred_pass, absorbs, concludes]

/-- A body that enqueued no signal leaves nothing to absorb. -/
theorem absorb_quiet {hooks : Hooks} {ctx : Ctx} {before : Nat} {state : State}
    (none_ : state.batchSignals.drop before = []) : absorb hooks ctx before state = .ok state := by
  unfold absorb
  rw [none_]

/-- A body that enqueued no lone signal, two or more included, leaves nothing to absorb. -/
theorem absorb_unsole {hooks : Hooks} {ctx : Ctx} {before : Nat} {state : State}
    (several : ∀ sole, state.batchSignals.drop before ≠ [sole]) : absorb hooks ctx before state = .ok state := by
  unfold absorb
  split
  · rename_i sole same; exact absurd same (several sole)
  · rfl

/-- A transition that cancelled nothing, under hooks whose notification of its writes changes nothing, is its
journalled draft with the batches queued under its unit and the issuer reset (`conclude_ok`, forward). -/
theorem conclude_quiet {hooks : Hooks} {ctx : Ctx} {unit : UnitKey} {cause : Cause} {element : Option ElementId}
    {owner : ScopeOccurrenceId} {state : State} (quiet : ∀ t, hooks.written ctx state.writes t = .ok t)
    (clean : state.draft.cancelled = []) (unsignalled : state.batchSignals = []) (unwritten : state.writes = []) :
    conclude hooks ctx unit cause element owner state = .ok
      { ({ state with
          transitions := state.transitions.insert unit
            { cause, element, owner, started := state.draft.started, ended := state.draft.ended, ready := state.draft.ready,
              activated := state.draft.activated, instances := state.draft.instances },
          offerRounds := state.offerCounted unit, draft := {}, writes := [] } : State).queueBatch unit with issuing := .ofRoot .seed, issueNext := 0 } := by
  unfold conclude
  have quiet : ∀ t, hooks.written ctx [] t = .ok t := unwritten ▸ quiet
  simp only [journalDraft_eq, clean, List.foldlM_nil, pure, Except.pure, bind, Except.bind, unwritten, quiet,
    queueReleases_nil, unsignalled, List.mapM_nil, List.getElem?_nil, Option.join_none, groupsFresh_nil,
    Bool.not_true, Bool.false_eq_true, ite_false]

/-- A transition that cancelled nothing, under hooks whose write notification changes nothing, whose batch's signals
take no group root (`groupKey?`: no body's finish and no compensation readiness, DC30), is its journalled draft with
the batches queued under its unit, each signal at its index, and the issuer reset (`conclude_quiet` for a batch with
signals). -/
theorem conclude_ungrouped {hooks : Hooks} {ctx : Ctx} {unit : UnitKey} {cause : Cause} {element : Option ElementId}
    {owner : ScopeOccurrenceId} {state : State} (quiet : ∀ writes t, hooks.written ctx writes t = .ok t)
    (clean : state.draft.cancelled = [])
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
  simp only [clean, List.foldlM_nil, pure, Except.pure, bind, Except.bind, quiet, unreleased, signals,
    keyed _ ungrouped, fresh, Bool.not_true, Bool.false_eq_true, ite_false]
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
  | reoffer _ _ _ _ _ _ ran => exact microStep_unbatched queued ran
  | finish _ _ _ _ _ _ _ ran => exact microStep_unbatched queued ran

/-- A committed closure from a micro-step's result settles with no running batch: what `Phases.runOrder` orders. -/
theorem settle_unbatched (queued : ∀ (state : State) unit grouped, Unbatched (state.queueBatch unit grouped)) {hooks : Hooks}
    {ctx : Ctx} {fuel work : Nat} {log : RunLog} {state : State} {after : State × RunLog} (unbatched : Unbatched state)
    (ran : settle hooks ctx fuel work log state = .ok after) : Unbatched after.1 :=
  settle_induction Unbatched (fun _ _ _ _ _ step => closureStep_unbatched queued step) (fun _ held => held) fuel work log
    state after unbatched ran

/-- How a completed occurrence goes on (`Step.continueAfter`): by its continuation's hook, or, raised away, not at all
unless it was a compensation handler: a raised Multi-Instance instance's body is left to its catcher's interruption, not
continued by `Hooks.instanceCompleted` (an instance's abnormal end is register row R-12). The outflow never takes a raised leave, so `Feature.Flow.outflow`'s
`outflow-of-raised-occurrence` failure is unreachable, though the code keeps the check. -/
theorem continueAfter_ok {hooks : Hooks} {ctx : Ctx} {occurrence : Occurrence} {leave : Leave}
    {writes : List (String × Value)} {state after : State}
    (ran : continueAfter hooks ctx occurrence leave writes state = .ok after) :
    after = state ∨ (leave ≠ .raised ∧ hooks.outflow ctx occurrence leave state = .ok after) ∨
      (∃ body, hooks.instanceCompleted ctx body occurrence writes state = .ok after) ∨
      hooks.handlerCompleted ctx occurrence state = .ok after ∨
        hooks.handlerEnded ctx occurrence state = .ok after := by
  unfold continueAfter at ran
  cases continuation : occurrence.continuation <;> cases leave <;>
    simp only [continuation, Bool.false_eq_true, ite_true, ite_false] at ran
  all_goals first
    | exact .inl (Except.ok.inj ran).symm
    | exact .inr (.inl ⟨nofun, ran⟩)
    | exact .inr (.inr (.inl ⟨_, ran⟩))
    | exact .inr (.inr (.inr (.inl ran)))
    | exact .inr (.inr (.inr (.inr ran)))

/-- The completion pipeline (`Step.complete`): a committed completion found its occurrence; its reservation, if it
is one, starts, its own items close, `Hooks.leave` disarms what hangs on it, `Hooks.select` resolves how it leaves,
`Hooks.writeOutputs` makes its writes, and it finishes (`Finishes`). -/
theorem complete_ok {hooks : Hooks} {ctx : Ctx} {id : OccurrenceId} {leave : Leave} {writes : List (String × Value)}
    {rule : WriteRule} {state after : State} (ran : complete hooks ctx id leave writes rule state = .ok after) :
    ∃ occurrence sourceType begun left selected written,
        state.occurrence? id = some occurrence ∧ ctx.program.sourceType? occurrence.element = some sourceType ∧
        hooks.leave ctx (state.startReserved occurrence sourceType).2
          ((state.startReserved occurrence sourceType).1.closeOwnItems id) = .ok left ∧
        begun = (state.startReserved occurrence sourceType).2 ∧
        hooks.select ctx begun leave left = .ok selected ∧
        hooks.writeOutputs ctx begun.scope writes rule left = .ok written ∧
        Finishes hooks ctx id begun writes selected written after := by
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
      obtain ⟨left, leaving, ran⟩ := bind_ok ran
      obtain ⟨selected, selecting, ran⟩ := bind_ok ran
      obtain ⟨written, writing, ran⟩ := bind_ok ran
      refine ⟨occurrence, sourceType, begun, left, selected, written, rfl, known, by simpa [reserved] using leaving,
        by simp [reserved], selecting, writing, ?_⟩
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

theorem complete_absent {hooks : Hooks} {ctx : Ctx} {id : OccurrenceId} {leave : Leave} {writes : List (String × Value)}
    {rule : WriteRule} {state : State} (absent : state.occurrence? id = none) :
    complete hooks ctx id leave writes rule state = .error (.semanticFailure .invariant "queued-work-occurrence-gone") := by
  simp [complete, absent]

theorem complete_occurrence_gone {hooks : Hooks} {ctx : Ctx} {id : OccurrenceId} {leave : Leave} {writes : List (String × Value)}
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

/-- A committed begin began in a scope occurrence that stands (`Step.requireScope`). -/
theorem begin_scope {hooks : Hooks} {ctx : Ctx} {request : BeginRequest} {state next : State}
    (ran : begin hooks ctx request state = .ok next) : ScopeStands state request.scope := by
  unfold begin at ran
  split at ran
  · obtain ⟨_, required, _⟩ := bind_ok ran
    exact requireScope_stands required
  · simp at ran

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

/-- A fired item that holds no job and stands off an Activity goes to `Hooks.trigger`. -/
theorem fireItem_trigger {hooks : Hooks} {ctx : Ctx} {item : OpenItem} {fired : Fired} {state : State}
    (unjobbed : item.kind.view.job = none) (unactive : (ctx.program.element? item.element).bind (·.activity?) = none) :
    fireItem hooks ctx item fired state = hooks.trigger ctx item fired state := by
  unfold fireItem
  simp [unjobbed, unactive]

/-- A queued firing fires the item open under its key: it names no target `stale` or `gone` reads. -/
theorem dispatchSignal_fire {hooks : Hooks} {ctx : Ctx} {key : ItemKey} {fired : Fired} {state : State} {item : OpenItem}
    (found : state.openItems[key]? = some item) :
    dispatchSignal hooks ctx (.fire key fired) state = fireItem hooks ctx item fired state := by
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
      scope.id != State.root && state.idle scope.id && !activityLocal ctx state scope) := by
  unfold idleScope?
  rw [idleChecks_eq]
  split
  · next rooted =>
    have empty : (state.scopes.filter fun scope => scope.id != State.root && state.idle scope.id &&
        !activityLocal ctx state scope) = [] :=
      List.filter_eq_nil_iff.mpr fun scope member => by
        simp only [Bool.not_eq_true', List.any_eq_false] at rooted
        simp [rooted scope member]
    rw [empty, leastPosition_eq, List.mergeSort_nil]
    rfl
  · rfl

/-- `Step.idleIndexed` restated: the idle index's read under the reader `idleScope?` applies. -/
theorem idleIndexed_eq {ctx : Ctx} {log : RunLog} {idle : IdleRanked} {state : State} :
    idleIndexed ctx log idle state = idle.pick ctx.program.options.branchSchedule log state fun entry =>
      !activityLocal ctx state entry := by
  simp only [idleIndexed]

theorem idleScope_mem {ctx : Ctx} {state : State} {scope : ScopeOccurrence}
    (idle : idleScope? ctx state = some scope) : scope ∈ state.scopes := by
  unfold idleScope? at idle
  split at idle
  · simp at idle
  · rw [idleChecks_eq] at idle
    exact (List.mem_filter.mp (leastPosition_mem idle)).1

/-- The idle check reads no context but the program: a context of the same program finds no idle scope occurrence
where another found none. -/
theorem idleScope?_program {ctx ctx' : Ctx} {state : State}
    (same : ctx'.program = ctx.program) (found : idleScope? ctx state = none) : idleScope? ctx' state = none := by
  have nil : ∀ {l : List ScopeOccurrence} {le}, l.mergeSort le = [] ↔ l = [] := by
    intro l le; rw [← List.length_eq_zero_iff, List.length_mergeSort, List.length_eq_zero_iff]
  rw [idleScope?_eq, leastPosition_eq, List.head?_eq_none_iff, nil] at found ⊢
  rw [← found]
  refine List.filter_congr fun scope _ => ?_
  simp only [activityLocal_program same]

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
  | arm host element scope =>
    exact .onArm (occurrence_of_fresh fresh (by simp [signalWork])) (scope_of_fresh fresh (by simp [signalWork])) ran
  | armScope scope => exact .onArmScope (scope_of_fresh fresh (by simp [signalWork])) ran
  | armGateway occurrence gateway scope =>
    exact .onArmGateway (occurrence_of_fresh fresh (by simp [signalWork])) (scope_of_fresh fresh (by simp [signalWork])) ran
  | raise event origin => exact .onRaise ran
  | begin request => exact .onBegin ran
  | release id => exact .onRelease ran
  | complete occurrence leave writes rule => exact .onComplete ran
  | write scope writes rule => exact .onWrite (scope_of_present present (by simp [signalWork])) ran
  | remove scope names => exact .onRemove (scope_of_present present (by simp [signalWork])) ran
  | occur element scope leave writes rule =>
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
  | compensationFailed handler code message origin =>
    exact .onCompensationFailed (scope_of_present present (by simp [signalWork])) ran
  | compensationReady scope trigger ordinal =>
    exact .onCompensationReady (scope_of_present present (by simp [signalWork])) ran

/-- A committed deferred begin ran its begin. -/
theorem dispatchBegin_ok {hooks : Hooks} {ctx : Ctx} {request : BeginRequest} {state after : State}
    (ran : dispatchSignal hooks ctx (.begin request) state = .ok after) : begin hooks ctx request state = .ok after := by
  obtain ⟨_, _, ran⟩ := perform_ok (dispatchSignal_eq ▸ ran)
  exact beginWork_run ▸ ran

theorem release_acts {hooks : Hooks} {ctx : Ctx} {request : BeginRequest} {body id : OccurrenceId}
    (on : request.continuation = .multiInstance body) (named : request.reserved = some id) :
    id ∈ (signalWork hooks ctx (.begin request)).acts := by simp [signalWork, beginActs, on, named]

/-! ## The program of a step and the elements a dispatch reaches

The context `Step.step` builds runs the step's program, so an invariant relative to the program (`Laws.State.WellFormed`)
passes through the closure; and an occurrence that a dispatch hands to an Activity's or an intermediate Event's hook is
of an element the program declares no start Event, which `Laws.State.Typed` reads, and is no body of an element with a
Multi-Instance envelope, which with `Laws.State.BodyRoles` makes it one of the element role. -/

/-- `Step.withTakeOrder` changes nothing of the context but its take order. -/
theorem withTakeOrder_cases (ctx : Ctx) (before : Option State) (chain : TakeOrder)
    (resumed : State → Option Occurrence) :
    ∃ order, withTakeOrder ctx before chain resumed = { ctx with takeOrder := order } := by
  unfold withTakeOrder
  split
  · exact ⟨ctx.takeOrder, rfl⟩
  · exact ⟨ctx.takeOrder, rfl⟩
  · exact ⟨_, rfl⟩

theorem withTakeOrder_program (ctx : Ctx) (before : Option State) (chain : TakeOrder)
    (resumed : State → Option Occurrence) : (withTakeOrder ctx before chain resumed).program = ctx.program := by
  obtain ⟨_, same⟩ := withTakeOrder_cases ctx before chain resumed
  rw [same]

/-- Under `orderInvariant` the closure context reads no before-state: `Step.withTakeOrder` keeps the issuer context. -/
theorem inputCtx_orderInvariant {hooks : Hooks} {program : Program} {before : Option State} {input : Input}
    (invariant : program.options.branchSchedule = .orderInvariant) :
    inputCtx hooks program before input = inputCtx hooks program none input := by
  cases input <;> simp only [inputCtx, withTakeOrder, issuerContext, context, invariant]

theorem inputCtx_program {hooks : Hooks} {program : Program} {before : Option State} {input : Input} :
    (inputCtx hooks program before input).program = program := by
  cases input <;> simp only [inputCtx, withTakeOrder_program, issuerContext, context]

theorem context_program (hooks : Hooks) (program : Program) : (context hooks program).program = program := by
  simp only [context]

theorem issuerContext_program (hooks : Hooks) (program : Program) (issuer : Option Issuer) (answers : Answers) :
    (issuerContext hooks program issuer answers).program = program := by
  simp only [issuerContext, context]

/-- The context `Step.step` gives every hook answers how a catch trigger catches, an Event Sub-Process's start and what
a scope occurrence is as the hooks record and `Step.scopeRole` do. -/
theorem inputCtx_queries (hooks : Hooks) (program : Program) (before : Option State) (input : Input) :
    (inputCtx hooks program before input).catches = hooks.catches ∧
      (inputCtx hooks program before input).eventStart = hooks.eventStart ∧
      (inputCtx hooks program before input).scopeRole = scopeRole := by
  have kept : ∀ (ctx : Ctx) chain resumed, (withTakeOrder ctx before chain resumed).catches = ctx.catches ∧
      (withTakeOrder ctx before chain resumed).eventStart = ctx.eventStart ∧
      (withTakeOrder ctx before chain resumed).scopeRole = ctx.scopeRole := fun ctx chain resumed => by
    obtain ⟨_, same⟩ := withTakeOrder_cases ctx before chain resumed
    rw [same]
    exact ⟨rfl, rfl, rfl⟩
  cases input <;> simp only [inputCtx, kept, issuerContext, context, and_self]

/-- A committed dispatch ran a start Event's or a Multi-Instance body's hook, or the hook of its element (`Arrives`),
which is no start Event and declares no Multi-Instance envelope if the occurrence is numbered as a body. -/
theorem dispatch_unstarted {hooks : Hooks} {ctx : Ctx} {occurrence : Occurrence} {entry : ScopeEntry}
    {trigger : StartTrigger} {state after : State} (ran : dispatch hooks ctx occurrence entry trigger state = .ok after) :
    (∃ header payload, hooks.arriveStart ctx header payload trigger occurrence state = .ok after) ∨
      BodyArrives hooks ctx occurrence state after ∨
      ((ctx.program.element? occurrence.element).bind (·.start?) = none ∧ (occurrence.role = .multiInstanceBody →
        ((ctx.program.element? occurrence.element).bind (·.envelope?)).bind (·.multiInstance) = none) ∧
        Arrives hooks ctx occurrence entry trigger state after) := by
  unfold dispatch at ran
  dsimp only at ran
  cases known : ctx.program.element? occurrence.element with
  | none => simp [known] at ran
  | some element =>
    simp only [known] at ran
    cases loop : bodyLoop? element occurrence with
    | some pair =>
      simp only [loop] at ran; unfold bodyLoop? at loop; split at loop
      · obtain ⟨_, found, picked⟩ := Option.bind_eq_some_iff.mp loop
        obtain ⟨_, carried, rfl⟩ := Option.map_eq_some_iff.mp picked
        have named := Laws.IL.element?_header known
        exact .inr (.inl ⟨_, _, _, beq_iff_eq.mp ‹_›, named, by simp [named, known, found, carried], ran⟩)
      · cases loop
    | none =>
      simp only [loop] at ran
      have single : occurrence.role = .multiInstanceBody →
          ((some element).bind (·.envelope?)).bind (·.multiInstance) = none := fun body => by
        simpa [bodyLoop?, body] using loop
      cases element with
      | start header payload =>
        dsimp only at ran
        split at ran
        · simp at ran
        · exact .inl ⟨_, _, ran⟩
      | activity header payload =>
        exact .inr (.inr ⟨by simp [Laws.IL.start?_activity], single, .atActivity (Laws.IL.header_activity header payload ▸
          Laws.IL.element?_header known) (by rw [known]; exact Laws.IL.activity?_activity header payload) ran⟩)
      | scope header payload => exact .inr (.inr ⟨by simp [Laws.IL.start?_scope], single,
          .atScope (Laws.IL.header_scope header payload ▸ Laws.IL.element?_header known) ran⟩)
      | gateway header payload => exact .inr (.inr ⟨by simp [Laws.IL.start?_gateway], single,
          .atGateway (by rw [known]; exact Laws.IL.gateway?_gateway header payload) ran⟩)
      | event header payload =>
        refine .inr (.inr ⟨by simp [Laws.IL.start?_event], single, ?_⟩)
        dsimp only at ran
        cases role : payload.role with
        | «catch» subscription =>
          simp only [role] at ran
          exact .atCatch (.inr ⟨_, Laws.IL.element?_mem known, Laws.IL.element?_header known,
            Laws.IL.envelope?_event header payload, .inl (by simp [Laws.IL.event?_event, Laws.IL.catch?_catch role])⟩)
            (by simp [known, Laws.IL.event?_event, Laws.IL.catch?_catch role]) ran
        | «throw» thrown =>
          simp only [role] at ran
          exact .atThrow (Laws.IL.element?_event known) (by rw [known, Option.bind_some, Laws.IL.event?_event]; rfl) ran
        | linkCatch name => simp only [role] at ran; exact .atLink ⟨_, known, Laws.IL.header_event _ _⟩ ran
        | linkThrow name => simp only [role] at ran; exact .atLink ⟨_, known, Laws.IL.header_event _ _⟩ ran

/-- `Step` calls a scope occurrence a compensation handler's context (`Step.scopeRole`) exactly when the running-context
index finds a run holding it (`Compensations.held`, read as the runs' content by `held_any`). -/
theorem scopeRole_handler {state : State} {scope : ScopeOccurrenceId} :
    Step.scopeRole state scope = .compensationHandler ↔ state.slots.compensation.held scope = true := by
  unfold Step.scopeRole
  dsimp only
  split
  · simp_all
  · split <;> simp_all

/-- `Step` calls a scope occurrence a Multi-Instance instance's (`Step.scopeRole`) exactly as the list reader the
running-scope index replaced did, written out below, for a state whose runs are coherent and owned, as `WellFormed` holds
them (`SlotsSettled.coherent`, `Laws.State.WellFormed.bodiesOwned`): the index lists exactly the running instances
(`Laws.State.Coherent.contains_eq`), and the owner of an instance's parent keys its run (`Laws.State.instanceRunning_eq`). -/
theorem scopeRole_eq {state : State} (coherent : ∀ run ∈ state.slots.multiInstances, Laws.State.Coherent run)
    (owned : Laws.State.BodiesOwned (fun body => (state.scopeOf? body).bind (·.occurrence)) state.slots.multiInstanceMap)
    (scope : ScopeOccurrenceId) :
    Step.scopeRole state scope =
      let ownedByInstance := (((state.scopeOf? scope).bind (·.occurrence)).bind state.occurrence?).any fun owner =>
        owner.continuation.body?.isSome
      if state.slots.compensation.held scope then .compensationHandler
      else if ownedByInstance || state.slots.multiInstances.any (fun run => run.instances.any fun
          | .active held => held == scope
          | .waiting => false
          | .completed _ => false) then .multiInstanceInstance
      else .ordinary := by
  have same : Kernel.instanceRunning (fun body => (state.scopeOf? body).bind (·.occurrence))
      state.slots.multiInstanceMap scope =
      state.slots.multiInstances.any (fun run => run.instances.any fun
        | .active held => held == scope
        | .waiting => false
        | .completed _ => false) := by
    rw [Laws.State.instanceRunning_eq coherent owned scope, Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    exact exists_congr fun run => and_congr_right fun member => by
      rw [(coherent run member).contains_eq scope]; exact Iff.rfl
  unfold Step.scopeRole
  rw [same]

/-- `settle` under the default schedule is `settle` (K3): `chosenUnit` chooses nothing, so every unit runs in `settle`'s
order, and the laws stated over `settle` are the default schedule's. -/
theorem settleUnder_default (hooks : Hooks) (ctx : Ctx) :
    ∀ (fuel : Nat) (batch : Option UnitKey) (work : Nat) (log : RunLog) (state : State),
      settleUnder hooks ctx .default batch fuel work log state = settle hooks ctx fuel work log state := by
  intro fuel
  induction fuel with
  | zero => intros; simp [settle, settleUnder]
  | succ fuel ih =>
    intro batch work log state
    unfold settleUnder settle
    simp only [chosenUnit_default, ih]

end Kernel.Laws.Step
